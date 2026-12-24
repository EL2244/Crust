//! Handshake and records over TCP. This side follows `docs/protocols/channels.md` with the
//! RustCrypto crates and edits what it sends.
#![no_main]

use aes_gcm::aead::{Aead, KeyInit, Payload};
use ml_kem::kem::Decapsulate;
use ml_kem::{EncapsulateDeterministic, EncodedSizeUser, KemCore, MlKem768};
use std::io::{Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::{Arc, LazyLock};
use tf_core::{mlkem::Vector, shake::tagged_hash};
use tf_fuzz::Input;
use tf_net::Link;
use tf_tcp::{Config, Peer, Profile, Switchboard};

const KEY: [u8; 32] = [9; 32];

/// The code under test, its address, and this side's listener.
static ENDS: LazyLock<(Arc<Switchboard>, SocketAddr, TcpListener)> = LazyLock::new(|| {
    let [theirs, ours] = [(); 2].map(|()| TcpListener::bind("127.0.0.1:0").unwrap());
    let (board, address) = (Switchboard::new(Profile::LOOPBACK), theirs.local_addr().unwrap());
    board.listen(theirs);
    (board, address, ours)
});

fn config(me: usize) -> Config {
    let peer = Peer { address: ENDS.2.local_addr().unwrap(), key: KEY };
    Config::new((0..2).map(|party| (party != me).then(|| peer.clone())).collect(), b"test")
}

fn f(purpose: &str, inputs: &[&[u8]]) -> [u8; 32] {
    let terms = [&KEY, purpose.as_bytes(), b"test", b"loopback", &[2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]];
    tagged_hash("tf-net channel", &[&terms, inputs].concat()).bytes()
}

fn read<const N: usize>(mut wire: &TcpStream) -> Option<[u8; N]> {
    let mut bytes = [0; N];
    wire.set_read_timeout(Some(std::time::Duration::from_secs(20))).unwrap();
    let result = wire.read_exact(&mut bytes).map_err(|error| error.kind());
    assert_ne!(result, Err(std::io::ErrorKind::WouldBlock), "the peer neither answers nor hangs up");
    result.ok().map(|()| bytes)
}

/// The records of `messages`, each of which has its length for a depth.
fn seal(secret: &[u8; 32], messages: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let (cipher, mut number) = (aes_gcm::Aes128Gcm::new(secret[..16].into()), 0u128);
    let mut records = |message: &Vec<u8>| {
        let record = |start: usize| {
            let aad =
                [&(message.len() as u32).to_le_bytes()[..], &((message.len() - start) as u64).to_le_bytes()]
                    .concat();
            let nonce: [u8; 12] = std::array::from_fn(|i| secret[16 + i] ^ number.to_le_bytes()[i]);
            number += 1;
            let msg = &message[start..message.len().min(start + 65536)];
            [&aad[..8], &cipher.encrypt(&nonce.into(), Payload { msg, aad: &aad }).unwrap()].concat()
        };
        (0..message.len().max(1)).step_by(65536).flat_map(record).collect()
    };
    messages.iter().map(&mut records).collect()
}

fn messages(input: &mut Input) -> Vec<Vec<u8>> {
    let length =
        |input: &mut Input| if input.byte() < 250 { input.length(300) } else { 65530 + input.length(70000) };
    (0..=input.byte() % 3).map(|i| vec![i; length(input)]).collect()
}

/// `link` gets exactly the messages whose records arrive unchanged, up to the first error.
fn receive(
    input: &mut Input,
    link: &mut dyn Link,
    messages: &[Vec<u8>],
    records: &[Vec<u8>],
    mut sent: &[u8],
) {
    let mut intact = true;
    for (message, records) in messages.iter().zip(records) {
        let mut buffer = vec![0xee; message.len() ^ input.length(8)];
        intact &= buffer.len() == message.len() && sent.split_off(..records.len()) == Some(records);
        let depth = link.recv(&mut buffer).ok();
        assert_eq!(depth, intact.then_some(message.len() as u32));
        assert!(!intact || buffer == *message);
    }
    assert!(intact || link.send(0, &[]).is_err());
}

/// This side calls.
fn call(input: &mut Input) {
    let (mut calls, mut wire) = (ENDS.0.expect(&config(0)).unwrap(), &TcpStream::connect(ENDS.1).unwrap());
    let (secret, public) = MlKem768::generate_deterministic(&[1; 32].into(), &[2; 32].into());
    let hello = input.edit(&public.as_bytes());
    let first = input.edit(&[&[1, 0, 0, 0], &hello[..], &f("hello", &[&hello])].concat());
    wire.write_all(&[&tagged_hash("tf-net route", &[b"test"]).bytes::<32>(), &first[..]].concat()).unwrap();
    let Some((first, early)) = first.split_first_chunk::<1220>() else {
        drop(wire.shutdown(Shutdown::Write));
        return assert_eq!(read::<1>(wire), None);
    };
    let hello = &first[4..1188];
    let valid = first[..4] == [1, 0, 0, 0] && first[1188..] == f("hello", &[hello]);
    let reply = read::<1152>(wire);
    assert_eq!(reply.is_some(), valid && Vector::parse(hello.first_chunk().unwrap()).is_some());
    let Some((answer, tag)) = reply.as_ref().map(|reply| reply.split_at(1120)) else { return };
    assert_eq!(tag, f("answer", &[hello, answer]));

    let shared = secret.decapsulate(&answer[32..].try_into().unwrap()).unwrap();
    let derive = |purpose| f(purpose, &[hello, answer, &shared]);
    let messages = messages(input);
    let records = seal(&derive("from caller"), &messages);
    let second = input.edit(&[&derive("confirm")[..], &records.concat()].concat());
    let sent = [early, &second].concat();
    std::thread::scope(|scope| {
        scope.spawn(|| drop(({ wire }.write_all(&second), wire.shutdown(Shutdown::Write))));
        if *hello == public.as_bytes()[..] && sent.starts_with(&derive("confirm")) {
            receive(input, &mut *calls.next().unwrap().1, &messages, &records, &sent[32..]);
        } else {
            // An accepted connection would stay open.
            assert_eq!(read::<1>(wire), None);
        }
    });
}

/// This side answers.
fn answer(input: &mut Input) {
    std::thread::scope(|scope| {
        let caller = scope.spawn(|| ENDS.0.call(&config(1), 0));
        let mut wire = &ENDS.2.accept().unwrap().0;
        let first = read::<{ 32 + 1220 }>(wire).unwrap();
        let hello = &first[36..1220];
        assert_eq!(first[1220..], f("hello", &[hello]));
        let public = <MlKem768 as KemCore>::EncapsulationKey::from_bytes(&hello.try_into().unwrap());
        let (ciphertext, shared) = public.encapsulate_deterministic(&[3; 32].into()).unwrap();
        let answer = input.edit(&[&[4; 32], &ciphertext[..]].concat());
        let derive = |purpose| f(purpose, &[hello, &answer, &shared]);
        let messages = messages(input);
        let records = seal(&derive("to caller"), &messages);
        let sent = input.edit(&[&answer[..], &f("answer", &[hello, &answer]), &records.concat()].concat());
        let writer = wire.try_clone().unwrap();
        let bytes = sent.clone();
        scope.spawn(move || drop(((&writer).write_all(&bytes), writer.shutdown(Shutdown::Write))));

        let valid = sent.len() >= 1152 && sent[1120..1152] == f("answer", &[hello, &sent[..1120]]);
        let link = caller.join().unwrap();
        assert_eq!(link.is_ok(), valid);
        let Ok(mut link) = link else { return };
        // A changed ciphertext gives the caller another secret.
        let agreed = answer[32..] == ciphertext[..];
        assert_eq!(read(wire).unwrap() == derive("confirm"), agreed);
        if agreed {
            link.send(messages[0].len() as u32, &messages[0]).unwrap();
            let mut record = seal(&derive("from caller"), &messages[..1]).remove(0);
            let expected = record.clone();
            wire.read_exact(&mut record).unwrap();
            assert!(record == expected);
            receive(input, &mut *link, &messages, &records, &sent[1152..]);
        } else {
            assert!(link.recv(&mut vec![0; messages[0].len()]).is_err());
        }
    });
}

/// The server's threads end after the run that started them, which the search for leaks would report.
#[unsafe(no_mangle)]
extern "C" fn __lsan_is_turned_off() -> i32 {
    1
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let input = &mut Input(data);
    if input.flag() { answer(input) } else { call(input) }
});
