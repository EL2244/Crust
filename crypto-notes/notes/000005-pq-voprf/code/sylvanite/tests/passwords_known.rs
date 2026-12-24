#![cfg(feature = "passwords")]
//! Known answers for password hardening.

use sylvanite_core::params::REF_LEN;
use sylvanite_core::params::SK_BYTES;
use argon2::{Algorithm, Argon2, AssociatedData, Block, ParamsBuilder, Version};
use sylvanite::{Coins, P192T, Server};
use sylvanite::passwords::*;
use sylvanite_core::xof::shake256;
use sylvanite_core::params::DIGEST_BYTES;

struct Fixed(u64);

impl sylvanite::vectors::Unmixed for Fixed {}
impl Coins for Fixed {
    fn coins(&mut self, out: &mut [u8]) -> std::result::Result<(), sylvanite::Error> {
        self.0 += 1;
        shake256(&self.0.to_le_bytes(), out);
        Ok(())
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// SHAKE256 of the prefix and the fields, each after its length.
fn hash(fields: &[&[u8]], n: usize) -> Vec<u8> {
    let mut m = b"Sylvanite-v1-Password\0".to_vec();
    for f in fields {
        m.extend((f.len() as u64).to_le_bytes());
        m.extend(*f);
    }
    let mut out = vec![0; n];
    shake256(&m, &mut out);
    out
}

/// RFC 9106, section 5.3.
#[test]
fn argon2id_of_rfc_9106() {
    let data = AssociatedData::new(&[4; 12]).unwrap();
    let params = ParamsBuilder::new().m_cost(32).t_cost(3).p_cost(4).data(data).output_len(32).build().unwrap();
    let mut memory = vec![Block::default(); params.block_count()];
    let a = Argon2::new_with_secret(&[3; 8], Algorithm::Argon2id, Version::V0x13, params).unwrap();
    let mut out = [0; 32];
    a.hash_password_into_with_memory(&[1; 32], &[2; 16], &mut out, &mut memory[..]).unwrap();
    assert_eq!(hex(&out), "0d640df58d78766c08c037a34a8b53c9d01ef0452d75b65eb52520e96b01e659");
}

/// The record is built again from the output of Evaluate and a value of Argon2id that the reference
/// implementation gave for this salt and output (19,456 KiB, 3 passes, 2 lanes).
#[test]
fn enrol_and_check() {
    const HARD: &str = "84ac2f67aef5b18730faa5bee96c00b74af2ee6b9e0f7f3f7e3e82192508240742057e29d4731d73980e82e2f7e7643c66870c4f99ebbd2b";
    let r = &mut Fixed(0);
    let (sk, pk) = SecretKey::generate::<P192T>(r).unwrap();
    let pk = Key::validate::<P192T>(&pk, sk.key_ref()).unwrap();
    let kref = sk.key_ref().to_vec();
    let direct = Server::<P192T>::from_bytes(&sk.to_bytes()[1..1 + SK_BYTES]).unwrap();
    let (costs, local) = (Stretch::new(19 << 10, 3, 2).unwrap(), Memory::default());
    local.swap(b"", None, Some(&[3; 32])).unwrap();
    let web = Door::open(b"shop", vec![pk], costs, Memory::default(), &local, Failures::in_memory()).unwrap();
    let service = Service::new(b"shop", vec![sk], Quota::accounts(), Quota::moves()).unwrap();
    let visit = |first: Result<Step>, r: &mut Fixed| {
        let Ok(Step::Send(route, msg, call)) = first else { panic!() };
        let answer = service.answer(route, &msg).unwrap();
        let key = web.resume(call, Ok(answer.clone()), r).map(|s| if let Step::Done(k) = s { k } else { panic!() });
        (msg, answer, key)
    };
    let (msg, answer, secret) = visit(web.enrol(b"ann", b"pw", r), r);
    let (record, secret) = (web.records().get(b"ann").unwrap().unwrap(), secret.unwrap());

    let (handle, nonce) = (&record[REF_LEN + 2..REF_LEN + 34], &record[REF_LEN + 46..REF_LEN + 78]);
    let costs = [0, 0, 0x4c, 0, 0, 0, 0, 3, 0, 0, 0, 2];
    let tag = [&b"\x06harden\x04shop\x20"[..], handle].concat();
    let x = hash(&[b"input", b"pw"], DIGEST_BYTES);
    let y = direct.evaluate(&x, &tag).unwrap().as_bytes().to_vec();
    let salt = hash(&[b"salt", &kref, &tag], 32);
    assert_eq!(hex(&salt), "4fbe69445e3d1ca52c7c318d93d3a45fe9ad56d96446c58980aa341b12b67c11");
    assert_eq!(hex(&y), "8e381bb0b3c943c2e78a80de8346001b3cd7844bfb0193c61cbe47eea655e4ee000c2781abada272a33426d10e8ac853e02b75899a99dfa7");
    let hard: Vec<u8> = (0..DIGEST_BYTES).map(|i| u8::from_str_radix(&HARD[2 * i..2 * i + 2], 16).unwrap()).collect();
    let key = hash(&[b"rw", &kref, &tag, &costs, &salt, &x, &y, &hard], DIGEST_BYTES);
    let pad = hash(&[b"envelope pad", &key, nonce, &[0; 8]], 32);
    let head: Vec<u8> = nonce.iter().copied().chain(pad.iter().zip(*secret).map(|(a, b)| a ^ b)).collect();
    let mac = hash(&[b"envelope tag", &key, &head, b"harden", b"ann"], DIGEST_BYTES);
    assert_eq!(record, [&[1, REF_LEN as u8][..], &kref, handle, &costs, &head, &mac].concat());

    let mut check = |user: &[u8], password: &[u8]| {
        let (msg, answer, key) = visit(web.check(user, password, r), r);
        (hash(&[&msg, &answer], 8), key)
    };
    let (right, wrong, none) = (check(b"ann", b"pw"), check(b"ann", b"pv"), check(b"bob", b"pw"));
    assert_eq!((right.1, wrong.1, none.1), (Ok(secret), Err(Error::Denied), Err(Error::Denied)));
    assert_eq!(hex(&hash(&[&msg, &answer, &record, &right.0, &wrong.0, &none.0], 8)), "3c75b8b3d7c58b85");
}
