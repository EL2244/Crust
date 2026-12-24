//! The dealer and the calls on stored bytes leave nothing on the stack, and coordinators leave no fresh bytes there.
#![cfg(target_os = "linux")]
mod common;
#[path = "../../common/ct/tests/support/left.rs"]
mod left;

use harness::Meter;
use harness::seed::Seeds;
use mldsa::Xof;
use nunatak_stateless::Abort;
use nunatak_stateless::coordinator::Coordinator;
use nunatak_stateless::keygen::coordinator::Coordinator as KeygenCoordinator;
use nunatak_stateless::keygen::disk::Disk;
use nunatak_stateless::keys::{self, Keys};
use nunatak_stateless::link;
use nunatak_stateless::oracle::{RULES, view_at};
use nunatak_stateless::party::Party;
use nunatak_stateless::sign;
use std::hint::black_box;
use std::os::unix::fs::FileExt;

#[test]
fn a_dealer_wipes_its_frames() {
    let (mut pk, mut sk) = (vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::sign::keygen(mldsa::Set::MlDsa65, &[3; 32], &mut pk, &mut sk));
    let import = left::left(|| drop(keys::import(&sk, &[5; 32]).unwrap()));
    let generate = left::left(|| drop(keys::generate(&[5; 32]).unwrap()));
    assert!(
        import.wiped() && generate.wiped() && import.bytes + generate.bytes < 256,
        "{import:?} {generate:?}"
    );
}

/// Keys that are refused at the last test, so that no value comes back and all that is left lies in dead frames.
#[test]
fn the_reader_of_keys_wipes_its_frames() {
    let mut stored = keys::generate(&[5; 32]).unwrap().1[1].clone();
    let end = stored.len() - 64;
    stored[end - 5] = 255;
    let digest = view_at(RULES, b"stored-keys", &stored[..end]);
    stored[end..].copy_from_slice(&digest);
    let left = left::left(|| assert!(Keys::decode(&stored).is_err()));
    assert!(left.wiped() && left.bytes < 256, "{left:?}");
    let control = left::left(|| black_box(&mut [7u8; 16 << 10]).fill(7));
    assert!(control.bytes >= 256, "the control: {control:?}");
}

#[test]
fn a_party_starts_on_a_stack_of_512_kib() {
    let stored = keys::generate(&[5; 32]).unwrap().1[1].clone();
    let start = move || Party::decode(&stored).is_ok();
    assert!(std::thread::Builder::new().stack_size(512 << 10).spawn(start).unwrap().join().unwrap());
}

/// What a call with few frames leaves. It runs below some room, where the search reads.
fn deep(call: &(dyn Fn() + Sync)) -> left::Left {
    left::left(|| {
        let room = black_box([0u8; 4096]);
        black_box(call)();
        black_box(&room);
    })
}

#[test]
fn the_writer_of_keys_and_the_notice_of_a_refusal_wipe_their_frames() {
    let party = Party::decode(&keys::generate(&[5; 32]).unwrap().1[1]).unwrap();
    let encode = deep(&|| drop(party.keys().encode()));
    let notice = deep(&|| assert!(party.stop_notice(b"request", Abort::Link)[0] != [0; 32]));
    assert!(encode.bytes < 256 && notice.bytes < 256, "{encode:?} {notice:?}");
}

#[test]
fn the_calls_on_a_disk_wipe_their_frames() {
    let (purpose, mut parties) = common::keygen_parties(Seeds::Fixed("stack"));
    common::run_keygen(&mut Meter::new(4), &purpose, &mut parties);
    let (disk, bytes) = (parties[1].disk(), parties[1].disk().encode());
    // A disk that is read is not dropped, so that the frames of its drop do not count.
    let head = deep(&|| std::mem::forget(Disk::head(&bytes).unwrap()));
    let decode = deep(&|| std::mem::forget(Disk::decode(&bytes).unwrap()));
    let encode = deep(&|| drop(disk.encode()));
    assert!(head.bytes < 256 && decode.bytes < 256 && encode.bytes < 256, "{head:?} {decode:?} {encode:?}");
}

/// Whether the stack of a thread holds one of the secrets after a caller has moved the value of a call to the heap.
fn stays<T>(secrets: &[&[u8]], call: impl Fn() -> T + Sync) -> bool {
    #[inline(never)]
    fn keep<T>(call: &dyn Fn() -> T) -> Box<T> {
        Box::new(black_box(call()))
    }
    /// The call runs below some room, which the read of the stack takes for its own frames.
    #[inline(never)]
    fn below<T>(call: &dyn Fn() -> T) -> Box<T> {
        let room = black_box([0u8; 4096]);
        let kept = keep(call);
        black_box(&room);
        kept
    }
    let read = || {
        let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; 1 << 20]);
        let _kept = below(&call);
        let top = black_box(&raw const stack) as u64;
        memory.read_exact_at(&mut stack, top - (1 << 20)).unwrap();
        secrets.iter().any(|x| stack.windows(x.len()).any(|w| w == *x))
    };
    std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(s, read).unwrap().join().unwrap()
    })
}

#[test]
fn a_value_that_is_read_holds_its_secrets_on_the_heap() {
    let (purpose, mut parties) = common::keygen_parties(Seeds::Fixed("stack"));
    let stored = common::run_keygen(&mut Meter::new(4), &purpose, &mut parties).stored[1].clone().unwrap();
    let (disk, bytes, keys) = (parties[1].disk(), parties[1].disk().encode(), Keys::decode(&stored).unwrap());
    let on_disk = [&disk.sigma[..], &disk.parts[0].as_ref().unwrap().p];
    let held = [&keys.seeds[0][..], &keys.pair[0], &keys.cookie[..]];
    assert!(stays(&on_disk, || disk.sigma), "the control");
    let left = [
        stays(&on_disk, || Disk::head(&bytes).unwrap()),
        stays(&on_disk, || Disk::decode(&bytes).unwrap()),
        stays(&held, || Keys::decode(&stored).unwrap()),
        stays(&held, || Party::decode(&stored).unwrap()),
    ];
    assert_eq!(left, [false; 4], "a head, a disk, keys, a party");
}

/// The last 32 bytes of the state of F after each whole block, from the block of the key on. Whoever holds one of
/// these states can form each value of F under the key.
fn keyed_states(key: &[u8; 32], purpose: &[u8], input: &[u8]) -> Vec<Vec<u8>> {
    let string = |s: &[u8]| match 8 * s.len() {
        bits @ ..256 => [&[1, bits as u8][..], s].concat(),
        bits => [&[2, (bits >> 8) as u8, bits as u8][..], s].concat(),
    };
    let mut all = [vec![1, 136], string(b"KMAC"), string(b"nunatak-stateless/prf")].concat();
    all.resize(136, 0);
    all.extend([vec![1, 136], string(key)].concat());
    all.resize(272, 0);
    all.extend([RULES.to_le_bytes().to_vec(), string(purpose), string(input)].concat());
    let (mut state, mut out) = ([0u64; 25], Vec::new());
    for block in all.as_chunks::<136>().0 {
        for (i, byte) in block.iter().enumerate() {
            state[i / 8] ^= (*byte as u64) << (8 * (i % 8));
        }
        mldsa::keccak::keccak_p(&mut state, 24);
        out.push(state[21..].iter().flat_map(|lane| lane.to_le_bytes()).collect());
    }
    out.split_off(1)
}

#[test]
fn coordinators_leave_no_fresh_bytes_on_the_stack() {
    let fresh: [u8; 32] = Seeds::Fixed("stack").get("stamps", 0, 0);
    let keys = Keys::decode(&keys::generate(&[5; 32]).unwrap().1[1]).unwrap();
    let signing = || {
        Coordinator::new(&keys.pk, keys.kd, b"", b"m", &fresh, 1, 1, 0, 2, common::four_triples()).unwrap()
    };
    let (purpose, _) = common::keygen_parties(Seeds::Fixed("stack"));
    let (key, secret) = common::coordinator_key(0);
    let keygen = || KeygenCoordinator::new(&purpose, &key, &secret, &fresh).unwrap();
    let disk = keygen().disk();
    // The third stamp is the last one of the first requests of a signing. The input of a stamp of key generation
    // fills no block, so the first state serves for it.
    let mu = sign::mu(&keys.tr(), &link::formatted(b"", b"m").unwrap());
    let input = [&keys.kd[..], &mu, &2u64.to_le_bytes()].concat();
    let states = keyed_states(&fresh, b"stamp", &input);
    let sought = [&fresh[..], &states[0], &states[1]];
    let keyed = || Xof::kmac256(&fresh, b"nunatak-stateless/prf");
    let later = || {
        let mut x = keyed().with(&RULES.to_le_bytes());
        x.absorb_string(b"stamp");
        x.absorb_string(&input);
        x
    };
    let controls = [stays(&sought[..1], || fresh), stays(&sought[1..2], keyed), stays(&sought[2..], later)];
    assert_eq!(controls, [true; 3], "the controls");
    let left = [
        stays(&sought, || link::stamp(&fresh, &keys.kd, &mu, 2)),
        stays(&sought, signing),
        stays(&sought, || signing().requests()),
        stays(&sought, keygen),
        stays(&sought, || KeygenCoordinator::restart(&purpose, &key, &secret, &fresh, &[], &disk).unwrap()),
        stays(&sought, || keygen().requests()),
    ];
    assert_eq!(left, [false; 6], "signing: a stamp, new, requests; key generation: new, restart, requests");
}
