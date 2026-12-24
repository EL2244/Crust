//! A generator in user space repeats itself after a fork, so one worker may publish the bytes that another blinds with.
mod common;
use sylvanite_core::params::DIGEST_BYTES;
use common::{Fixed, refs};
use sylvanite::rand_core::{TryCryptoRng, TryRng};
use sylvanite::{B192, Coins, Error, PublicKey, Server, Suite, V192T};
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::{client, linalg, pack, server, tags, transcript, wire, xof};

/// The same bytes as `Fixed`, as an application would pass them.
struct Forked(Fixed);

impl TryRng for Forked {
    type Error = core::fmt::Error;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        self.0.try_next_u32()
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        self.0.try_next_u64()
    }
    fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), Self::Error> {
        self.0.try_fill_bytes(out)
    }
}

impl TryCryptoRng for Forked {}

fn forked() -> Forked {
    Forked(Fixed(vec![5; 4096]))
}

/// The server knows the generator's bytes. Returns whether it finds the PIN, and whether a wrong answer passes.
fn attack(rng: &mut impl Coins, known: &[u8; DIGEST_BYTES]) -> (bool, bool) {
    let (srv, pk) = Server::<V192T>::from_seed(&[1; DIGEST_BYTES]).unwrap();
    let (pin, info) = (b"417", b"account");
    let (request, state) = PublicKey::<V192T>::validate_any(&pk).unwrap().blind(pin, info, rng).unwrap();
    let cx = Ctx::new(V192T::PARAMS);
    let sk = server::load_sk(&cx, &srv.to_bytes()).unwrap();
    let ct = &request[..8 * wire::ct_words(&cx)];
    let (u, v) = wire::get_ct(&cx, &pack::bytes_to_words(ct).unwrap()).unwrap();
    let mut z = server::decrypt(&cx, &sk.st, &u, &v);
    // A guess is right if it gives the value of an empty check slot.
    let hit = (0..1000).map(|g| vec![format!("{g:03}").into_bytes()]).find_map(|x| {
        let seed = client::hedge(&cx, &transcript::digest_from_bytes(known), &sk.key.kid, info, &x);
        let sigma = xof::hash(tags::tag(cx.s.id, tags::BLIND_SEED, 0), &seed);
        let src = client::sources(&cx, &sigma);
        let j = (1..cx.s.slots).find(|&j| src[j] != 0)?;
        let w = client::gaussian_blocks(&cx, &cx.s.lad_w, tags::X_W, &sigma, cx.len_m());
        let value = cx.sl.pi(&cx.fc, &w, linalg::slot_base(cx.s.deg, cx.s.s, j), cx.s.s);
        (cx.fc.eq(&value, &z[j]) == 1).then_some((x, src))
    });
    let found = hit.as_ref().is_some_and(|h| h.0[0] == pin);
    let src = hit.map_or((0..cx.s.slots as u32).map(|j| j % 2).collect(), |h| h.1);
    let mark = cx.fc.from_wide(&[3; 12]);
    for j in 0..cx.s.slots {
        if src[j] == 0 {
            z[j] = cx.fc.mul(&z[j], &mark);
        }
    }
    let out = state.finalize(&server::respond(&cx, &sk.key.kid, info, ct, &z));
    (found, out.is_ok_and(|y| y != srv.evaluate(pin, info).unwrap()))
}

#[test]
fn known_bytes_give_the_server_nothing() {
    assert_eq!(attack(&mut Fixed(vec![5; DIGEST_BYTES]), &[5; DIGEST_BYTES]), (true, true), "the attack works on unmixed bytes");
    assert_eq!(attack(&mut forked(), &[5; DIGEST_BYTES]), (false, false));
}

#[test]
fn repeated_bytes_repeat_nothing() {
    let generate = || Server::<B192>::generate(&mut forked()).unwrap();
    let ((srv, pk), (other, _)) = (generate(), generate());
    assert_ne!(srv.key_ref(), other.key_ref());
    let key = PublicKey::<B192>::validate(&pk, &srv.key_ref()).unwrap();
    let inputs = vec![vec![7; 16]; 31];
    let blind = || key.blind_batch(&refs(&inputs), b"", &mut forked()).unwrap().0;
    let (a, b) = (blind(), blind());
    assert!(a.chunks(49).zip(b.chunks(49)).take(40).all(|(x, y)| x != y));
}

#[test]
fn every_byte_is_mixed() {
    let (mut a, mut b) = ([0; 1000], [0; 1000]);
    forked().coins(&mut a).unwrap();
    forked().coins(&mut b).unwrap();
    assert!(a.windows(8).zip(b.windows(8)).all(|(x, y)| x != y));
    // A generator that fails is not replaced, and nothing is left in the buffer.
    assert_eq!(Forked(Fixed(vec![])).coins(&mut a), Err(Error::Rng));
    assert_eq!(a, [0; 1000]);
}

#[test]
fn the_applications_mix_too() {
    let s = sylvanite::scheme::Scheme::from_name("P192T").unwrap();
    let (srv, pk) = s.generate(&mut forked()).unwrap();
    assert_ne!(pk, s.generate(&mut forked()).unwrap().1);
    let key = <sylvanite::scheme::Dispatch as sylvanite::scheme::Schemes>::validate(s.code(), &pk, &srv.key_ref()).unwrap();
    let blind = || key.blind(&[b"x"], b"", &mut forked()).unwrap().0;
    assert_ne!(blind()[..49], blind()[..49]);
}
