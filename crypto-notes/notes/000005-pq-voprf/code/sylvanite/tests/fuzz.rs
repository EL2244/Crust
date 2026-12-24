//! Mutation fuzzing of every parser in the core, without the length limits of the API.
//! SYLVANITE_FUZZ sets the number of rounds and SYLVANITE_FUZZ_SEED the seed.
mod common;
use sylvanite_core::params::{DIGEST_BYTES, HW};
use common::Rng;
use sylvanite::Suite;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::{client, keygen, server};

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |x| x.parse().unwrap())
}

fn mutate(rng: &mut Rng, b: &[u8]) -> Vec<u8> {
    let mut b = b.to_vec();
    for _ in 0..1 + rng.below(3) {
        let n = b.len();
        if n < 16 {
            break;
        }
        // Half of the positions are near an end, where headers, nonces and siblings are.
        let at = match rng.below(4) {
            0 => rng.below(n.min(64)),
            1 => n - 1 - rng.below(n.min(12000)),
            _ => rng.below(n),
        };
        let len = (1 + rng.below(64)).min(n - at);
        match rng.below(9) {
            0 => b[at] ^= 1 << rng.below(8),
            1 => b[at..at + len].fill(0),
            2 => b[at..at + len].fill(0xff),
            3 => b.truncate(at),
            4 => b.truncate(n - [1, 8, DIGEST_BYTES][rng.below(3)].min(n)),
            5 => {
                let k = [1, 8, DIGEST_BYTES, 4800][rng.below(4)];
                b.extend(rng.bytes(k))
            }
            6 => drop(b.drain(at..at + len)),
            7 => b.copy_within(at..at + len, rng.below(n - len + 1)),
            _ => b[at..at + len].copy_from_slice(&rng.bytes(len)),
        }
    }
    b
}

fn parsers<S: Suite>() {
    let cx = Ctx::new(S::PARAMS);
    let (pk, sk) = keygen::generate(&cx, &[1; HW]).unwrap();
    let (key, srv) = (keygen::validate(&cx, &pk).unwrap(), server::load_sk(&cx, &sk).unwrap());
    let (short, ek) = (keygen::shorten(&cx, &pk).unwrap(), server::put_ek(&cx, &srv.ek));
    let tag: &[u8] = if S::TAGGED { b"tag" } else { b"" };
    let (request, st) = client::blind(&cx, &key, tag, vec![b"x".to_vec(); S::OUTPUTS], &[2; HW]).unwrap();
    let response = server::blind_evaluate(&cx, &srv, tag, &request).unwrap();
    let mut rng = Rng::new(setting("SYLVANITE_FUZZ_SEED", 0));
    for round in 0..setting("SYLVANITE_FUZZ", 40) {
        let b = mutate(&mut rng, &request);
        assert_eq!(server::blind_evaluate(&cx, &srv, tag, &b).is_ok(), b == request);
        let b = mutate(&mut rng, &response);
        assert_eq!(client::finalize(&cx, &st, &b).is_ok(), b == response);
        let b = mutate(&mut rng, &ek);
        if let Ok(k) = server::load_ek(&cx, &b) {
            assert_eq!(server::put_ek(&cx, &k), b);
        }
        if round % 8 == 0 {
            let b = mutate(&mut rng, &pk);
            assert_eq!(keygen::validate(&cx, &b).is_ok(), b == pk);
            drop(keygen::shorten(&cx, &b));
            let b = mutate(&mut rng, &short);
            assert_eq!(keygen::load_short(&cx, &b).is_ok_and(|k| k.kid == key.kid), b == short);
            let b = mutate(&mut rng, &sk);
            assert_eq!(server::load_sk(&cx, &b).is_ok(), b == sk);
        }
    }
    // Every prefix below 200 bytes, then whole words: every 1000 bytes of the request, and at 64 places in the key.
    for n in (0..200).chain((0..request.len()).step_by(1000)) {
        assert!(server::blind_evaluate(&cx, &srv, tag, &request[..n]).is_err());
    }
    for n in (0..200).chain((0..pk.len() - 2).step_by(pk.len() / 64)) {
        assert!(keygen::validate(&cx, &pk[..if n < 200 { n } else { 2 + n / 8 * 8 }]).is_err());
    }
}

each_suite!(parsers);
