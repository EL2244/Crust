//! Signing on batches of the trusted party, against the standard's own signer.
mod common;

use common::World;
use harness::Meter;
use harness::meter::Phase;
use harness::seed::Seeds;
use mldsa::Set::MlDsa65;
use seed_engine::keys::Long;
use yedoma::ideal::Twist;
use yedoma::profile::Profile;

fn world(p: &Profile, run: u64) -> World {
    let mut w = World::dealt(p, Long::Aes, Seeds::Run(run));
    w.ideal = Some(Twist::default());
    w
}

fn profiles() -> Vec<Profile> {
    let varying = Profile { n: 4, m: 4, t: 3, fixed: false, ..Profile::least(1) };
    let named = Profile { n: 5, m: 4, t: 3, ..Profile::least(1) };
    let approved = Profile { approval: true, ..Profile::least(2) };
    let flat = Profile { n: 4, m: 4, t: 4, flat: true, ..Profile::least(1) };
    let free = Profile { n: 5, m: 5, t: 4, flat: true, fixed: false, ..Profile::least(1) };
    let [a, b, c] = [1, 2, 4].map(Profile::least);
    let [d, e, f] = [1, 2, 4].map(Profile::packed);
    vec![a, b, c, varying, named, approved, flat, free, d, e, f]
}

/// The nonces are those of the stock signer's loop, so the signatures are equal byte for byte.
#[test]
fn a_run_gives_the_bytes_of_the_stock_signer() {
    for (p, at_once) in profiles().iter().flat_map(|p| [(p, 1), (p, 4)]) {
        let (mut w, message) = (world(p, 1), b"equal bytes");
        let (key, sk) = (w.secret(), common::stock_key(&w.seeds.get("key", 0, 0)).1);
        let mu = mldsa::hash::mu(&key.tr, b"", message).unwrap();
        let rho = mldsa::Xof::shake256().with(&key.key).with(&[0; 32]).with(&mu).digest64();
        let nonce = |k: u32| {
            let mut y = [[0; 256]; 5];
            mldsa::sample::expand_mask(MlDsa65, &rho, 5 * k, &mut y);
            y.as_flattened().to_vec()
        };
        w.ideal = Some(Twist { nonces: (0..40).map(nonce).collect(), ..Twist::default() });
        w.coordinator.at_once = at_once;
        let (mut m, mut want) = (Meter::new(p.n), vec![0; MlDsa65.sig_len()]);
        assert!(mldsa::sign(MlDsa65, &sk, b"", message, &[0; 32], &mut want));
        assert!(w.sign(&mut m, b"", message, 30).unwrap() == want, "{p:?}");
    }
}

/// Free parts K and F may lie in different turns or slots.
#[test]
fn small_batches_with_parts_ahead_go_on() {
    for (p, size) in
        [Profile::least(2), Profile::packed(4), Profile::packed(1)].iter().flat_map(|p| [(p, 1), (p, 2)])
    {
        let mut w = World::dealt(p, Long::Aes, Seeds::Run(3));
        (w.ideal, w.coordinator.ahead) = (Some(Twist::default()), true);
        for i in 0..12u8 {
            w.sign(&mut Meter::new(p.n), b"", &[i], size).unwrap();
        }
    }
}

#[test]
fn pools_serve_many_messages() {
    for (p, ahead) in profiles().iter().flat_map(|p| [(p, false), (p, true)]) {
        let (mut w, mut m) = (world(p, 2), Meter::new(p.n));
        w.coordinator.ahead = ahead;
        for i in 0..12u8 {
            w.sign(&mut m, b"ctx", &[i], 10).unwrap();
        }
        let (online, c) = (m.of(Phase::Online), w.coordinator.counts);
        println!(
            "{p:?} {ahead}: {c:?}, rounds {}, sent {:?}, held {:?}",
            online.rounds,
            online.sent,
            w.parties[0].held()
        );
    }
}
