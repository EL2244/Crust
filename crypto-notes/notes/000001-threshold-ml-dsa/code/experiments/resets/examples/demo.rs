//! Prints the plays on Rime and Nilas beside their controls. The others run as tests.
//! cargo run --release -p resets --example demo
use harness::stock;
use resets::{Forgery, NEVER, nilas_sessions, rime_keys, rime_sessions};

fn forged(f: Option<Forgery>) -> &'static str {
    match f {
        Some(f) => {
            stock::assert_verifies(&f.pk, b"", NEVER, &f.sig);
            "forgery that stock verifiers accept"
        }
        None => "no forgery",
    }
}

fn main() {
    for (t, n) in [(2, 3), (3, 5)] {
        for bound in [false, true] {
            let w = rime_sessions::World::new(t, n, bound);
            let name = format!("Rime {t} of {n}, {}", if bound { "bound" } else { "plain" });
            println!("{name}, no good signer, draws repeat: {}", forged(w.two_sessions(&[]).1));
            let (again, f) = w.two_sessions(&[1]);
            println!("{name}, one good signer, draws repeat: nonces repeat {again}, {}", forged(f));
            println!("{name}, no good signer, copy: {:?}", w.copy_after_commit(false));
            println!("{name}, one good signer, copy: {:?}", w.copy_after_commit(true));
        }
    }
    for (bound, copied) in [(false, &[1][..]), (false, &[]), (true, &[1]), (true, &[1, 4])] {
        let result = forged(rime_keys::planted_key(bound, copied));
        println!("Rime 3 of 4, key generation, bound {bound}, copies of {copied:?}: {result}");
    }
    for t in [3, 17] {
        let w = nilas_sessions::World::new(t);
        println!("Nilas T = {t}, one party copied: share read {}", w.one_copied(true));
        println!("Nilas T = {t}, new nonce: share read {}", w.one_copied(false));
        println!("Nilas T = {t}, all copied: {}", forged(w.all_copied(&[])));
        println!("Nilas T = {t}, all but one copied: {}", forged(w.all_copied(&[1])));
        println!(
            "Nilas T = {t}, restart on old draws: (same share, same nonce) {:?}",
            w.restart_on_old_draws(true)
        );
    }
}
