//! New masks for each attempt. A corrupt E1 prepares two attempts on each nonce, starts them on two approved
//! messages and closes both, so no nonce is spent and nothing is released. It reads the challenges and the top
//! values of psi'_B alone, and needs none of its own masks.
use attacks_nunatak::group::{Host, ROLES, generated};
use attacks_nunatak::insider::Insider;
use attacks_nunatak::{judge, report, tops};
use harness::seed::{Seeds, fixed};
use nunatak::engine::{OldNonce, Plan};

#[test]
fn closed_attempts_on_a_reused_nonce() {
    let mut counts = Vec::new();
    for name in ["attacks-nunatak/masks/0", "attacks-nunatak/masks/1", "attacks-nunatak/masks/2"] {
        let seeds = Seeds::Fixed(name);
        let shares = generated(seeds);
        let (mut e1, mut e2, dealer) =
            (Insider::new(&shares[0]), Host::start(&shares[1], seeds), Host::start(&shares[2], seeds));
        let plan = Plan { roles: ROLES, fresh: 16, old: Vec::new(), attempts: (0..16).collect() };
        let first = e1.batch_as_first(&mut e2, &dealer, &plan, &fixed(name, 0)).unwrap();
        let mut one = e2.party.approve(ROLES, b"", b"one").unwrap();
        let mut two = e2.party.approve(ROLES, b"", b"two").unwrap();
        let shown: Vec<tops::Shown> =
            (0..16).map(|t| tops::shown(&e1, &mut e2, &mut one, &first, t, b"one").unwrap()).collect();
        let old = (0..16).map(|number| OldNonce { sid: first.sid, number }).collect();
        let plan = Plan { roles: ROLES, fresh: 0, old, attempts: (0..16).collect() };
        let second = e1.batch_as_first(&mut e2, &dealer, &plan, &fixed(name, 1)).unwrap();
        let again = (0..16).map(|t| tops::shown(&e1, &mut e2, &mut two, &second, t, b"two").unwrap());
        let found = tops::key(&e1, &shown.into_iter().zip(again).collect::<Vec<_>>());
        assert!(!one.released() && !two.released());
        let key = judge::key(&e1.pk, found.as_ref().map(|f| &f.0[..]));
        counts.push(format!("{key} from {} nonces", found.map_or(16, |f| f.1)));
    }
    let none = "no key from 16 nonces";
    report("three keys", &counts.join(", "), &[none; 3].join(", "));
}
