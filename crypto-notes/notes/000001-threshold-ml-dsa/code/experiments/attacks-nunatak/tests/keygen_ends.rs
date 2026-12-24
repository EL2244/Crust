//! How a run of key generation can end under all rules: who sees the public key first, a party that stops until the
//! key suits it, and a share at one honest party alone.
use attacks_nunatak::group::ROLES;
use attacks_nunatak::report;
use attacks_nunatak::ring::{SET, plus, polys, unpack, whole_t};
use attacks_nunatak::runs::{Opened, Sent, Setting, piece};
use attacks_nunatak::wire::{Pairs, public_piece};
use harness::seed::Seeds;
use mldsa::sample::expand_a;
use nunatak::Roles;

/// rho as party p forms it from the message of a round, if this message has room for the piece that p lacks.
fn rho(pairs: &Pairs, p: usize, record: &[Sent], step: usize) -> Option<[u8; 32]> {
    let (from, other) = ((p + 1) % 3, (p + 2) % 3);
    let message = Some(&record[step - 2][from][p]).filter(|m| m.len() >= 64)?;
    let value = pairs.opened(step, from, p, message);
    Some(std::array::from_fn(|i| value[i] ^ pairs.rho(from)[i] ^ pairs.rho(other)[i]))
}

/// t in the same way, from the last 4,416 bytes of a body.
fn t(
    pairs: &Pairs,
    roles: Roles,
    p: usize,
    record: &[Sent],
    step: usize,
    rho: &[u8; 32],
) -> Option<Vec<u32>> {
    let (from, other, matrix) = ((p + 1) % 3, (p + 2) % 3, expand_a(SET, rho));
    let message = Some(&record[step - 2][from][p]).filter(|m| m.len() >= 4416 + 32)?;
    let body = pairs.opened(step, from, p, message);
    let held = |j| public_piece(&matrix, &piece(pairs, roles, j, record));
    Some(plus(&plus(&held(from), &held(other)), &unpack(&body[body.len() - 4416..], 1536, 23)))
}

#[test]
fn who_sees_the_public_key_first() {
    for roles in [ROLES, Roles { dealer: 2, first: 1, second: 0 }] {
        let s = Setting::generation(roles, Seeds::Fixed("attacks-nunatak/ends/first"));
        let Opened { heard, run, sent, .. } = s.opened([(0, 0); 3]);
        let (shares, record) = run.recorded(sent);
        let (true_rho, true_t) =
            (shares[0].pk()[..32].try_into().unwrap(), whole_t(shares[0].pk(), shares[0].t0()));
        let rounds = |p: usize| {
            let pairs = heard.pairs_of(&[(p, s.own(p, 0))]);
            let first = (2..9).find(|&step| rho(&pairs, p, &record, step) == Some(true_rho)).unwrap();
            let sees =
                |&step: &usize| t(&pairs, roles, p, &record, step, &true_rho).as_ref() == Some(&true_t);
            (first, (first..9).find(sees).unwrap())
        };
        let outcome = format!("{:?}", [2, 0, 1].map(rounds));
        let name = format!("E1 = {}, rounds that give rho and t to D, D + 1 and D + 2", roles.first);
        report(&name, &outcome, "[(5, 7), (5, 7), (6, 6)]");
    }
}

/// Party D + 2 forms pk after round 6, and goes on only if the low four bits of its last byte are zero. The callers
/// start a new run after each stop, with no cap on stopped runs.
#[test]
fn a_party_stops_until_the_key_suits_it() {
    let (p, mut stops) = (1, Vec::new());
    for name in ["attacks-nunatak/ends/0", "attacks-nunatak/ends/1", "attacks-nunatak/ends/2"] {
        let s = Setting::generation(ROLES, Seeds::Fixed(name));
        let attempt = |n: u64| {
            let Opened { heard, mut run, sent, .. } = s.opened([(n, n); 3]);
            let (pairs, mut record) = (heard.pairs_of(&[(p, s.own(p, n))]), vec![sent]);
            for _ in 3..7 {
                record.push(run.round(record.last().unwrap()).unwrap());
            }
            let rho = rho(&pairs, p, &record, 6).unwrap();
            let mut pk = vec![0; SET.pk_len()];
            let mut whole = polys(&t(&pairs, ROLES, p, &record, 6, &rho).unwrap());
            mldsa::sign::split_public(SET, &rho, &mut whole, &mut pk);
            (pk[1951] & 15 == 0).then(|| run.carried(record.pop().unwrap()).unwrap())
        };
        let (n, shares) = (0..).find_map(|n| attempt(n).map(|shares| (n, shares))).unwrap();
        assert!(shares.iter().all(|share| share.pk()[1951] & 15 == 0));
        stops.push(n);
    }
    report("stops before a key with four chosen bits", &format!("{stops:?}"), "[11, 28, 13]");
}

/// C changes a byte of its last message to L alone.
#[test]
fn a_share_at_one_honest_party_alone() {
    let seeds = Seeds::Fixed("attacks-nunatak/ends/alone");
    for (name, s, last) in
        [("generation", Setting::generation(ROLES, seeds), 8), ("import", Setting::import(seeds), 3)]
    {
        let play = |[v, l, c]: [usize; 3]| {
            let Opened { mut run, sent, .. } = s.opened([(0, 0); 3]);
            run.change(c, |state| state.with_fault(last, l, 0));
            let ended = run.rest(sent, |_, _| ()).unwrap();
            ended[v].as_ref().unwrap().is_ok() && ended[l].as_ref().unwrap().is_err()
        };
        let all = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
        let split = all.into_iter().filter(|&n| play(n)).count();
        report(name, &format!("V keeps and L refuses in {split} of 6"), "V keeps and L refuses in 6 of 6");
    }
}
