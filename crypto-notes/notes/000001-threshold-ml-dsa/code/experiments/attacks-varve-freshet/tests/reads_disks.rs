//! Freshet beside read holdings. Parties prepare a session and vote by the calls of the crate, in sessions of one or two
//! views with two spare nonce lots and one spare key lot. Lines marked so take the session from the ideal dealer of
//! the crate. The thief reads and steers the links, and holds no identity key of a party that it only reads. Unless a
//! line says otherwise, it picks the parties that it corrupts, reads or lets vote first for the widest gap between two
//! short solutions.
#[path = "../../../freshet/tests/common/mod.rs"]
mod common;
#[path = "shared/reads_prepare.rs"]
mod prepare;
#[path = "shared/freshet.rs"]
mod shared;
#[path = "shared/reads_slots.rs"]
mod short;
#[path = "../../../freshet/tests/support/mod.rs"]
mod support;

use attacks_varve_freshet::outcome;
use common::lie::{encoded, first_key, in_clear, order, second_votes, through};
use common::{FIRST, committee, notarize, open, session};
use freshet::{Holding, label};
use harness::seed::Seeds;
use mldsa::ring::{add, multiply};
use prepare::{from_shares, key_share, nonce_share, proposal, rival, second_key, signed, with_makers};
use quorum_lock::field::{Elem, ZERO};
use shared::{prepared, unpadded};
use short::best_set;

/// No heap is read here.
mod memory {
    pub fn within<T>(_: u16, call: impl FnOnce() -> T) -> T {
        call()
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Read {
    Nothing,
    Columns,
    Holding,
}

/// Who the cheaters and the first voters are.
#[derive(Clone, Copy, Debug)]
enum Pick {
    Both,
    /// The cheaters are the last f parties.
    Voters,
    /// The cheaters are the first f parties, and the next ones vote first.
    Nobody,
}

/// A block is notarized, and the network shows the notarization to one honest party after the other, until the thief
/// has a finalization.
fn one_read(n: usize, read: Read, pick: Pick) -> String {
    let c = committee(n, Seeds::Fixed("one read"));
    let (st, f, m) = (&c.setting, c.setting.f, proposal(FIRST, FIRST - 1, b"a block"));
    let mut s = if n < 64 { prepared(&c, 2) } else { session(&c, 2, 2) };
    let mut turn = match pick {
        Pick::Both => best_set(st, &[], st.degree, &c.all()),
        Pick::Voters => best_set(st, &c.all()[st.t..], st.degree - f, &c.all()[..st.t]),
        Pick::Nobody => Vec::new(),
    };
    turn.extend(c.all().into_iter().filter(|i| !turn.contains(i)).collect::<Vec<_>>());
    let victim = if read == Read::Holding { turn.remove(f) } else { turn[n - 1] };
    let (cheaters, honest) = turn.split_at(f);

    // Both polynomials at X = 0, from the columns of the cheaters and the column that is read, or zero in its place.
    let dig = label::digest(&s.table.tab, &m);
    let seen = [cheaters, &[victim]].concat();
    let at_zero = |key: &dyn Fn(&Holding) -> Elem| {
        let one =
            |i: &usize| if *i == victim && read == Read::Nothing { ZERO } else { key(&s.holdings[i - 1]) };
        through(st, &seen, &seen.iter().map(one).collect::<Vec<_>>())
    };
    let (phi, psi) = (at_zero(&|h| first_key(&s.table, h, 0, &dig)), at_zero(&|h| second_key(&s.table, h)));
    let salt = label::salt(&dig, &encoded(&phi));

    let notarization = notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap().0;
    let true_salt = label::salt(&dig, &notarization[64..st.claim_len()]);
    let opened = open(&c, &m, &notarization);
    let mut votes = second_votes(&mut s, &m, &opened, cheaters);
    for k in 0..=honest.len() {
        let mut points = order(&votes);
        let mut shares = unpadded(&s.table, &m, &votes).unwrap_or_else(|| in_clear(st, &dig, &psi, &votes));
        if read == Read::Holding {
            let (holding, challenge) = (&s.holdings[victim - 1], opened.challenge(&s.table).unwrap().c);
            let (key, nonce) = (key_share(&s.table, holding), nonce_share(&s.table, holding, 0));
            let times = key.as_chunks().0.iter().flat_map(|p| multiply(&challenge, p));
            shares.insert(0, times.zip(nonce).map(|(x, y)| add(x, y)).collect());
            points.insert(0, victim);
        }
        if signed(&s, &m, &notarization, &points, &shares).is_some() {
            let (ahead, fork) = (salt == true_salt, rival(&c, &mut s, cheaters, &honest[..k], &c.all()));
            let by = if n < 64 { "" } else { " (ideal dealer)" };
            let size = format!("N = {n}{by}, f = {f}, slots {}, N - 2f = {}", st.slots, n - 2 * f);
            let gain = format!("salt ahead: {ahead}, honest votes that sign: {k}, fork: {fork}");
            return format!("{size}, read {read:?}, picks {pick:?}: {gain}");
        }
        votes.extend(second_votes(&mut s, &m, &opened, &honest[k..k + 1]));
    }
    unreachable!()
}

#[test]
fn one_read_beside_f_cheaters() {
    let play = |n| [Read::Nothing, Read::Columns, Read::Holding].map(|read| one_read(n, read, Pick::Both));
    let mut got: Vec<_> =
        [4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 25, 37, 64, 100, 128].into_iter().flat_map(play).collect();
    let play = |n| [Pick::Voters, Pick::Nobody].map(|pick| one_read(n, Read::Columns, pick));
    got.extend([10, 13, 16, 25, 100].into_iter().flat_map(play));
    outcome("freshet-one-read", &got);
}

const SIZES: [usize; 9] = [4, 6, 7, 10, 12, 13, 16, 25, 37];

/// The thief reads holdings and sees no view. All dealers were honest.
fn holdings(sizes: &[usize], most: usize) -> Vec<String> {
    let mut got = Vec::new();
    for &n in sizes {
        let c = committee(n, Seeds::Fixed("holdings"));
        let (s, f) = (prepared(&c, 1), c.setting.f);
        for more in 0..=most {
            let (set, deviation) =
                (best_set(&c.setting, &[], f + more, &c.all()), 90.5 * ((f + 1) as f64).sqrt());
            let gave = from_shares(&s, &set, &[[0; 256]; 5], deviation, FIRST);
            got.push(format!("N = {n}, slots {}, f + {more} holdings: {gave}", c.setting.slots));
        }
    }
    got
}

#[test]
fn read_holdings() {
    outcome("freshet-read-holdings", &holdings(&SIZES, 3));
}

/// The same at three sizes, up to one holding beyond f. The variant freshet-one-slot runs it with one slot.
#[test]
fn one_holding_more_than_f() {
    outcome("freshet-one-holding-more", &holdings(&[4, 10, 25], 1));
}

/// A corrupt coordinator names the f cheaters and one honest dealer as makers of the key. Then holdings are read, and
/// no view is seen.
#[test]
fn read_holdings_beside_corrupt_makers() {
    let mut got = Vec::new();
    for n in SIZES {
        let c = committee(n, Seeds::Fixed("makers"));
        for more in 0..3 {
            let set = best_set(&c.setting, &[], c.setting.f + more, &c.all());
            let corrupt = &set[..c.setting.f];
            let honest = c.all().into_iter().find(|i| !corrupt.contains(i)).unwrap();
            let (wire, decision, plan, s) =
                with_makers(&c, support::shape(1, 1, 2, 1), corrupt, honest, &c.all());
            let gave = from_shares(&s, &set, &wire.key(&decision, &plan, &wire.own), 90.5, FIRST);
            got.push(format!(
                "N = {n}, slots {}, f makers and {more} read, no view: {gave}",
                c.setting.slots
            ));
        }
    }
    outcome("freshet-read-holdings-makers", &got);
}
