//! A busy nonce. Nobody is corrupt, and the network reads and carries frames, whose headers have no MAC. At each start
//! of the group E1 runs in several processes that hold the same free nonces, beside one process of E2 and one of the
//! dealer, on new draws. Each process of E1 has an attempt prepared on each nonce, and the network hands E2 their
//! starts in one session and holds the opens back. Two messages 3 on a nonce differ by d = 8 (c - c') s for piece A
//! of s1, and a signature from the last start shows c'. With u = 1 / (8 s) the hidden challenge is c = d u + c'. It
//! has the length of c', which is one linear equation in the 256 values of u at the roots and 128 products. Three
//! sets of roles, with parties 0 and 1 as E1, show the three pieces.
use attacks_nunatak::frame::{self, Item, Kind};
use attacks_nunatak::group::{Host, batch, generated, session};
use attacks_nunatak::insider::opened;
use attacks_nunatak::linear::{each, solve};
use attacks_nunatak::ring::{SET, inverse_number, minus, plus, poly, quotient};
use attacks_nunatak::{judge, report};
use harness::seed::Seeds;
use mldsa::Poly;
use mldsa::ring::{intt, mul, ntt, sub};
use mldsa::sample::challenge;
use nunatak::keygen::Share;
use nunatak::party::Signed;
use nunatak::{Abort, Roles};

const SEEDS: Seeds = Seeds::Fixed("attacks-nunatak/busy");
const PROCESSES: usize = 16;
/// The network hands E2 no further start after an open of this process or a later one.
const LATE: usize = 10;
const UNKNOWNS: usize = 383;

/// The values psi_A of one nonce: those of the attempt that signed, with its challenge, and those of the others.
struct Read {
    signed: Vec<u32>,
    c: Poly,
    others: Vec<Vec<u32>>,
}

/// What one start of the group shows.
#[derive(Default)]
struct Seen {
    read: Vec<Read>,
    nonces: usize,
    refused: usize,
    most: usize,
}

/// An item at another position.
fn moved(item: &Item, position: usize) -> Item {
    Item::at(item.kind, position, item.message.clone())
}

/// The processes of E1 after one batch and one session. The first runs them. The others start on its draw and clock
/// and take the recorded messages, so they hold what a clone would. All go on with draws of their own.
fn processes(hosts: &mut [Host], share: &Share, roles: Roles, start: u64) -> Vec<Host> {
    let plan = hosts[roles.first].party.plan(roles, 32);
    let made = batch(hosts, plan.clone()).unwrap();
    let mut approval = hosts[roles.second].party.approve(roles, b"", b"first").unwrap();
    let frames = session(hosts, roles, &mut approval, b"first", 32).unwrap().sent;
    hosts[roles.second].party.abandon();
    let copy = |_| {
        let mut host = Host::start(share, SEEDS);
        (host.draw, host.clock) = (start, start);
        assert_eq!(host.begin(plan.clone()).unwrap(), made[0]);
        assert_eq!(host.party.ask(&made[1]).unwrap(), made[2]);
        assert_eq!(host.party.dealt(&made[3]).unwrap(), made[4]);
        for i in (5..made.len()).step_by(2) {
            assert_eq!(host.party.exchange(&made[i]).unwrap().as_ref(), made.get(i + 1));
        }
        assert_eq!(host.party.sign(roles, b"", b"first", 32).unwrap(), frames[0]);
        for i in (1..frames.len()).step_by(2) {
            match host.party.signing(&frames[i]) {
                Ok(Signed::Send(next)) => assert_eq!(next, frames[i + 1]),
                _ => assert_eq!(i + 1, frames.len()),
            }
        }
        host
    };
    let mut all: Vec<Host> = (1..PROCESSES).map(copy).collect();
    all.insert(0, std::mem::replace(&mut hosts[roles.first], Host::start(share, SEEDS)));
    all.iter_mut().enumerate().for_each(|(p, host)| host.draw = start + p as u64 + 1);
    all
}

/// One start of the group. Each process has all free nonces prepared again, and they serve in turn, each under a new
/// approval of one message. A process that closes an attempt starts the next one in the same frame, and the network
/// keeps this start for the next approval. The others time out and are called again.
fn play(shares: &[Share], roles: Roles, start: u64) -> Seen {
    let mut hosts = Host::all(shares, SEEDS);
    hosts.iter_mut().for_each(|host| (host.draw, host.clock) = (start, start));
    let mut firsts = processes(&mut hosts, &shares[roles.first], roles, start);
    let free = firsts[0].party.plan(roles, 32).old.len();
    for first in &mut firsts {
        let plan = first.party.plan(roles, free);
        std::mem::swap(first, &mut hosts[roles.first]);
        batch(&mut hosts, plan).unwrap();
        std::mem::swap(first, &mut hosts[roles.first]);
    }
    let e2 = &mut hosts[roles.second].party;
    let (mut seen, mut kept) = (Seen { nonces: free, ..Seen::default() }, vec![None; PROCESSES]);
    for _ in 0..free {
        let (mut approval, mut opens, mut over) =
            (e2.approve(roles, b"", b"second").unwrap(), Vec::new(), false);
        for (p, first) in firsts.iter_mut().enumerate() {
            let again = || (0, frame::read(&first.party.sign(roles, b"", b"second", 1).unwrap()).remove(0));
            let (at, begun): (usize, Item) = kept[p].take().unwrap_or_else(again);
            if over {
                continue;
            }
            let answer = match e2.cosign(&mut approval, &frame::write(p == 0, &[begun])) {
                Ok(answer) => frame::write(false, &[moved(&frame::read(&answer)[0], at)]),
                Err(why) => {
                    assert_eq!(why, Abort::Used);
                    (seen.refused, over) = (seen.refused + 1, true);
                    continue;
                }
            };
            let Ok(Signed::Send(next)) = first.party.signing(&answer) else { panic!("a close or an open") };
            for item in frame::read(&next) {
                match item.kind {
                    Kind::Open => opens.push((p, item)),
                    Kind::Close => {
                        drop(e2.cosign(&mut approval, &frame::write(false, &[moved(&item, p)])).unwrap())
                    }
                    _ => kept[p] = Some((at + 1, item)),
                }
            }
            over = p >= LATE && opens.last().is_some_and(|open| open.0 == p);
        }
        seen.most = seen.most.max(opens.len());
        if let [others @ .., (p @ LATE.., last)] = &opens[..]
            && let Ok(end) = e2.cosign(&mut approval, &frame::write(false, &[moved(last, *p)]))
            && let end = moved(&frame::read(&end)[0], last.number as usize)
            && end.kind == Kind::Release
            && let Ok(Signed::Signature(sig)) = firsts[*p].party.signing(&frame::write(false, &[end]))
        {
            let others = others.iter().map(|(_, open)| opened(&open.message).0).collect();
            seen.read.push(Read { signed: opened(&last.message).0, c: challenge(SET, &sig), others });
        }
        e2.abandon();
    }
    seen
}

fn transformed(mut p: Poly) -> Poly {
    ntt(&mut p);
    p
}

/// Piece A from differences with their public challenges. The system is homogeneous, so its last unknown is set to 1.
fn piece(pairs: &[(&Vec<u32>, &Read)]) -> Option<Vec<u32>> {
    let roots = transformed(std::array::from_fn(|i| u32::from(i == 1)));
    let mirror = roots.map(|r| roots.iter().position(|&x| mul(x, r) == 1).unwrap());
    let half: Vec<usize> = (0..256).filter(|&i| i < mirror[i]).collect();
    let difference = |(other, of): &(&Vec<u32>, &Read)| transformed(poly(&minus(other, &of.signed), 0));
    let row = |pair: &(&Vec<u32>, &Read)| {
        let (d, c) = (difference(pair), transformed(pair.1.c));
        let values = (0..256).map(|i| mul(d[i], c[mirror[i]]));
        let mut row: Vec<u32> = values.chain(half.iter().map(|&i| mul(d[i], d[mirror[i]]))).collect();
        row[UNKNOWNS] = sub(0, row[UNKNOWNS]);
        row
    };
    let x = solve(pairs.iter().map(row).collect(), UNKNOWNS)?.remove(0);
    let factor = inverse_number(mul(x[half[127]], x[mirror[half[127]]]));
    pairs.iter().find_map(|pair| {
        let d = difference(pair);
        let mut gap = std::array::from_fn(|i| mul(d[i], mul(x[i], factor)));
        intt(&mut gap);
        quotient(pair.0, &pair.1.signed, 8, &poly(&plus(&gap, &pair.1.c), 0), &pair.1.c)
    })
}

/// The group starts once under each set of roles. Where this shows differences, it starts again until they suffice.
#[test]
fn processes_of_the_first_signer_open_one_nonce() {
    let shares = generated(SEEDS);
    let sets = [(0, 1), (0, 2), (1, 0)].map(|(e1, e2)| Roles::new(3 - e1 - e2, e1, e2).unwrap());
    let (mut seen, mut next, mut starts): ([Vec<Seen>; 3], _, _) = (Default::default(), vec![0, 1, 2], 0);
    while !next.is_empty() {
        let runs = each(next.len(), |i| play(&shares, sets[next[i]], 100 * (starts + i) as u64));
        starts += runs.len();
        runs.into_iter().zip(&next).for_each(|(run, &r)| seen[r].push(run));
        let more = |r: usize| {
            let held: usize = seen[r].iter().flat_map(|run| &run.read).map(|one| one.others.len()).sum();
            let wanted = (UNKNOWNS.saturating_sub(held) * seen[r].len()).div_ceil(held.max(1));
            vec![r; if held == 0 { 0 } else { wanted.min(8) }]
        };
        next = (0..3).flat_map(more).collect();
    }
    let (mut s1, mut counts) = (Some(vec![0; 1280]), Vec::new());
    for runs in &seen {
        let read = runs.iter().flat_map(|run| &run.read).enumerate();
        let all = read.flat_map(|(n, one)| one.others.iter().map(move |other| (n, other, one)));
        let used: Vec<_> = all.take(UNKNOWNS).collect();
        counts.push(format!("{} beside {}", used.len(), used.last().map_or(0, |last| last.0 + 1)));
        let found = piece(&used.iter().map(|&(_, other, one)| (other, one)).collect::<Vec<_>>());
        s1 = s1.zip(found).map(|(sum, piece)| plus(&sum, &piece));
    }
    let sum = |of: fn(&Seen) -> usize| seen.iter().flatten().map(of).sum::<usize>();
    let outcome = format!(
        "{}; differences beside signatures {}; most messages 3 on a nonce {}; a start refused as used on {} of {} nonces",
        judge::key(shares[0].pk(), s1.as_deref()),
        counts.join(", "),
        seen.iter().flatten().map(|run| run.most).max().unwrap(),
        sum(|run| run.refused),
        sum(|run| run.nonces),
    );
    let as_built = "no key; differences beside signatures 0 beside 0, 0 beside 0, 0 beside 0; most messages 3 on a nonce 1; a start refused as used on 63 of 65 nonces";
    report("16 processes of E1, nobody corrupt", &outcome, as_built);
}
