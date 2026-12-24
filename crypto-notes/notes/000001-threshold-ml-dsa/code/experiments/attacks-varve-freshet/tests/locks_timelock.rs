//! The own-key timelock under copies, restored disks and bad random sources. Boards and engine are those of
//! shared/locks.rs. The thief holds the keys and roots of the corrupt parties, reads the links and steers them. The
//! judge compares what opens with the sealed message, or reads the state of honest processes.
#[path = "shared/locks.rs"]
mod locks;

use Rule::{InView, Late};
use Vote::{Finalize, Notarize, Nullify};
use attacks_varve_freshet::outcome;
use harness::seed::fixed;
use locks::*;
use own_key_timelock::*;
use std::collections::BTreeSet;

/// The processes time out in each view from this one on, beside the corrupt parties. It gives the votes of each view,
/// and the fields that the thief holds for each planned view.
fn run_ahead(
    c: &Committee,
    board: &Board,
    side: &mut [Node],
    corrupt: &[Node],
    from: u64,
) -> (Vec<Vec<Ballot>>, [Fields; 3]) {
    let (chain, held) = (c.chain(Some(board)), c.held(corrupt.iter().map(|x| x.j)));
    let votes: Vec<_> = (from..=VIEWS[2] + 1).map(|view| skip(&chain, side, corrupt, view)).collect();
    let mut given = VIEWS.map(|u| released(board, c.votes.len(), u, &held));
    VIEWS.iter().zip(&mut given).for_each(|(&u, fields)| keep(board, u, fields, &votes.concat()));
    (votes, given)
}

fn count_open(board: &Board, given: &[Fields; 3]) -> usize {
    VIEWS.iter().zip(given).filter(|(u, fields)| opens(board, **u, fields)).count()
}

/// The first g parties are corrupt, and the thief runs copies of the next e on links of its own.
fn ahead(rule: Rule, n: usize, g: usize, e: usize) -> String {
    let c = Committee::new(n);
    let (board, mut nodes) = (c.board(rule, &upto(n)), c.nodes());
    let (corrupt, rest) = nodes.split_at_mut(g);
    let open = count_open(&board, &run_ahead(&c, &board, &mut rest[..e], corrupt, 1).1);
    format!(
        "{rule:?}, N = {n}, {g} corrupt, {e} copied, no vote of a live process: {open} of 3 planned views open"
    )
}

/// All time out in view 1. Its nullification reaches copies of e parties and some live processes, which run ahead
/// beside the f corrupt parties. Then it reaches the other live processes, and the corrupt leader of view 2 shows all
/// a block that names a byte of the message to view 9. At the end all live processes get all certificates, and the
/// leader of view 11 builds on the highest notarized block.
fn two_sides(rule: Rule, n: usize, e: usize, live: usize) -> String {
    let (c, f, message) = (Committee::new(n), faults(n), fixed::<32>("bid", 0));
    let (board, mut behind) = (c.board(rule, &upto(n)), c.nodes());
    let (chain, corrupt) = (c.chain(Some(&board)), behind.drain(n - 1 - f..n - 1).collect::<Vec<_>>());
    let first: Vec<_> = behind.iter_mut().filter_map(|x| x.timeout(&chain)).collect();
    let mut ahead = [behind.split_off(n - f - live), behind[..e].to_vec()].concat();
    ahead.iter_mut().for_each(|x| drop(x.take(&chain, &first)));
    let (skipped, given) = run_ahead(&c, &board, &mut ahead, &corrupt, 2);
    let read = match verdict(&board, 9, &given[2], &sealed(&board, 9, &message, &fixed("seal", 0))) {
        Verdict::Accept(m) => m[0],
        _ => 0,
    };
    let mut all = [behind, ahead].concat();
    all.iter_mut().for_each(|x| drop(x.take(&chain, &first)));
    let finals =
        propose(&chain, &mut all, &corrupt, &corrupt[f - 1].sign(&chain, (Notarize, 2, (read, 0))).unwrap());
    all.truncate(n - f);
    let after = all.iter().all(|x| x.last == Some((2, (message[0], 0))));
    let mut line = format!(
        "{rule:?}, N = {n}, {f} corrupt, {e} copied, {live} live processes with them: {} of 3 planned views open, a \
         block of view 2 that names the opened byte is final {after}",
        count_open(&board, &given)
    );
    if after {
        let both = finals.iter().filter(|v| skipped[0].iter().any(|w| w.j == v.j)).count();
        skipped.iter().for_each(|votes| all.iter_mut().for_each(|x| drop(x.take(&chain, votes))));
        let honest = all.iter_mut().find(|x| x.j == chain.leader(11)).and_then(|x| x.lead(&chain, 1));
        let cheat = || corrupt.iter().find(|x| x.j == chain.leader(11))?.sign(&chain, (Notarize, 11, (1, 2)));
        propose(&chain, &mut all, &[], &honest.or_else(cheat).unwrap());
        let goes_on = all.iter().all(|x| x.last == Some((11, (1, 2))));
        line += &format!(
            "; {both} places both nullify and finalize view 2; a block on it is final at all {goes_on}"
        );
    }
    line
}

/// In the epoch before, a corrupt leader shows block 0 to some processes and block 1 to the others. Block 0 stands for
/// all batches of keys, and block 1 for all but those of f honest parties. Party 0 runs on both sides if it is copied.
/// A sender on the second side seals by its final block, and a reader on each side gets all releases.
fn fork(rule: Rule, n: usize, copied: bool) -> String {
    let (c, f) = (Committee::new(n), faults(n));
    let (chain, mut nodes) = (c.chain(None), c.nodes());
    let (corrupt, second) = (nodes.split_off(n - f), nodes.split_off((n - f).div_ceil(2)));
    let mut sides = [nodes.clone(), second];
    sides[1].extend(copied.then(|| nodes[0].clone()));
    for (block, side) in sides.iter_mut().enumerate() {
        propose(
            &chain,
            side,
            &corrupt,
            &corrupt[f - 1].sign(&chain, (Notarize, 1, (block as u8, 0))).unwrap(),
        );
    }
    let last: BTreeSet<_> = sides.iter().flatten().filter_map(|x| x.last).collect();
    let mut line =
        format!("{rule:?}, N = {n}, {f} corrupt, {} copied: final blocks {}", copied as u8, last.len());
    let keyed =
        |block: u8| upto(n).into_iter().filter(|j| block == 0 || *j == 0 || *j > f).collect::<Vec<_>>();
    if let [Some(one), Some(two)] =
        sides.each_ref().map(|side| side[0].last.map(|b| c.board(rule, &keyed(b.1.0))))
    {
        let bytes = sealed(&two, 5, &M, &fixed("seal", 0));
        let read = [one, two].map(|b| verdict(&b, 5, &released(&b, n, 5, &c.held(0..n)), &bytes));
        line += &format!(
            ", one reader refuses and one accepts {}",
            read == [Verdict::Refuse, Verdict::Accept(M)]
        );
    }
    line
}

/// In view 6, whose votes carry a planned view under each rule, a process times out and its copy takes a proposal.
fn one_release(rule: Rule) -> String {
    let c = Committee { views: vec![5, 6], ..Committee::new(4) };
    let board = c.board(rule, &upto(4));
    let (chain, mut nodes) = (c.chain(Some(&board)), c.nodes());
    (1..6).for_each(|u| drop(skip(&chain, &mut nodes, &[], u)));
    let proposal = nodes[chain.leader(6)].lead(&chain, 1).unwrap();
    let other = nodes[0].clone().proposed(&chain, &proposal).unwrap().field;
    let same = nodes[0].timeout(&chain).unwrap().field == other && board.meets(0, Nullify, EPOCH, 6, &other);
    format!("{rule:?}: a process and its copy vote apart in one view, and show one release {same}")
}

#[test]
fn copies_run_ahead_and_one_copy_forks() {
    let mut got = Vec::new();
    for rule in [InView, Late] {
        for n in [4, 6, 7, 25] {
            let f = faults(n);
            let cases = [(f, n - 2 * f), (f, n - 2 * f - 1), (0, n), (0, n - f), (0, n - f - 1)];
            got.extend(cases.map(|(g, e)| ahead(rule, n, g, e)));
        }
        for n in [4, 5, 6, 7, 25] {
            let (f, e) = (faults(n), n - 3 * faults(n));
            got.extend([(e, f), (e - 1, f + 1), (e - 1, f)].map(|(e, live)| two_sides(rule, n, e, live)));
        }
        for n in [4, 7, 25] {
            got.extend([fork(rule, n, true), fork(rule, n, false), fork(rule, n + 1, true)]);
        }
        got.push(one_release(rule));
    }
    outcome("locks-timelock-copies", &got);
}

/// How a party or a sender gets its secret bytes.
#[derive(Clone, Copy, Debug)]
enum Source {
    Known,
    Secret,
    /// A known source, hashed with a lasting secret.
    Hedged,
    /// The same, and the lasting secret is stolen.
    Stolen,
}
use Source::*;

/// A call that hashes a lasting secret, a public name and drawn bytes.
type Mix<const N: usize> = fn(&[u8; 32], &[u8], &mut [u8; N], &mut [u8; N]) -> bool;

/// The bytes that are drawn under a public name.
fn drawn<const N: usize>(source: Source, mix: Mix<N>, name: &[u8]) -> [u8; N] {
    let mut out = fixed("source", matches!(source, Secret) as u64);
    if let Hedged | Stolen = source {
        assert!(mix(&fixed("lasting", 0), name, &mut { out }, &mut out));
    }
    out
}

/// The bytes that the thief expects.
fn expected<const N: usize>(source: Source, mix: Mix<N>, name: &[u8]) -> [u8; N] {
    drawn(if let Stolen = source { Stolen } else { Known }, mix, name)
}

/// One party draws its root from the source, and parties 1 to f are corrupt. The batches of keys of the honest parties
/// just below the last are held back. The play gives the honest releases that each planned view still needs.
fn known_root(rule: Rule, n: usize, held_back: usize, place: usize, source: Source) -> String {
    let (mut c, f) = (Committee::new(n), faults(n));
    let key = &c.keys()[place];
    c.roots[place] = drawn(source, hashed_root, key);
    let keyed: Vec<_> = (0..n - 1 - held_back).chain([n - 1]).collect();
    let board = c.board(rule, &keyed);
    let others: Vec<_> = keyed.into_iter().filter(|j| *j != place && !(1..=f).contains(j)).collect();
    let needs = VIEWS.map(|u| {
        let held = |more: usize| c.held((1..=f).chain(others[..more].iter().copied()));
        let with = |more| [held(more), vec![(place, expected(source, hashed_root, key))]].concat();
        (0..n).find(|&more| opens(&board, u, &released(&board, n, u, &with(more)))).unwrap()
    });
    format!(
        "{rule:?}, N = {n}, {held_back} batches held back, {f} corrupt with slots, the root of place {place} from a \
         source {source:?}: honest releases {needs:?}"
    )
}

/// The message is one of 256. The thief seals each, and compares the last 64 bytes, which hold the commitment.
fn known_sender(n: usize, source: Source) -> String {
    let board = Committee::new(n).board(Late, &upto(n));
    let mix: Mix<64> = |lasting, name, fresh, out| hedged(name, lasting, fresh, out);
    let guesses: Vec<[u8; 32]> = (0..256).map(|k| fixed("guess", k)).collect();
    let commitment = |m: &[u8; 32], fresh| sealed(&board, 9, m, &fresh).last_chunk::<64>().copied();
    let sent = commitment(&guesses[77], drawn(source, mix, b"sender"));
    let fits = |m: &&[u8; 32]| commitment(m, expected(source, mix, b"sender")) == sent;
    let found = guesses.iter().filter(fits).eq([&guesses[77]]);
    format!(
        "N = {n}, a sender's source {source:?}: its message is found among 256 guesses, with no release: {found}"
    )
}

/// A sender seals twice under one label.
fn repeated_sender(repeats: bool, second: [u8; 32]) -> String {
    let board = Committee::new(7).board(Late, &upto(7));
    let both = [(M, 0), (second, !repeats as u64)].map(|(m, k)| sealed(&board, 9, &m, &fixed("seal", k)));
    let equal = both[0].chunks(32).zip(both[1].chunks(32)).filter(|(a, b)| a == b).count();
    let masked = both.each_ref().map(|b| &b[b.len() - TAIL_BYTES..][..32]);
    let one_pad = (0..32).all(|k| masked[0][k] ^ masked[1][k] == M[k] ^ second[k]);
    let (same, parts) = (second == M, both[0].len() / 32);
    format!(
        "a sender's source repeats {repeats}, equal messages {same}: {equal} of {parts} parts of 32 bytes are equal, \
         one pad on both messages: {one_pad}"
    )
}

/// No vote reached the view, and all parties erased their roots. The thief kept those of f corrupt parties. A second
/// event follows, a read of as many other disks as the threshold still asks. A disk is here its root, or zeros.
fn restored(rule: Rule, n: usize, set_back: bool) -> String {
    let (c, f) = (Committee::new(n), faults(n));
    let board = c.board(rule, &upto(n));
    let reads = board.table(EPOCH, 9).unwrap().threshold() - f;
    let disk = |j: usize| (j, if j < f || set_back { c.roots[j] } else { [0; 32] });
    let given =
        (0..n).map(|j| board.field(j, &disk(j).1, Finalize, EPOCH, 9).filter(|_| j < f + reads)).collect();
    let (state, early) = (if set_back { "set back" } else { "as erased" }, opens(&board, 9, &given));
    format!(
        "{rule:?}, N = {n}, {f} corrupt, {reads} more disks read, {state}: a view with no vote opens: {early}"
    )
}

#[test]
fn known_and_repeated_sources_and_restored_disks() {
    let mut got = Vec::new();
    for n in [4, 7, 25] {
        let f = faults(n);
        for (rule, held_back) in [(Late, 0), (InView, 0), (InView, f)] {
            got.extend([Known, Secret, Hedged, Stolen].map(|s| known_root(rule, n, held_back, 0, s)));
        }
        got.extend([0, f].map(|held_back| known_root(Late, n, held_back, n - 1, Known)));
        got.extend([Known, Secret, Hedged, Stolen].map(|s| known_sender(n, s)));
        for rule in [Late, InView] {
            got.extend([restored(rule, n, true), restored(rule, n, false)]);
        }
    }
    for second in [M, [7; 32]] {
        got.extend([repeated_sender(true, second), repeated_sender(false, second)]);
    }
    outcome("locks-timelock-sources", &got);
}
