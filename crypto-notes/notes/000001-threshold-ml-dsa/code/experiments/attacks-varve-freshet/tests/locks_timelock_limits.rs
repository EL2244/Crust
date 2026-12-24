//! The own-key timelock: some of the limits and of the duties of callers that its specification names. Boards and
//! engine are those of shared/locks.rs. The thief holds the keys and roots of the corrupt parties, reads the links and
//! steers them. The judge compares what opens with the sealed message, or reads the state of honest processes. Two
//! inner files of the crate serve a thief that opens slots by keys, and bring their own tests.
#[allow(dead_code)]
#[path = "../../../own-key-timelock/src/field.rs"]
mod field;
#[allow(dead_code)]
#[path = "../../../own-key-timelock/src/hash.rs"]
mod hash;
#[path = "shared/locks.rs"]
mod locks;
mod table {
    pub use own_key_timelock::KEM_BYTES;
}

use Rule::{InView, Late};
use Vote::{Finalize, Notarize};
use attacks_varve_freshet::outcome;
use harness::seed::fixed;
use kem::Set::MlKem1024;
use locks::*;
use mldsa::{Set::MlDsa65, Xof};
use own_key_timelock::*;
use std::collections::{BTreeMap, BTreeSet};

const SIZES: [usize; 3] = [4, 7, 25];

fn each(play: impl Fn(Rule, usize) -> Vec<String>) -> Vec<String> {
    [InView, Late].into_iter().flat_map(|rule| SIZES.map(|n| play(rule, n)).concat()).collect()
}

fn said(verdict: Verdict) -> &'static str {
    match verdict {
        Verdict::Accept(M) => "accepts",
        Verdict::Accept(_) => "accepts another message",
        Verdict::Refuse => "refuses",
        Verdict::Wait => "waits",
    }
}

fn yes(value: bool) -> &'static str {
    if value { "yes" } else { "no" }
}

/// An outsider changes the tags of the last slots in a copy. The first f parties show no release.
fn spoiled(rule: Rule, n: usize, count: usize) -> String {
    let (c, f) = (Committee::new(n), faults(n));
    let board = c.board(rule, &upto(n));
    let (mut copy, slots) =
        (sealed(&board, 5, &M, &fixed("seal", 0)), board.table(EPOCH, 5).unwrap().slots());
    (0..count).for_each(|k| copy[(slots - k) * SLOT_BYTES - 1] ^= 1);
    let given = |from| released(&board, n, 5, &c.held(from..n));
    let read = |from, reading| said(board.open(EPOCH, 5, b"label", &given(from), &copy, reading).unwrap());
    let (plain, deciding, all) =
        (read(f, Reading::Plain), read(f, Reading::Deciding), read(0, Reading::Plain));
    format!(
        "{rule:?}, N = {n}, {count} slots of a copy spoiled, {f} silent: a plain reader {plain}, a deciding one \
         {deciding}; with all releases a plain reader {all}"
    )
}

/// All enter the view whose nullify votes carry view 5, and the timers of so many honest parties fire there. The first
/// f parties are corrupt, and cast no vote in this view.
fn for_the_corrupt_alone(rule: Rule, n: usize, voters: usize) -> String {
    let (c, f) = (Committee::new(n), faults(n));
    let board = c.board(rule, &upto(n));
    let (chain, mut corrupt) = (c.chain(Some(&board)), c.nodes());
    let mut nodes = corrupt.split_off(f);
    (1..5 + (rule == Late) as u64).for_each(|u| drop(skip(&chain, &mut nodes, &corrupt, u)));
    let votes: Vec<_> = nodes[..voters].iter_mut().filter_map(|x| x.timeout(&chain)).collect();
    let (mut honest, mut thief) = (vec![None; n], released(&board, n, 5, &c.held(0..f)));
    keep(&board, 5, &mut honest, &votes);
    keep(&board, 5, &mut thief, &votes);
    let (honest, thief) = (yes(opens(&board, 5, &honest)), yes(opens(&board, 5, &thief)));
    format!(
        "{rule:?}, N = {n}, {voters} honest releases so far: open to {f} corrupt {thief}, to others {honest}"
    )
}

/// A sender and a node miss the keys of the first parties. The last f parties are corrupt.
fn missed(rule: Rule, n: usize, missing: usize) -> String {
    let (c, f) = (Committee::new(n), faults(n));
    let (full, short) = (c.board(rule, &upto(n)), c.board(rule, &upto(n)[missing..]));
    let (bytes, shown) = (sealed(&short, 5, &M, &fixed("seal", 0)), released(&full, n, 5, &c.held(0..n)));
    let [none, all] = [&vec![None; n], &shown].map(|given| said(verdict(&full, 5, given, &bytes)));
    let votes = (0..n - f).filter(|&j| !short.check(j, Finalize, EPOCH, 5, &shown[j].unwrap())).count();
    let mut line = format!(
        "{rule:?}, N = {n}, {missing} batches missed: an honest reader {none} with no release and {all} with all; the \
         node refuses {votes} honest votes"
    );
    if rule == InView {
        let early = verdict(&short, 5, &released(&full, n, 5, &c.held(n - f - 1..n)), &bytes);
        line +=
            &format!("; open at one honest release beside {f} corrupt {}", yes(early == Verdict::Accept(M)));
    }
    line
}

/// The last party is a sender that gets no message. It seals to view 5, and an outsider tries the fields of the
/// certificates so far.
fn held_back(rule: Rule, n: usize, reached: u64) -> String {
    let c = Committee::new(n);
    let board = c.board(rule, &upto(n));
    let (chain, mut nodes, mut seen) = (c.chain(Some(&board)), c.nodes(), vec![None; n]);
    (1..reached).for_each(|u| keep(&board, 5, &mut seen, &skip(&chain, &mut nodes[..n - 1], &[], u)));
    let (there, here, open) = (nodes[0].view, nodes[n - 1].view, yes(opens(&board, 5, &seen)));
    format!("{rule:?}, N = {n}, the chain in view {there}, the sender in view {here}: open at once {open}")
}

/// All are in the planned view. Its leader and the other corrupt parties have slots. The leader shows party 0 a block,
/// and then a block of the next view on it.
fn early_vote(n: usize, early: bool) -> String {
    let (f, u) = (faults(n), (n - 2 * faults(n)) as u64);
    let c = Committee { views: vec![u], ..Committee::new(n) };
    let board = c.board(Late, &upto(n));
    let (chain, mut nodes) = (c.chain(Some(&board)), c.nodes());
    (1..u).for_each(|view| drop(skip(&chain, &mut nodes, &[], view)));
    let mut thief = released(&board, n, u, &c.held(f + 1..=2 * f));
    nodes[0].early = early;
    for on in [(Notarize, u, (1, 0)), (Notarize, u + 1, (1, u))] {
        let proposal = nodes[2 * f].sign(&chain, on).unwrap();
        keep(&board, u, &mut thief, nodes[0].proposed(&chain, &proposal).as_slice());
    }
    let (views, open) = (if early { "two views" } else { "one view" }, yes(opens(&board, u, &thief)));
    format!(
        "Late, N = {n}, {f} corrupt, a leader runs {views}: open after one honest vote on the view {open}"
    )
}

/// Who leads view 2.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Second {
    Corrupt,
    Honest,
    /// An honest party, whose proposal the network holds back.
    HeldBack,
}

/// The block of view 1 holds a message to view 2, and its notarization stays with the thief. Corrupt leaders propose
/// nothing more, and their views are skipped until the message opens. The thief then shows the notarization or not,
/// and the next leader, an honest one, builds on the highest notarized block. An honest leader between, on timely
/// links, is what a margin of views buys.
fn keep_or_drop(rule: Rule, n: usize, second: Second) -> String {
    let (c, f) = (Committee { views: vec![2], ..Committee::new(n) }, faults(n));
    let board = c.board(rule, &upto(n));
    let chain = c.chain(Some(&board));
    let cheats = |j: usize| if j == n - 2 { second == Second::Corrupt } else { j >= n - f };
    let (corrupt, mut nodes): (Vec<_>, Vec<_>) = c.nodes().into_iter().partition(|x| cheats(x.j));
    let mut hidden = signed_by(&corrupt, &chain, (Notarize, 1, (1, 0)));
    let (proposal, more) = (hidden.last().unwrap().clone(), n - f - hidden.len());
    hidden.extend(nodes[..more].iter_mut().filter_map(|x| x.proposed(&chain, &proposal)));
    assert!(chain.certified(&hidden).is_some());
    skip(&chain, &mut nodes, &corrupt, 1);
    let mut thief = released(&board, n, 2, &c.held(corrupt.iter().map(|x| x.j)));
    if second != Second::Corrupt {
        let proposal = nodes.last_mut().unwrap().lead(&chain, 2).unwrap();
        if second == Second::Honest {
            keep(&board, 2, &mut thief, &propose(&chain, &mut nodes, &[], &proposal));
        }
    }
    while !opens(&board, 2, &thief) || corrupt.iter().any(|x| x.j == chain.leader(nodes[0].view)) {
        let view = nodes[0].view;
        assert!(view <= f as u64);
        keep(&board, 2, &mut thief, &skip(&chain, &mut nodes, &corrupt, view));
    }
    let view = nodes[0].view;
    let parent = |shown: bool| {
        let mut nodes = nodes.clone();
        nodes.iter_mut().filter(|_| shown).for_each(|x| drop(x.take(&chain, &hidden)));
        let proposal = nodes.iter_mut().find(|x| x.j == chain.leader(view)).unwrap().lead(&chain, 3).unwrap();
        propose(&chain, &mut nodes, &[], &proposal);
        assert!(nodes.iter().all(|x| x.last == Some((view, proposal.on.2))));
        proposal.on.2.1
    };
    format!(
        "{rule:?}, N = {n}, the leader of view 2 {second:?}: after the opening, the final block of view {view} builds \
         on view {} if the notarization of view 1 is shown, and else on view {}",
        parent(true),
        parent(false)
    )
}

#[test]
fn messages_and_views() {
    let mut got = each(|rule, n| [0, 1, faults(n), faults(n) + 1].map(|k| spoiled(rule, n, k)).to_vec());
    got.dedup();
    got.extend(each(|rule, n| [7, 6, 5].map(|u| held_back(rule, n, u)).to_vec()));
    got.extend(each(|rule, n| [faults(n), 0].map(|k| missed(rule, n, k)).to_vec()));
    got.extend(each(|rule, n| {
        let (f, first) = (faults(n), if rule == Late { 1 } else { n - 2 * faults(n) });
        [first - 1, first, n - f].map(|k| for_the_corrupt_alone(rule, n, k)).to_vec()
    }));
    got.extend(SIZES.map(|n| [early_vote(n, true), early_vote(n, false)]).concat());
    for (rule, n) in [(InView, 7), (Late, 10)] {
        got.extend([Second::Corrupt, Second::Honest, Second::HeldBack].map(|s| keep_or_drop(rule, n, s)));
    }
    outcome("locks-timelock-views", &got);
}

/// Party 0 loses its root after it has signed its keys, or keeps it. The last parties are silent.
fn lost_after_keys(rule: Rule, n: usize, lost: bool, silent: usize) -> String {
    let c = Committee::new(n);
    let board = c.board(rule, &upto(n));
    let (chain, mut nodes) = (c.chain(Some(&board)), c.nodes());
    nodes[0].root = if lost { fixed("new root", 0) } else { c.roots[0] };
    let votes: Vec<_> = (1..=10).flat_map(|u| skip(&chain, &mut nodes[..n - silent], &[], u)).collect();
    let own: BTreeSet<_> = votes.iter().filter(|v| v.j == 0).map(|v| v.on.1).collect();
    let (root, view) = (if lost { "lost" } else { "kept" }, nodes[1].view);
    format!(
        "{rule:?}, N = {n}, {silent} silent, a root {root}: it votes in {own:?}, ten timeouts reach view {view}"
    )
}

/// Party 0 signed digests of a root that it then lost, and posts those of a new root. A peer kept the first batch.
fn placed_first(rule: Rule, n: usize, posted: bool) -> String {
    let c = Committee::new(n);
    let mut first = c.start(rule);
    let old = c.post(0, first.batch(0, &fixed("old root", 0)).unwrap());
    assert!(!posted || first.take(0, Place { height: 2, index: 0 }, &old.0, &old.1));
    let second = c.digests(first);
    let refusal = second.batch(0, &c.roots[0]).err();
    let board = c.close(second, &upto(n)[refusal.is_some() as usize..]);
    let slot = yes(board.field(0, &c.roots[0], Finalize, EPOCH, 5) != Some([0; 32]));
    let batch = if posted { "placed first" } else { "not posted" };
    format!(
        "{rule:?}, N = {n}, the batch of a lost root {batch}: refusal of its keys {refusal:?}, a slot {slot}"
    )
}

/// The epoch runs again with the same keys and roots. Party 0 gets the old certificates up to view 5 and times out.
fn run_twice(rule: Rule, n: usize, id: u8, domain: u8) -> String {
    let (c, f) = (Committee::new(n), faults(n));
    let (board, again) = (c.board(rule, &upto(n)), Committee { id, domain, ..c.clone() });
    let (chain, mut nodes, mut seen) = (c.chain(Some(&board)), c.nodes(), vec![None; n]);
    let old: Vec<_> = (1..7).map(|u| skip(&chain, &mut nodes, &[], u)).collect();
    keep(&board, 5, &mut seen, &old.concat());
    let board = again.board(rule, &upto(n));
    let (chain, mut node) = (again.chain(Some(&board)), again.nodes().remove(0));
    old[..5].iter().for_each(|votes| drop(node.take(&chain, votes)));
    let mut thief = released(&board, n, 5, &c.held(1..=f));
    keep(&board, 5, &mut thief, node.timeout(&chain).as_slice());
    let [id, domain] = [id, domain].map(|x| if x == 1 { "the old" } else { "a new" });
    format!(
        "{rule:?}, N = {n}, {id} identifier, {domain} domain: open to old releases {}; old certificates move a \
         process to view {}, and its vote opens view 5 beside {f} corrupt {}",
        yes(opens(&board, 5, &seen)),
        node.view,
        yes(opens(&board, 5, &thief))
    )
}

/// A root and its check value, under a key that may be empty.
fn stored(key: &[u8], root: &[u8; 32]) -> Vec<u8> {
    [&root[..], &Xof::labelled(b"check").with(root).with(key).digest32()].concat()
}

fn load(key: &[u8], store: &[u8]) -> Option<[u8; 32]> {
    let root = store[..32].try_into().unwrap();
    (stored(key, &root) == store).then_some(root)
}

/// A writer cannot read the store of party 0 and lacks the key of its tag. It sees whether a load passes. Parties 1 to
/// f are corrupt.
fn blind_writes(n: usize, stops: bool) -> String {
    let (c, f, key) = (Committee::new(n), faults(n), fixed::<32>("tag", 0));
    let (mut store, mut read, mut loads, mut stopped) = (stored(&key, &c.roots[0]), [0; 32], 0, false);
    for at in 0..32 {
        for guess in 0..=255 {
            store[at] = guess;
            loads += !stopped as usize;
            if !stopped && load(&key, &store).is_some() {
                read[at] = guess;
                break;
            }
            stopped = stops;
        }
    }
    let board = c.board(Late, &upto(n));
    let open = yes(opens(&board, 5, &released(&board, n, 5, &[c.held(1..=f), vec![(0, read)]].concat())));
    let host = if stops { "stops" } else { "loads again" };
    format!(
        "Late, N = {n}, {f} corrupt, a host that {host} after a refusal: {loads} loads, open with no vote {open}"
    )
}

/// The writer puts a whole store of its own in place, before the digests are signed or after the keys.
fn false_store(n: usize, tagged: bool, before: bool) -> String {
    let (mut c, f, own) = (Committee::new(n), faults(n), fixed("false root", 0));
    let (check, time) =
        (["no key", "a key"][tagged as usize], ["after the keys", "before the digests"][before as usize]);
    let line = format!("Late, N = {n}, {f} corrupt, a check with {check}, a false store {time}:");
    let Some(root) = load(&fixed::<32>("tag", 0)[..32 * tagged as usize], &stored(b"", &own)) else {
        return line + " the load is refused";
    };
    c.roots[0] = if before { root } else { c.roots[0] };
    let board = c.board(Late, &upto(n));
    let open = yes(opens(&board, 5, &released(&board, n, 5, &[c.held(1..=f), vec![(0, own)]].concat())));
    let votes = yes(board.field(0, &root, Finalize, EPOCH, 5).is_some());
    format!("{line} it loads, open with no vote {open}, a field for its vote {votes}")
}

#[test]
fn roots_and_stores() {
    let mut got = each(|rule, n| {
        let f = faults(n);
        [(true, f - 1), (true, f), (false, f)].map(|(lost, k)| lost_after_keys(rule, n, lost, k)).to_vec()
    });
    got.extend(each(|rule, n| {
        [(1, 1), (1, 2), (2, 1), (2, 2)].map(|(a, b)| run_twice(rule, n, a, b)).to_vec()
    }));
    got.extend(each(|rule, n| vec![placed_first(rule, n, true), placed_first(rule, n, false)]));
    for n in SIZES {
        got.extend([blind_writes(n, false), blind_writes(n, true)]);
        got.extend([false_store(n, false, true), false_store(n, false, false), false_store(n, true, true)]);
    }
    outcome("locks-timelock-roots", &got);
}

/// The name of the epoch, from the hash that has read all vote keys but the last.
fn epoch(c: &Committee, rule: Rule, last: &[u8], mut before: Xof) -> Epoch {
    before.absorb_string(last);
    Epoch { chain: [c.id; 32], number: EPOCH, committee: before.digest64(), n: c.votes.len(), rule }
}

fn before_last(c: &Committee) -> Xof {
    let mut x = Xof::labelled(b"own-key-timelock/committee");
    [1952, CUT.plan, CUT.digests, CUT.salt, CUT.keys].iter().for_each(|v| x.absorb_string(&v.to_le_bytes()));
    x.absorb_string(b"");
    c.keys().iter().rev().skip(1).rev().for_each(|k| x.absorb_string(k));
    x
}

/// The message from the slots of these parties, under the keys that their releases give in a context.
fn by_keys(table: &Table, bytes: &[u8], cx: &[u8; 64], held: &[(usize, [u8; 32])]) -> [u8; 32] {
    let (d, tail) = (table.digest(), &bytes[bytes.len() - TAIL_BYTES..]);
    let (masked, com) = (tail[..32].try_into().unwrap(), tail[32..].try_into().unwrap());
    let share = |&(j, release): &(usize, [u8; 32])| {
        let (ct, rest) = bytes[j * SLOT_BYTES..].split_at(KEM_BYTES);
        let key = kem::decapsulate(MlKem1024, &hash::seed(cx, &[0; 32], j as u64, &release), ct).unwrap();
        let pad = hash::wrap(&d, b"label", masked, com, j as u64, ct.try_into().unwrap(), &key).0;
        let padded = field::decode(rest[..32].try_into().unwrap()).unwrap();
        (j as u16 + 1, field::add_scaled(&padded, field::P as u16 - 1, &pad))
    };
    let (x, y): (Vec<_>, Vec<_>) = held.iter().map(share).unzip();
    let pad = hash::mask(&d, b"label", &field::at_zero(x.len(), &x, &y)).0;
    std::array::from_fn(|k| masked[k] ^ pad[k])
}

/// A sender forms the table of view 9 by the inner call, from the items of a view and the first parties of the list.
/// View 5 is open, and parties 0 and 1 of seven are corrupt. A board is offered the same items under the parties' true
/// signatures.
fn unchecked_items(from: u64, listed: usize) -> String {
    let c = Committee::new(7);
    let name = epoch(&c, Late, &c.keys()[6], before_last(&c));
    let cx = name.context(from);
    let releases: Vec<_> = (0..7).map(|j| (j, release(&c.roots[j], &cx, j))).collect();
    let entry = |(j, r): &(usize, _)| {
        Some(Entry { key: key_of(&cx, &[0; 32], *j, r), digest: digest_of(&cx, *j, r) })
    };
    let items: Vec<_> = releases[..listed].iter().map(entry).collect();
    let table = Table::for_rule(&Epoch { n: listed, ..name }, 9, &[0; 32], &items).unwrap();
    let (known, who) = if from == 5 { (table.threshold(), "anyone") } else { (2, "the corrupt parties") };
    let read = by_keys(&table, &seal(&table, b"label", &M, &fixed("seal", 0)), &cx, &releases[..known]) == M;
    let mut offered = Committee { votes: c.votes[..listed].to_vec(), ..c.clone() }.start(Late);
    let counts = |&j: &usize| {
        let (mut items, signature) = c.post(j, c.start(Late).batch(j, &c.roots[j]).unwrap());
        items[64..].copy_from_slice(&digest_of(&cx, j, &releases[j].1));
        offered.take(j, Place { height: 2, index: j as u64 }, &items, &signature)
    };
    let count = (0..listed).filter(counts).count();
    format!(
        "Late, N = 7, items of view {from}, {listed} parties: open to {who} {}; a board takes {count}",
        yes(read)
    )
}

#[test]
fn tables_from_unchecked_items() {
    outcome(
        "locks-timelock-items",
        &[(5, 7), (9, 4), (9, 7)].map(|(from, listed)| unchecked_items(from, listed)),
    );
}

/// The last party searches vote keys until two planned views share their context. For a context of b bits this takes
/// about 2^b keys over the number of pairs of views. The releases of the first view are then tried on the second.
fn two_views_one_context(views: u64, most: u64) -> String {
    let mut c = Committee { views: (2..views + 2).collect(), ..Committee::new(4) };
    let (before, mut key, mut secret) = (before_last(&c), vec![0; 1952], vec![0; MlDsa65.sk_len()]);
    let pair = |k: u64| {
        assert!(mldsa::keygen(MlDsa65, &fixed("try", k), &mut key, &mut secret));
        let (name, mut seen) = (epoch(&c, InView, &key, before.clone()), BTreeMap::new());
        c.views.iter().find_map(|&u| seen.insert(name.context(u), u).map(|first| (k, first, u)))
    };
    let Some((k, first, second)) = (0..most).find_map(pair) else {
        return format!("{views} planned views: no pair in {most} keys");
    };
    c.votes[3] = fixed("try", k);
    let board = c.board(InView, &upto(4));
    let third = *c.views.iter().find(|u| ![first, second].contains(u)).unwrap();
    let [second, third] =
        [second, third].map(|u| yes(opens(&board, u, &released(&board, 4, first, &c.held(0..3)))));
    format!(
        "{views} planned views: a pair after {} keys; the first opens the second {second}, a third {third}",
        k + 1
    )
}

#[test]
fn short_context() {
    outcome(
        "locks-timelock-context",
        &[two_views_one_context(64, 1 << 14), two_views_one_context(32, 1 << 16)],
    );
}
