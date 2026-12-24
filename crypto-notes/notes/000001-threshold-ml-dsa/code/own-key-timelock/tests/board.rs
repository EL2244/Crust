//! The board counts signed batches alone, and ties each table to its view and rule. As controls, the inner
//! calls are shown to take the items of an open view, a short list and any rule.
mod common;
use Rule::{InView, Late};
use Verdict::{Accept, Refuse, Wait};
use Vote::{Finalize, Notarize, Nullify};
use common::SALT;
use harness::seed::fixed;
use harness::stock::{self, Signer};
use mldsa::Set::{MlDsa65, MlDsa87};
use mldsa::Xof;
use own_key_timelock::*;

const M: [u8; 32] = *b"a message of exactly 32 bytes...";
const VIEWS: [u64; 2] = [5, 9];
const CUT: Cutoffs = Cutoffs { plan: 2, digests: 8, salt: 10, keys: 20 };
const SOURCE: &[u8] = b"the name of a source in 32 bytes, epoch, a view.";
const SEED: [u8; 24] = [7; 24];
const D: Place = Place { height: 8, index: 1 };
const K: Place = Place { height: 20, index: 1 };

fn root(j: usize) -> [u8; 32] {
    fixed("root", j as u64)
}

/// A committee, and the posts of all its parties.
struct World {
    signers: Vec<Signer>,
    keys: Vec<Vec<u8>>,
    rule: Rule,
    digests: Vec<(Vec<u8>, Vec<u8>)>,
    public: Vec<(Vec<u8>, Vec<u8>)>,
}

impl World {
    fn new(n: usize, rule: Rule) -> World {
        let signers: Vec<_> =
            (0..n).map(|j| Signer::from_seed(stock::Set::MlDsa65, &fixed("vote", j as u64))).collect();
        let keys = signers.iter().map(|s| s.public_key()).collect();
        let mut w = World { signers, keys, rule, digests: Vec::new(), public: Vec::new() };
        let mut first = w.start(&w.keys);
        w.digests = (0..n).map(|j| w.post(j, first.batch(j, &root(j)).unwrap())).collect();
        assert!((0..n).all(|j| first.take(j, D, &w.digests[j].0, &w.digests[j].1)));
        let second = first.close(&SEED);
        w.public = (0..n).map(|j| w.post(j, second.batch(j, &root(j)).unwrap())).collect();
        w
    }

    fn start(&self, keys: &[Vec<u8>]) -> Digests {
        Digests::new(&[1; 32], 2, self.rule, MlDsa65, keys, &VIEWS, CUT, SOURCE).unwrap()
    }

    fn post(&self, j: usize, batch: Batch) -> (Vec<u8>, Vec<u8>) {
        let sig = self.signers[j].sign(BATCH_CONTEXT, &batch.message);
        (batch.items, sig)
    }

    /// The board after all posts, and the number of batches that counted.
    fn fill(&self, mut first: Digests, salt: &[u8]) -> (Board, usize) {
        let mut counted =
            self.digests.iter().enumerate().filter(|(j, p)| first.take(*j, D, &p.0, &p.1)).count();
        let mut second = first.close(salt);
        counted += self.public.iter().enumerate().filter(|(j, p)| second.take(*j, K, &p.0, &p.1)).count();
        (second.close(), counted)
    }

    /// The epoch, formed from the specification.
    fn epoch(&self) -> Epoch {
        self.epoch_on(SOURCE)
    }

    fn epoch_on(&self, source: &[u8]) -> Epoch {
        let mut x = Xof::labelled(b"own-key-timelock/committee");
        [1952u64, 2, 8, 10, 20].iter().for_each(|n| x.absorb_string(&n.to_le_bytes()));
        x.absorb_string(source);
        self.keys.iter().for_each(|k| x.absorb_string(k));
        Epoch { chain: [1; 32], number: 2, committee: x.digest64(), n: self.keys.len(), rule: self.rule }
    }

    fn board(&self) -> Board {
        self.fill(self.start(&self.keys), &SEED).0
    }
}

fn salt(e: &Epoch) -> [u8; 32] {
    let (number, n, rule) = (e.number.to_le_bytes(), (e.n as u64).to_le_bytes(), [(e.rule == Late) as u8]);
    let mut x = Xof::labelled(b"own-key-timelock/salt");
    x.absorb_string(&[&e.chain[..], &number, &e.committee, &n, &rule].concat());
    x.absorb_string(&SEED);
    x.digest32()
}

fn finals(b: &Board, view: u64, parties: std::ops::Range<usize>, n: usize) -> Vec<Option<[u8; 32]>> {
    (0..n)
        .map(|j| if parties.contains(&j) { b.field(j, &root(j), Finalize, 2, view) } else { None })
        .collect()
}

#[test]
fn a_certificate_opens_its_own_view_and_no_other() {
    for rule in [InView, Late] {
        let w = World::new(7, rule);
        let board = w.board();
        let (open_view, later) = (board.table(2, 5).unwrap(), board.table(2, 9).unwrap());
        assert!(
            board.table(2, 6).is_none() && board.table(2, 10).is_none(),
            "a view outside the plan has no table"
        );
        let shown = finals(&board, 5, 0..7, 7);
        let bytes = later.seal(b"l", &M, &fixed("seal", 0), 0).unwrap();
        assert_eq!(later.open(b"l", &shown, &bytes, Reading::Plain), Wait);
        assert_eq!(later.open(b"l", &finals(&board, 9, 2..7, 7), &bytes, Reading::Deciding), Accept(M));
        let early = open_view.seal(b"l", &M, &fixed("seal", 0), 0).unwrap();
        assert_eq!(open_view.open(b"l", &shown, &early, Reading::Plain), Accept(M));
        assert_ne!(open_view.digest(), later.digest());
        assert_eq!(open_view.open(b"lm", &shown, &early, Reading::Plain), Refuse);
        let long = open_view.seal(b"lm", &M, &fixed("seal", 0), 0).unwrap();
        assert_eq!(open_view.open(b"lm", &shown, &long, Reading::Plain), Accept(M));
        let mut spoiled = early.clone();
        spoiled[SLOT_BYTES - 1] ^= 1;
        let read = |reading| open_view.open(b"l", &shown[..1], &spoiled, reading);
        assert_eq!([read(Reading::Plain), read(Reading::Deciding)], [Wait, Refuse]);
    }
}

#[test]
fn a_board_refuses_bytes_to_a_view_with_no_table() {
    let w = World::new(7, Late);
    let board = w.board();
    let bytes = board.table(2, 5).unwrap().seal(b"l", &M, &fixed("seal", 0), 0).unwrap();
    let shown = finals(&board, 5, 0..7, 7);
    let mut spoiled = bytes.clone();
    spoiled[SLOT_BYTES - 1] ^= 1;
    for reading in [Reading::Plain, Reading::Deciding] {
        let read =
            |epoch, view, given: &[Option<[u8; 32]>]| board.open(epoch, view, b"l", given, &bytes, reading);
        assert_eq!([read(2, 5, &shown), read(2, 5, &[])], [Some(Accept(M)), Some(Wait)], "the twins");
        assert_eq!([read(2, 6, &shown), read(2, 6, &[])], [Some(Refuse); 2], "a view outside the plan");
        assert_eq!([read(1, 5, &shown), read(3, 5, &shown), read(1, 6, &[]), read(3, 6, &[])], [None; 4]);
        let due = if reading == Reading::Plain { Wait } else { Refuse };
        assert_eq!(board.open(2, 5, b"l", &shown[..1], &spoiled, reading), Some(due));
    }
    let few = w.start(&w.keys).close(&SEED).close();
    assert_eq!(few.open(2, 5, b"l", &[], &bytes, Reading::Plain), Some(Refuse), "a view with too few keys");
}

#[test]
fn the_inner_call_takes_items_of_an_open_view_and_a_short_list() {
    let v = common::View::new(harness::seed::Seeds::Fixed("slip"), Late, 7, 5, &[]);
    let stale = Table::for_rule(&v.epoch, 9, &SALT, &v.announced).unwrap();
    assert_eq!(stale.slots(), 5, "the keys of view 5 stand in a table of view 9");
    let short = Table::for_rule(&Epoch { n: 4, ..v.epoch }, 5, &SALT, &v.announced[..4]).unwrap();
    assert_eq!(short.threshold(), 2, "two corrupt roots of seven would open");
}

#[test]
fn batches_count_only_under_their_own_epoch_plan_place_and_salt() {
    let w = World::new(7, Late);
    assert_eq!(w.fill(w.start(&w.keys), &SEED).1, 14, "the twin");
    let mut swapped = w.keys.clone();
    swapped.swap(5, 6);
    let mut moved = w.keys.clone();
    let byte = moved[5].pop().unwrap();
    moved[6].insert(0, byte);
    for keys in [&w.keys[..4], &w.keys[..6], &swapped, &moved] {
        let (board, counted) = w.fill(w.start(keys), &SEED);
        assert!(counted == 0 && board.table(2, 5).is_none());
    }
    let other = |chain, number, rule, set, views: &[u64]| {
        w.fill(Digests::new(&[chain; 32], number, rule, set, &w.keys, views, CUT, SOURCE).unwrap(), &SEED).1
    };
    assert_eq!(other(1, 2, Late, MlDsa65, &VIEWS), 14);
    assert_eq!(other(0, 2, Late, MlDsa65, &VIEWS), 0);
    assert_eq!(other(1, 3, Late, MlDsa65, &VIEWS), 0);
    assert_eq!(other(1, 2, InView, MlDsa65, &VIEWS), 0);
    assert_eq!(other(1, 2, Late, MlDsa87, &VIEWS), 0);
    assert_eq!(other(1, 2, Late, MlDsa65, &[5, 10]), 0);
    let (board, counted) = w.fill(w.start(&w.keys), &[8; 24]);
    assert!(counted == 7 && board.table(2, 5).is_none(), "keys under another salt");
    let mut first = w.start(&w.keys);
    let (items, sig) = &w.digests[1];
    assert!(
        !first.take(0, D, items, sig)
            && !first.take(7, D, items, sig)
            && !first.take(1, D, &items[32..], sig)
    );
    assert!(!first.take(1, Place { height: 3, index: 0 }, items, &[]));
    assert!(!first.take(1, D, items, &w.digests[0].1) && first.take(1, D, items, sig));
    let mut second = first.close(&SEED);
    let (items, sig) = &w.public[1];
    let early = Place { height: 11, index: 0 };
    assert!(!second.take(1, early, items, &[]) && !second.take(1, early, items, &w.public[0].1));
    assert!(
        !second.take(0, K, items, sig) && !second.take(7, K, items, sig) && second.take(1, K, items, sig)
    );
}

#[test]
fn the_name_of_the_committee_reads_set_order_and_bounds() {
    let w = World::new(4, Late);
    let name = |set, keys: &[Vec<u8>]| {
        Digests::new(&[1; 32], 2, Late, set, keys, &VIEWS, CUT, SOURCE)
            .unwrap()
            .batch(0, &root(0))
            .unwrap()
            .message
    };
    let mut moved = w.keys.clone();
    let byte = moved[2].pop().unwrap();
    moved[3].insert(0, byte);
    let mut last = w.keys.clone();
    last[3][0] ^= 1;
    let mut swapped = w.keys.clone();
    swapped.swap(2, 3);
    let base = name(MlDsa65, &w.keys);
    assert!(base != name(MlDsa87, &w.keys) && base != name(MlDsa65, &moved) && base != name(MlDsa65, &last));
    assert_ne!(base, name(MlDsa65, &swapped));
}

#[test]
fn the_first_valid_batch_counts_and_both_kinds_are_needed() {
    let w = World::new(4, InView);
    let mut first = w.start(&w.keys);
    let again = w.post(0, first.batch(0, &fixed("other root", 0)).unwrap());
    assert!(first.take(0, D, &w.digests[0].0, &w.digests[0].1) && !first.take(0, D, &again.0, &again.1));
    assert!((1..3).all(|j| first.take(j, D, &w.digests[j].0, &w.digests[j].1)));
    let mut second = first.close(&SEED);
    assert!(second.batch(0, &root(0)).is_ok(), "the twin");
    let lost = second.batch(0, &fixed("other root", 0)).err();
    assert_eq!(lost, Some(NoKeys::Root), "a root that was lost between the batches");
    for (j, root) in [(3, root(3)), (3, root(0)), (4, root(0))] {
        assert_eq!(
            second.batch(j, &root).err(),
            Some(NoKeys::NotDue),
            "no digests count, so no root is tested"
        );
    }
    let epoch_keys = second.batch(1, &root(1)).unwrap();
    let mut flipped = Batch { items: epoch_keys.items.clone(), message: epoch_keys.message };
    flipped.items.swap(0, 2);
    assert!(flipped.items != w.public[1].0 && !second.take(1, K, &flipped.items, &w.public[1].1));
    assert!((0..4).all(|j| second.take(j, K, &w.public[j].0, &w.public[j].1)));
    assert!(!second.take(1, K, &w.public[1].0, &w.public[1].1));
    let board = second.close();
    let t = board.table(2, 5).unwrap();
    assert_eq!((t.slots(), t.threshold()), (3, 2), "party 3 has keys and no digests");
    assert_eq!(board.field(3, &root(3), Notarize, 2, 5), Some([0; 32]));
    assert_eq!(
        [5, 6].map(|u| board.field(3, &[0; 32], Notarize, 2, u)),
        [Some([0; 32]); 2],
        "no root is needed"
    );
    assert!(board.check(3, Notarize, 2, 5, &[0; 32]) && !board.check(3, Notarize, 2, 5, &[1; 32]));
    assert!(!board.meets(3, Notarize, 2, 5, &[0; 32]));
    let mut first = w.start(&w.keys);
    assert!((0..4).all(|j| first.take(j, D, &w.digests[j].0, &w.digests[j].1)));
    let mut second = first.close(&SEED);
    assert!((0..3).all(|j| second.take(j, K, &w.public[j].0, &w.public[j].1)));
    assert_eq!(second.close().table(2, 9).unwrap().slots(), 3, "party 3 has digests and no keys");
}

#[test]
fn a_copied_or_unfit_vote_key_costs_its_own_place_alone() {
    let mut w = World::new(4, Late);
    for key in [w.keys[2].clone(), Vec::new(), vec![0; 2 * 1952]] {
        w.keys[0] = key;
        let mut first = w.start(&w.keys);
        let posts: Vec<_> = (0..4).map(|j| w.post(j, first.batch(j, &root(j)).unwrap())).collect();
        assert!(!first.take(0, D, &posts[0].0, &posts[0].1) && !first.take(0, D, &posts[2].0, &posts[2].1));
        assert!((1..4).all(|j| first.take(j, D, &posts[j].0, &posts[j].1)));
        let mut second = first.close(&SEED);
        for j in 1..4 {
            let post = w.post(j, second.batch(j, &root(j)).unwrap());
            assert!(second.take(j, K, &post.0, &post.1));
        }
        assert_eq!(second.close().table(2, 5).unwrap().slots(), 3);
    }
}

#[test]
fn a_release_leaves_only_on_a_vote_that_carries_it() {
    assert_eq!(carried(InView, Notarize, 5), Some(5), "the inner call takes any rule");
    let cases = [
        (Late, [(Finalize, 5), (Notarize, 6), (Nullify, 6)], [(Notarize, 5), (Nullify, 1), (Finalize, 6)]),
        (InView, [(Finalize, 5), (Notarize, 5), (Nullify, 5)], [(Notarize, 6), (Finalize, 4), (Notarize, 1)]),
    ];
    for (rule, rides, others) in cases {
        let board = World::new(4, rule).board();
        let r = board.field(0, &root(0), Finalize, 2, 5).unwrap();
        for (vote, view) in rides {
            assert_eq!(
                (board.carried(vote, view), board.field(0, &root(0), vote, 2, view)),
                (Some(5), Some(r))
            );
            assert!(board.check(0, vote, 2, view, &r) && !board.check(1, vote, 2, view, &r));
            assert!(!board.check(0, vote, 2, view, &[0; 32]) && !board.check(4, vote, 2, view, &[0; 32]));
            assert!(board.meets(0, vote, 2, view, &r) && !board.meets(1, vote, 2, view, &r));
            assert!(!board.meets(0, vote, 2, view, &[0; 32]) && !board.meets(4, vote, 2, view, &r));
        }
        for (vote, view) in others {
            assert!(board.carried(vote, view) != Some(5));
            assert_eq!(board.field(0, &root(0), vote, 2, view), Some([0; 32]));
            assert!(!board.check(0, vote, 2, view, &r) && board.check(0, vote, 2, view, &[0; 32]));
            assert!(
                !board.check(4, vote, 2, view, &[0; 32]) && board.field(4, &root(0), vote, 2, view).is_none()
            );
            assert!(!board.meets(0, vote, 2, view, &r));
        }
        assert!(board.field(0, &root(1), Finalize, 2, 5).is_none());
        assert!(board.field(4, &root(0), Finalize, 2, 5).is_none());
        assert_ne!(board.field(0, &root(0), Finalize, 2, 9), Some(r));
    }
}

#[test]
fn under_the_late_rule_only_finalize_carries_the_first_view_in_that_view() {
    let w = World::new(4, Late);
    let mut first = Digests::new(&[1; 32], 2, Late, MlDsa65, &w.keys, &[1, 5], CUT, SOURCE).unwrap();
    for j in 0..4 {
        let post = w.post(j, first.batch(j, &root(j)).unwrap());
        assert!(first.take(j, D, &post.0, &post.1));
    }
    let mut second = first.close(&SEED);
    for j in 0..4 {
        let post = w.post(j, second.batch(j, &root(j)).unwrap());
        assert!(second.take(j, K, &post.0, &post.1));
    }
    let board = second.close();
    let r = board.field(0, &root(0), Finalize, 2, 1).unwrap();
    assert_ne!(r, [0; 32]);
    for vote in [Notarize, Nullify] {
        assert_eq!(board.field(0, &root(0), vote, 2, 2), Some(r), "the twin: the next view carries it");
        assert_eq!(board.field(0, &root(0), vote, 2, 1), Some([0; 32]));
        assert!(board.check(0, vote, 2, 1, &[0; 32]) && !board.check(0, vote, 2, 1, &r));
        assert!(!board.meets(0, vote, 2, 1, &r));
    }
}

#[test]
fn a_field_can_meet_its_digest_and_fail_on_the_key() {
    let w = World::new(4, InView);
    let epoch = w.epoch();
    let mut first = w.start(&w.keys);
    assert!((0..4).all(|j| first.take(j, D, &w.digests[j].0, &w.digests[j].1)));
    let mut second = first.close(&SEED);
    let (items, salt) = (w.public[1].0.clone(), salt(&epoch));
    let unfit = w.post(0, Batch { message: epoch.batch(0, &VIEWS, Some(salt), &items).unwrap(), items });
    assert!(second.take(0, K, &unfit.0, &unfit.1));
    assert!((1..4).all(|j| second.take(j, K, &w.public[j].0, &w.public[j].1)));
    let (board, r) = (second.close(), release(&root(0), &epoch.context(5), 0));
    assert!(board.meets(0, Finalize, 2, 5, &r) && !board.check(0, Finalize, 2, 5, &r));
    assert!(board.field(0, &root(0), Finalize, 2, 5).is_none());
}

#[test]
fn a_missing_seed_gives_no_table_and_no_seed_gives_zeros() {
    let w = World::new(4, Late);
    let mut last = [0; 24];
    last[23] = 1;
    for seed in [&[][..], &[7; 23], &[0; 32]] {
        let mut first = w.start(&w.keys);
        assert!((0..4).all(|j| first.take(j, D, &w.digests[j].0, &w.digests[j].1)));
        let mut second = first.close(seed);
        for root in [root(0), root(1)] {
            assert_eq!(second.batch(0, &root).err(), Some(NoKeys::NotDue), "no salt, so no root is tested");
        }
        assert!(!second.take(0, K, &w.digests[0].0, &w.digests[0].1));
        let board = second.close();
        assert!(board.table(2, 5).is_none() && board.field(0, &root(0), Finalize, 2, 5) == Some([0; 32]));
        assert_eq!(board.open(2, 5, b"l", &[], &[], Reading::Plain), Some(Refuse));
    }
    let plain = |source: &[u8], seed: &[u8]| {
        let mut first = Digests::new(&[1; 32], 2, Late, MlDsa65, &w.keys, &VIEWS, CUT, source).unwrap();
        let post = w.post(0, first.batch(0, &root(0)).unwrap());
        assert!(first.take(0, D, &post.0, &post.1));
        first.close(seed).batch(0, &root(0)).ok().map(|b| b.message)
    };
    assert!(plain(b"", &[]).is_some() && plain(b"", &[]) == plain(b"", &SEED));
    // With no seed named, the salt is 32 zero bytes.
    let epoch = w.epoch_on(b"");
    let key = |&view: &u64| {
        let cx = epoch.context(view);
        key_of(&cx, &[0; 32], 0, &release(&root(0), &cx, 0)).to_vec()
    };
    let items = VIEWS.iter().flat_map(key).collect::<Vec<u8>>();
    assert_eq!(plain(b"", &[]), epoch.batch(0, &VIEWS, Some([0; 32]), &items));
    assert!(plain(SOURCE, &last).is_some() && plain(SOURCE, &last) != plain(SOURCE, &SEED));
    let renamed =
        Digests::new(&[1; 32], 2, Late, MlDsa65, &w.keys, &VIEWS, CUT, &[&SOURCE[..47], b"!"].concat())
            .unwrap();
    assert_eq!(w.fill(renamed, &SEED).1, 0);
}

#[test]
fn keys_need_all_digests_and_the_set_of_the_plan() {
    let mut w = World::new(4, Late);
    let (epoch, mut items) = (w.epoch(), w.digests[0].0.clone());
    items[63] ^= 1;
    let changed = w.post(0, Batch { message: epoch.batch(0, &VIEWS, None, &items).unwrap(), items });
    let mut first = w.start(&w.keys);
    assert!(first.take(0, D, &changed.0, &changed.1));
    assert_eq!(first.close(&SEED).batch(0, &root(0)).err(), Some(NoKeys::Root));
    w.signers[0] = Signer::from_seed(stock::Set::MlDsa87, &fixed("vote", 0));
    w.keys[0] = w.signers[0].public_key();
    for (set, counts) in [(MlDsa87, true), (MlDsa65, false)] {
        let mut first = Digests::new(&[1; 32], 2, Late, set, &w.keys, &VIEWS, CUT, SOURCE).unwrap();
        let post = w.post(0, first.batch(0, &root(0)).unwrap());
        assert_eq!(first.take(0, D, &post.0, &post.1), counts);
    }
}

#[test]
fn erased_secrets_and_unfit_plans_are_refused() {
    let w = World::new(4, Late);
    let first = w.start(&w.keys);
    let mut one = [0; 32];
    one[31] = 1;
    assert!(first.batch(0, &[0; 32]).is_none() && first.batch(0, &one).is_some());
    assert!(first.batch(4, &one).is_none());
    one.reverse();
    assert!(first.batch(0, &one).is_some());
    let board = w.board();
    let t = board.table(2, 5).unwrap();
    let mut fresh = [0; 64];
    assert!(t.seal(b"l", &M, &fresh, 0).is_none());
    fresh[63] = 1;
    assert!(t.seal(b"l", &M, &fresh, 0).is_some());
    let new = |n: usize, views: &[u64]| {
        Digests::new(&[1; 32], 2, Late, MlDsa65, &vec![vec![1]; n], views, CUT, SOURCE).is_some()
    };
    assert!(new(4, &[1]) && new(128, &[1]) && !new(3, &[1]) && !new(129, &[1]));
    assert!(!new(4, &[]) && !new(4, &[2, 2]) && !new(4, &[2, 1]) && !new(4, &[0, 1]));
    assert!(new(4, &[1, 2, 3]) && !new(4, &[2, 1, 3]) && !new(4, &[1, 1, 3]) && !new(4, &[1, 3, 2]));
    let long: Vec<u64> = (1..=1 << 16).collect();
    assert!(new(4, &long) && !new(4, &[&long[..], &[1 << 17]].concat()));
}

#[test]
fn a_seed_is_named_in_48_bytes() {
    let w = World::new(4, Late);
    let named = |len| Digests::new(&[1; 32], 2, Late, MlDsa65, &w.keys, &VIEWS, CUT, &vec![1; len]).is_some();
    assert_eq!([0, 1, 32, 47, 48, 49, 96].map(named), [true, false, false, false, true, false, false]);
}

#[test]
fn a_sender_refuses_a_threshold_below_its_least() {
    let w = World::new(7, InView);
    let mut first = w.start(&w.keys);
    assert!((0..7).all(|j| first.take(j, D, &w.digests[j].0, &w.digests[j].1)));
    let mut second = first.close(&SEED);
    assert!((0..5).all(|j| second.take(j, K, &w.public[j].0, &w.public[j].1)), "two batches are held back");
    let (thin, whole, late) = (second.close(), w.board(), World::new(7, Late).board());
    let sealed = |least| late.table(2, 5).unwrap().seal(b"l", &M, &fixed("seal", 0), least);
    assert!(sealed(0).is_some() && sealed(0) == sealed(usize::MAX), "the late rule has one threshold");
    for (board, t) in [(&thin, 3), (&whole, 5)] {
        let table = board.table(2, 5).unwrap();
        let sealed = |least| table.seal(b"l", &M, &fixed("seal", 0), least);
        assert!(table.threshold() == t && sealed(t).is_some() && sealed(0) == sealed(t));
        assert!(sealed(t + 1).is_none() && sealed(usize::MAX).is_none());
        assert!(table.seal(b"l", &M, &[0; 64], 0).is_none());
    }
    // The control: at the low threshold one honest vote opens the message beside two corrupt parties.
    let bytes = thin.table(2, 5).unwrap().seal(b"l", &M, &fixed("seal", 0), 3).unwrap();
    assert_eq!(thin.open(2, 5, b"l", &finals(&thin, 5, 0..3, 7), &bytes, Reading::Plain), Some(Accept(M)));
}

#[test]
fn the_hashes_on_a_lasting_secret_refuse_zeros_and_read_each_input() {
    let root = |lasting: &[u8; 32], key: &[u8], fresh: &[u8; 32]| {
        let (mut fresh, mut out) = (*fresh, [9; 32]);
        let sound = hashed_root(lasting, key, &mut fresh, &mut out);
        assert_eq!(fresh, [0; 32]);
        (sound, out)
    };
    let hedge = |name: &[u8], lasting: &[u8; 32], fresh: &[u8; 64]| {
        let (mut fresh, mut out) = (*fresh, [9; 64]);
        let sound = hedged(name, lasting, &mut fresh, &mut out);
        assert_eq!(fresh, [0; 64]);
        (sound, out)
    };
    let (mut one, mut wide) = ([0; 32], [0; 64]);
    (one[31], wide[63]) = (1, 1);
    assert_eq!([root(&[0; 32], b"k", &one), root(&one, b"k", &[0; 32])], [(false, [0; 32]); 2]);
    assert_eq!([hedge(b"n", &[0; 32], &wide), hedge(b"n", &one, &[0; 64])], [(false, [0; 64]); 2]);
    let hashed = |label: &[u8], fields: [&[u8]; 3]| {
        let mut x = Xof::labelled(label);
        fields.iter().for_each(|f| x.absorb_string(f));
        x.digest64()
    };
    for (a, b, text) in [(one, one, &b"a"[..]), ([1; 32], [2; 32], b"text")] {
        let due = hashed(b"own-key-timelock/root", [&a, text, &b]);
        assert_eq!(root(&a, text, &b), (true, due[..32].try_into().unwrap()));
    }
    for (a, b, text) in [(one, wide, &b""[..]), ([1; 32], [2; 64], b"text")] {
        assert_eq!(hedge(text, &a, &b), (true, hashed(b"own-key-timelock/hedge", [text, &a, &b])));
    }
}

#[test]
fn the_board_gives_the_bytes_of_the_inner_calls() {
    let w = World::new(4, Late);
    let epoch = w.epoch();
    let salt = salt(&epoch);
    let cx = epoch.context(9);
    let entry = |j: usize| {
        let r = release(&root(j), &cx, j);
        Some(Entry { key: key_of(&cx, &salt, j, &r), digest: digest_of(&cx, j, &r) })
    };
    let inner = Table::for_rule(&epoch, 9, &salt, &(0..4).map(entry).collect::<Vec<_>>()).unwrap();
    let board = w.board();
    let t = board.table(2, 9).unwrap();
    assert_eq!(t.digest(), inner.digest());
    assert_eq!(t.seal(b"l", &M, &[3; 64], 2).unwrap(), seal(&inner, b"l", &M, &[3; 64]));
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/board.txt");
    let head = "Four parties under late release, views 5 and 9, heights 2, 8, 10 and 20 (tests/board.rs names the inputs).";
    let mut file = harness::Vectors::open(path, head);
    w.keys.iter().enumerate().for_each(|(j, k)| file.digest(&format!("vote key {j}"), k));
    file.bytes("committee", &epoch.committee);
    file.bytes("salt", &salt);
    file.bytes("D of view 9", &t.digest());
    let (mut root, mut fresh) = ([0; 32], [0; 64]);
    assert!(
        hashed_root(&[1; 32], &w.keys[0], &mut [2; 32], &mut root)
            && hedged(b"n", &[1; 32], &mut [3; 64], &mut fresh)
    );
    file.bytes("root from 01..01, vote key 0 and 02..02", &root);
    file.bytes("hedge from the name n, 01..01 and 03..03", &fresh);
    file.finish();
}

#[test]
fn places_on_the_chain_decide_in_any_order_of_reading() {
    let w = World::new(4, Late);
    let at = |height, index| Place { height, index };
    let other: [u8; 32] = fixed("other root", 0);
    let late = w.post(0, w.start(&w.keys).batch(0, &other).unwrap());
    let (items, sig) = &w.digests[0];
    for (early, later) in [(at(3, 7), at(4, 0)), (at(4, 0), at(4, 1)), (at(3, 0), at(8, 0))] {
        let (mut a, mut b) = (w.start(&w.keys), w.start(&w.keys));
        assert!(a.take(0, early, items, sig) && !a.take(0, later, &late.0, &late.1));
        assert!(b.take(0, later, &late.0, &late.1) && b.take(0, early, items, sig));
        for x in [a.close(&SEED), b.close(&SEED)] {
            assert!(x.batch(0, &root(0)).is_ok() && x.batch(0, &other).is_err());
        }
    }
    let mut first = w.start(&w.keys);
    assert!(!first.take(0, at(9, 0), items, sig), "digests after their cutoff");
    assert!(!first.take(0, at(2, 9), items, sig), "digests ahead of the plan");
    assert!((0..4).all(|j| first.take(j, D, &w.digests[j].0, &w.digests[j].1)));
    let mut second = first.close(&SEED);
    let (items, sig) = &w.public[0];
    assert!(!second.take(0, at(10, 9), items, sig) && !second.take(0, at(21, 0), items, sig));
    assert!(second.take(0, at(12, 0), items, sig) && !second.take(0, at(12, 0), items, sig));
    assert!(second.take(0, at(11, 5), items, sig) && !second.take(0, at(11, 6), items, sig));
    let under = |plan, digests, salt, keys, source: &[u8]| {
        let cutoffs = Cutoffs { plan, digests, salt, keys };
        Digests::new(&[1; 32], 2, Late, MlDsa65, &w.keys, &VIEWS, cutoffs, source)
    };
    assert!(under(9, 10, 10, 11, b"").is_some() && under(9, 10, 10, 11, SOURCE).is_none());
    assert!(under(9, 10, 11, 12, SOURCE).is_some() && under(10, 10, 11, 12, SOURCE).is_none());
    assert!(under(2, 11, 10, 20, b"").is_none() && under(2, 8, 10, 10, b"").is_none());
    let others = [(1, 8, 10, 20), (2, 9, 10, 20), (2, 8, 11, 20), (2, 8, 10, 21)];
    assert!(others.into_iter().all(|(p, d, s, k)| w.fill(under(p, d, s, k, SOURCE).unwrap(), &SEED).1 == 0));
}

#[test]
fn a_board_serves_its_own_epoch_alone() {
    let w = World::new(4, Late);
    let seventh = Digests::new(&[1; 32], 7, Late, MlDsa65, &w.keys, &VIEWS, CUT, SOURCE).unwrap();
    let empty = seventh.close(&SEED).close();
    assert!(empty.check(0, Finalize, 7, 5, &[0; 32]) && !empty.check(0, Finalize, 2, 5, &[0; 32]));
    let board = w.board();
    let r = board.field(0, &root(0), Finalize, 2, 5).unwrap();
    assert!(board.check(0, Finalize, 2, 5, &r) && board.meets(0, Finalize, 2, 5, &r));
    for epoch in [1, 3] {
        assert!(board.table(epoch, 5).is_none() && board.field(0, &root(0), Finalize, epoch, 5).is_none());
        assert!(!board.check(0, Finalize, epoch, 5, &r) && !board.meets(0, Finalize, epoch, 5, &r));
        assert!(board.field(0, &root(0), Finalize, epoch, 6).is_none());
        assert!(!board.check(0, Finalize, epoch, 6, &[0; 32]));
    }
}

#[test]
fn a_blank_key_never_counts() {
    let w = World::new(4, Late);
    for byte in [0, 255] {
        let mut keys = w.keys.clone();
        keys[3].fill(byte);
        let mut first = w.start(&keys);
        let batch = first.batch(3, &root(3)).unwrap();
        let sig = stock::blank_signature(&keys[3], BATCH_CONTEXT, &batch.message);
        stock::assert_verifies(&keys[3], BATCH_CONTEXT, &batch.message, &sig);
        assert!(!first.take(3, D, &batch.items, &sig));
    }
}
