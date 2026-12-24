//! The rules of the board. Each refusal stands beside a twin that passes.

use bytes::Bytes;
use chain_prepared::{
    board::{
        Board, CONTEXT, Entry, Post, Record, Roots, Session, Stage, max_entry, max_head, max_part, only,
    },
    mocks,
    posts::{cover, table_size},
    service::{identity, record, setup},
};
use std::sync::Arc;
use varve::{Identity, Plan, Step, log};
use varve_keys::{Step as KeyStep, hash::shown};

const WINDOW: u64 = 4;

struct Chain {
    identities: Vec<Identity>,
    board: Board,
    height: u64,
}

impl Chain {
    fn new(epoch: u64) -> Chain {
        Chain::with(4, Plan::plain(8), epoch)
    }

    fn with(n: u8, plan: Plan, epoch: u64) -> Chain {
        let (identities, listings): (Vec<_>, Vec<_>) = (0..n).map(|i| identity(&[i; 32])).unzip();
        let setup = Arc::new(setup(plan, &[1; 48], epoch, &listings).unwrap());
        let board = Board::default().step(WINDOW, 1, false, Some(setup), &Record::default()).unwrap();
        Chain { identities, board, height: 1 }
    }

    fn session(&self) -> &Session {
        self.board.session.as_ref().unwrap()
    }

    fn sign(&self, by: u16, entry: Entry) -> Entry {
        let (setup, signer) = (&self.session().setup, &self.identities[usize::from(by) - 1]);
        assert!(signer.sign(CONTEXT, &entry.signed(setup).unwrap().1, &[0; 32]).is_some());
        entry.sign(setup, signer, &[0; 32]).unwrap()
    }

    fn sized(&self, round: u16, sender: u16, step: u8, size: usize) -> Entry {
        let post = Post { step, size: size as u32, digest: [step; 48] };
        self.sign(sender, Entry::Post { round, sender, post, signature: Bytes::new() })
    }

    fn post(&self, sender: u16, step: Step) -> Entry {
        self.sized(self.session().round, sender, step as u8, 100)
    }

    fn heads(&self, reader: u16, heads: u128, parts: u128) -> Entry {
        let round = self.session().round;
        self.sign(reader, Entry::Heads { round, reader, heads, parts, signature: Bytes::new() })
    }

    /// A receipt for all heads, and for all parts but those of these senders.
    fn lacks(&self, reader: u16, senders: u128) -> Entry {
        let all = (1..=128).filter(|j| self.session().post(*j).is_some()).fold(0, |set, j| set | only(j));
        self.heads(reader, all, self.session().bound() & !senders)
    }

    fn show(&self, sender: u16, size: usize) -> Entry {
        let (round, size) = (self.session().round, size as u32);
        self.sign(sender, Entry::Show { round, sender, size, digest: [9; 48], signature: Bytes::new() })
    }

    fn bundles(&self, reader: u16, bundles: u128) -> Entry {
        let round = self.session().round;
        self.sign(reader, Entry::Bundles { round, reader, bundles, signature: Bytes::new() })
    }

    fn root(&self, step: u8, signers: &[u16]) -> Entry {
        let (root, cover) = self.table();
        let Entry::Root { proof, .. } = self.certified(step, root, root, signers) else { unreachable!() };
        Entry::Root { root, cover, proof }
    }

    /// The root and cover of a table for this session.
    fn table(&self) -> ([u8; 48], Bytes) {
        let table = mocks::session(&self.session().setup, &self.identities, &[], 0).table;
        assert_eq!(
            table_size(&self.session().setup, &table.root(), &cover(&self.session().setup, &table)),
            Some(table.to_bytes().len())
        );
        (table.root(), cover(&self.session().setup, &table).into())
    }

    fn certified(&self, step: u8, root: [u8; 48], signed: [u8; 48], signers: &[u16]) -> Entry {
        let mut proof = Vec::new();
        for j in signers {
            let key = self.identities[usize::from(*j) - 1].signing_key();
            let post = log::seal(key, *j, &self.session().setup.sid, step, &signed, &[], &[0; 32]).unwrap();
            proof.push(*j as u8);
            proof.extend_from_slice(&post[post.len() - 3309..]);
        }
        Entry::Root { root, cover: Bytes::new(), proof: proof.into() }
    }

    fn takes(&self, entries: &[Entry]) -> Option<Board> {
        let record = Record { entries: entries.to_vec(), ..Record::default() };
        self.board.step(WINDOW, self.height + 1, false, None, &record)
    }

    fn block(&mut self, entries: &[Entry]) {
        self.board = self.takes(entries).unwrap();
        self.height += 1;
    }

    fn posts(&mut self, step: Step, senders: &[u16]) {
        self.block(&senders.iter().map(|j| self.post(*j, step)).collect::<Vec<_>>());
    }

    /// Empty blocks, until the stage ends.
    fn wait(&mut self) -> u64 {
        let (at, from) = ((self.session().round, self.session().stage), self.height);
        while (self.session().round, self.session().stage) == at {
            assert!(self.height < from + 3 * WINDOW, "the stage does not end");
            self.block(&[]);
        }
        self.height - from
    }

    /// The senders say that they hold all.
    fn receipts(&mut self) {
        let senders = (1..=128).filter(|j| self.session().post(*j).is_some());
        self.block(&senders.map(|j| self.lacks(j, 0)).collect::<Vec<_>>());
    }

    fn round(&mut self, step: Step, senders: &[u16]) {
        self.posts(step, senders);
        if self.session().stage == Stage::Posts {
            self.wait();
        }
        self.receipts();
    }

    fn counted(&self) -> Option<Vec<u16>> {
        Some(
            (1..)
                .zip(self.session().closed.as_ref()?.iter())
                .filter(|(_, p)| p.is_some())
                .map(|(j, _)| j)
                .collect(),
        )
    }
}

#[test]
fn a_post_fills_its_own_place_once() {
    let chain = Chain::new(1);
    let post = chain.post(2, Step::Join);
    let most = max_head(&chain.session().setup, 1);
    assert!(chain.takes(std::slice::from_ref(&post)).is_some());
    assert!(chain.takes(&[post.clone(), post.clone()]).is_none());
    assert!(chain.takes(&[chain.sign(3, post.clone())]).is_none());
    assert!(Chain::new(2).takes(&[post]).is_none());
    assert!(chain.takes(&[chain.sized(2, 2, 1, 100)]).is_none());
    assert!(chain.takes(&[chain.post(2, Step::Deal)]).is_none());
    assert!(chain.takes(&[chain.sized(1, 2, 1, most)]).is_some());
    assert!(chain.takes(&[chain.sized(1, 2, 1, most + 1)]).is_none());
    for sender in [0, 5] {
        let post = Post { step: 1, size: 1, digest: [0; 48] };
        let stray = Entry::Post { round: 1, sender, post, signature: Bytes::new() };
        assert!(chain.takes(&[chain.sign(1, stray)]).is_none());
    }
}

#[test]
fn posts_end_on_the_whole_roster_or_on_a_quorum_at_the_deadline() {
    let mut all = Chain::new(1);
    assert!(all.takes(&[all.heads(1, 0, 0)]).is_none());
    all.posts(Step::Join, &[1, 2, 3, 4]);
    assert_eq!((all.counted(), all.session().stage), (None, Stage::Heads));
    all.receipts();
    assert_eq!((all.counted(), all.session().round), (Some(vec![1, 2, 3, 4]), 2));
    all.block(&[]);
    assert_eq!(all.counted(), None);

    let mut few = Chain::new(1);
    few.posts(Step::Join, &[1, 2]);
    (0..2 * WINDOW).for_each(|_| few.block(&[]));
    assert_eq!(few.session().stage, Stage::Posts);
    few.round(Step::Join, &[4]);
    assert_eq!(few.counted(), Some(vec![1, 2, 4]));
    assert!(few.takes(&[few.post(3, Step::Deal)]).is_none());
    assert!(few.takes(&[few.post(4, Step::Deal)]).is_some());

    let mut early = Chain::new(1);
    early.posts(Step::Join, &[1, 2, 3]);
    assert_eq!(early.wait(), WINDOW - 1);
}

#[test]
fn a_post_counts_only_if_a_quorum_holds_its_head() {
    let mut chain = Chain::new(1);
    chain.posts(Step::Join, &[1, 2, 3, 4]);
    assert!(chain.takes(&[chain.heads(1, 0b1111, 0)]).is_some());
    assert!(chain.takes(&[chain.heads(1, 0b11111, 0)]).is_none());
    assert!(chain.takes(&[chain.heads(1, 0b1111, 1)]).is_none());
    assert!(chain.takes(&[chain.heads(1, 1, 0), chain.heads(1, 2, 0)]).is_none());
    assert!(chain.takes(&[chain.sign(2, chain.heads(1, 1, 0))]).is_none());
    // The stage ends once each head is held, once all senders have spoken, or at the deadline.
    let ends = |entries: &[Entry]| {
        chain.takes(entries).unwrap().session.unwrap().closed.map(|c| c.iter().flatten().count())
    };
    let named = |sets: &[u128]| (1..).zip(sets).map(|(j, set)| chain.heads(j, *set, 0)).collect::<Vec<_>>();
    assert_eq!(ends(&named(&[15, 15, 15])), Some(4));
    assert_eq!(ends(&named(&[15, 15, 7])), None);
    assert_eq!(ends(&named(&[15, 15, 7, 0])), Some(3));
    chain.block(&named(&[15, 15, 7]));
    assert_eq!(chain.wait(), WINDOW - 1);
    assert_eq!(chain.counted(), Some(vec![1, 2, 3]));
    assert!(chain.takes(&[chain.post(4, Step::Deal)]).is_none());
}

#[test]
fn a_dealing_counts_only_if_a_quorum_holds_the_parts_that_it_owes() {
    let mut chain = Chain::with(7, Plan::plain(8), 1);
    chain.round(Step::Join, &[1, 2, 3, 4, 5, 6, 7]);
    chain.posts(Step::Deal, &[1, 2, 3, 4, 5, 6]);
    chain.wait();
    assert!(chain.takes(&[chain.post(7, Step::Deal)]).is_none());
    assert!(chain.takes(&[chain.heads(1, 0b10, 0b10)]).is_some());
    assert!(chain.takes(&[chain.heads(1, 0b10, 0b110)]).is_none());
    assert!(chain.takes(&[chain.show(2, 9)]).is_none());
    // Sender 2 owes two parts, 3 and 4 owe one, and 5 owes three.
    chain.block(&[chain.lacks(1, 0b10010), chain.lacks(2, 0b10000), chain.lacks(7, 0b11110)]);
    chain.block(&[3, 4, 5].map(|j| chain.lacks(j, 0)));
    assert_eq!(chain.session().stage, Stage::Heads);
    chain.block(&[chain.lacks(6, 0)]);
    assert_eq!(chain.session().stage, Stage::Shows);
    let part = 4 + max_part(&chain.session().setup, Step::Deal as u8);
    for (sender, size, fits) in
        [(2, 2 * part, true), (2, 2 * part + 1, false), (3, part + 1, false), (1, 0, false), (5, 9, false)]
    {
        assert_eq!(chain.takes(&[chain.show(sender, size)]).is_some(), fits);
    }
    assert!(chain.takes(&[chain.show(2, 9), chain.show(2, 8)]).is_none());
    assert!(chain.takes(&[chain.sign(1, chain.show(2, 9))]).is_none());
    assert!(chain.takes(&[chain.bundles(1, 0)]).is_none());
    let shown = chain.takes(&[2, 3, 4].map(|j| chain.show(j, 9))).unwrap();
    assert_eq!(shown.session.unwrap().stage, Stage::Bundles);
    let mut none = Chain { board: chain.board.clone(), height: chain.height, ..Chain::new(1) };
    assert_eq!((none.wait(), none.counted()), (WINDOW, Some(vec![1, 6])));

    chain.block(&[chain.show(2, 9), chain.show(3, 9)]);
    assert_eq!(chain.wait(), WINDOW - 1);
    assert!(chain.takes(&[chain.bundles(1, 0b1000)]).is_none());
    assert!(chain.takes(&[chain.bundles(1, 0b10), chain.bundles(1, 0b100)]).is_none());
    assert!(chain.takes(&[chain.sign(2, chain.bundles(1, 0b10))]).is_none());
    let ends = |entries: &[Entry]| {
        chain.takes(entries).unwrap().session.unwrap().closed.map(|c| c.iter().flatten().count())
    };
    assert_eq!(ends(&[1, 2, 3, 5, 7].map(|j| chain.bundles(j, 0b110))), Some(4));
    assert_eq!(ends(&[1, 2, 3, 4, 6].map(|j| chain.bundles(j, 0))), Some(2));
    chain.block(&[1, 2, 3, 7].map(|j| chain.bundles(j, 0b110)));
    chain.block(&[chain.bundles(5, 0b10)]);
    assert_eq!((chain.wait(), chain.counted()), (WINDOW - 2, Some(vec![1, 2, 6])));
}

/// Receipts wait for slices too, so a round with slices hears all its senders.
#[test]
fn a_round_with_parts_waits_for_all_senders() {
    for (step, early) in [(Step::Coin, true), (Step::Spread, false)] {
        let mut chain = Chain::new(1);
        for before in [Step::Join, Step::Deal, Step::State, Step::Echo].into_iter().chain([Step::Coin]) {
            if before != step {
                chain.round(before, &[1, 2, 3, 4]);
            }
        }
        chain.posts(step, &[1, 2, 3, 4]);
        assert_eq!(chain.session().bound(), 0);
        chain.block(&[1, 2, 3].map(|j| chain.lacks(j, 0)));
        assert_eq!(chain.counted().is_some(), early);
    }
}

#[test]
fn long_posts_have_their_rounds() {
    let mut chain = Chain::new(1);
    chain.round(Step::Join, &[1, 2, 3, 4]);
    chain.round(Step::Deal, &[1, 2, 3, 4]);
    chain.round(Step::State, &[1, 2, 3, 4]);
    for (step, fits) in [(Step::State, false), (Step::Answer, true), (Step::Echo, true), (Step::Coin, false)]
    {
        assert_eq!(chain.takes(&[chain.post(1, step)]).is_some(), fits);
    }
    chain.round(Step::File, &[1, 2, 3]);
    for (step, fits) in [(Step::Answer, false), (Step::File, false), (Step::Echo, true)] {
        assert_eq!(chain.takes(&[chain.post(1, step)]).is_some(), fits);
    }
    assert!(chain.takes(&[chain.post(4, Step::Answer)]).is_none());
    assert!(chain.takes(&[chain.post(4, Step::File)]).is_some());
}

#[test]
fn the_last_block_names_the_first_certified_root() {
    let mut chain = Chain::new(1);
    let show = Step::Show as u8;
    assert!(chain.takes(&[chain.root(show, &[1, 2])]).is_none());
    assert!(chain.takes(&[chain.root(show, &[1, 2, 2])]).is_none());
    assert!(chain.takes(&[chain.root(Step::Echo as u8, &[1, 2, 3])]).is_none());
    let Entry::Root { root, cover, proof } = chain.root(show, &[1, 2, 3]) else { unreachable!() };
    for at in [0, 100, cover.len() - 1] {
        let mut other = cover.to_vec();
        other[at] ^= 1;
        assert!(chain.takes(&[Entry::Root { root, cover: other.into(), proof: proof.clone() }]).is_none());
    }
    let named = chain.takes(&[Entry::Root { root, cover, proof }]).unwrap().next();
    let last = |chain: &Chain, record: Record| chain.board.step(WINDOW, 9, true, None, &record);
    assert!(last(&chain, Record::default()).is_some());
    assert!(last(&chain, Record { entries: vec![chain.post(1, Step::Join)], ..Record::default() }).is_none());
    assert!(last(&chain, Record { next: named, ..Record::default() }).is_none());
    chain.block(&[chain.root(show, &[1, 2, 4])]);
    assert!(chain.takes(&[chain.root(show, &[1, 2, 3])]).is_none());
    assert!(chain.takes(&[chain.post(1, Step::Deal)]).is_none());
    assert!(last(&chain, Record::default()).is_none());
    let after = last(&chain, Record { next: named, ..Record::default() }).unwrap();
    assert!(after.running == named && after.session.is_none());
    let early = Record { next: named, ..Record::default() };
    assert!(chain.board.step(WINDOW, 5, false, None, &early).is_none());
    let stray = Record { entries: vec![chain.post(1, Step::Join)], ..Record::default() };
    assert!(after.step(WINDOW, 10, false, None, &stray).is_none());
    assert!(after.step(WINDOW, 10, false, None, &Record::default()).is_some());
}

#[test]
fn batches_of_keys_follow_the_table() {
    let mut chain = Chain::with(4, Plan { count: 1, ..Plan::plain(8) }, 1);
    let keys =
        |chain: &Chain, sender, step: KeyStep| chain.sized(chain.session().round, sender, step as u8, 100);
    chain.round(Step::Join, &[1, 2, 3, 4]);
    assert!(chain.takes(&[keys(&chain, 1, KeyStep::Join)]).is_none());
    chain.block(&[chain.root(Step::Show as u8, &[1, 2, 3])]);
    assert_eq!(chain.session().named, chain.session().round);
    assert!(chain.takes(&[chain.post(1, Step::Deal)]).is_none());
    assert!(chain.takes(&[keys(&chain, 1, KeyStep::Show)]).is_none());
    for step in [KeyStep::Join, KeyStep::Decide, KeyStep::Reveal] {
        chain.block(&[1, 2, 3, 4].map(|j| keys(&chain, j, step)));
        chain.receipts();
    }
    assert!(chain.takes(&[keys(&chain, 1, KeyStep::Decide)]).is_none());
    assert!(chain.takes(&[keys(&chain, 1, KeyStep::Join)]).is_some());
    chain.block(&[1, 2, 3, 4].map(|j| keys(&chain, j, KeyStep::Join)));
    chain.receipts();
    for dealers in [1, 2] {
        let step = |j| if j <= dealers { KeyStep::Deal } else { KeyStep::Decide };
        let mut mixed = Chain {
            board: chain.takes(&[1, 2, 3, 4].map(|j| keys(&chain, j, step(j)))).unwrap(),
            height: chain.height + 1,
            ..Chain::new(1)
        };
        assert_eq!(mixed.takes(&[mixed.heads(4, 15, only(1))]).is_some(), dealers == 2);
        assert!(mixed.takes(&[mixed.heads(4, 15, only(3))]).is_none());
        mixed.block(&[mixed.heads(4, 15, 0), mixed.lacks(1, 0), mixed.lacks(2, 0), mixed.lacks(3, 0)]);
        assert_eq!(mixed.session().stage, if dealers == 2 { Stage::Shows } else { Stage::Posts });
    }
    let root = |table| chain.certified(KeyStep::Show as u8, [6; 48], shown(&table, &[6; 48]), &[2, 3, 4]);
    assert!(chain.takes(&[root([4; 48])]).is_none());
    let Entry::Root { root: keys, proof, .. } = root(chain.table().0) else { unreachable!() };
    assert!(chain.takes(&[Entry::Root { root: keys, cover: chain.table().1, proof }]).is_none());
    let done = chain.takes(&[root(chain.table().0)]).unwrap();
    assert_eq!(done.next().keys, Some([6; 48]));
}

#[test]
fn entries_wait_for_a_later_stage_or_the_next_round() {
    let mut chain = Chain::new(1);
    assert!(!chain.session().awaits(&chain.sized(2, 1, Step::Deal as u8, 9)));
    assert!(!chain.session().awaits(&chain.sized(2, 1, KeyStep::Join as u8, 9)));
    assert!(chain.session().awaits(&chain.heads(1, 1, 0)));
    chain.posts(Step::Join, &[1, 2, 3]);
    assert!(chain.session().awaits(&chain.sized(2, 1, Step::Deal as u8, 9)));
    assert!(!chain.session().awaits(&chain.sized(2, 4, Step::Deal as u8, 9)));
    chain.wait();
    let most = max_head(&chain.session().setup, Step::Deal as u8);
    for (step, size, fits) in [
        (Step::Deal, most, true),
        (Step::Deal, most + 1, false),
        (Step::File, 9, false),
        (Step::Join, 9, false),
    ] {
        assert_eq!(chain.session().awaits(&chain.sized(2, 1, step as u8, size)), fits);
    }
    assert!(!chain.session().awaits(&chain.sized(3, 1, Step::State as u8, 9)));
    assert!(!chain.session().awaits(&chain.post(4, Step::Join)));
    let old = chain.heads(1, 1, 0);
    chain.receipts();
    assert!(!chain.session().awaits(&old));
    assert!(chain.session().awaits(&chain.bundles(3, 0)) && !chain.session().awaits(&chain.bundles(4, 0)));
}

#[test]
fn a_leader_takes_a_root_first_and_keeps_to_its_room() {
    let chain = Chain::with(4, Plan { count: 1, ..Plan::plain(8) }, 1);
    let mut pool: Vec<_> = [1, 1, 2, 3].map(|j| chain.post(j, Step::Join)).into();
    let fill = |pool: &[Entry], room| chain.session().clone().fill(chain.height + 1, pool, room);
    assert_eq!([1, 6000, 7000, 1 << 16].map(|room| fill(&pool, room).len()), [1, 1, 2, 3]);
    pool.extend([chain.sized(2, 4, KeyStep::Join as u8, 9), chain.root(Step::Show as u8, &[1, 2, 3])]);
    assert_eq!(fill(&pool, 1 << 16), [pool[5].clone(), pool[4].clone()]);
}

#[test]
fn records_and_sessions_decode_as_they_were_written() {
    let mut chain = Chain::new(1);
    chain.round(Step::Join, &[1, 2, 3, 4]);
    chain.posts(Step::Deal, &[1, 2, 3, 4]);
    chain.block(&[chain.lacks(1, 6), chain.lacks(2, 0), chain.lacks(3, 0), chain.lacks(4, 0)]);
    chain.block(&[chain.show(2, 9), chain.show(3, 9)]);
    chain.block(&[chain.bundles(1, 6)]);
    let entries = vec![
        chain.post(4, Step::Join),
        chain.lacks(1, 6),
        chain.show(2, 9),
        chain.bundles(1, 6),
        chain.root(10, &[1, 2, 3]),
    ];
    let written = Record {
        view: 9,
        parent: 7,
        seeds: vec![[3; 32]; 2],
        next: Roots { table: Some([4; 48]), size: 7, keys: None },
        entries,
    };
    let bytes = Bytes::from(written.to_bytes());
    assert_eq!(record(&[&bytes[..], b"filler"].concat().into()), Some(written));
    for cut in 0..bytes.len() {
        assert_eq!(record(&bytes.slice(..cut)), None);
    }
    assert_eq!(record(&Record { parent: u64::MAX, ..Record::default() }.to_bytes().into()), None);
    // A length of three bytes, cut at each place, and the cap on the signatures of a root.
    let most = max_entry(128);
    assert!(most < 1 << 21);
    let root = |len| Entry::Root { root: [1; 48], cover: Bytes::new(), proof: vec![7; len].into() };
    let long = |len| Bytes::from(Record { entries: vec![root(len)], ..Record::default() }.to_bytes());
    let whole = long(16_384);
    assert!((0..whole.len()).all(|cut| record(&whole.slice(..cut)).is_none()) && record(&whole).is_some());
    assert!(record(&long(most)).is_some() && record(&long(most + 1)).is_none());
    let stored = chain.board.to_bytes();
    assert_eq!(Board::from_bytes(&stored, Some(&chain.session().setup)).unwrap().to_bytes(), stored);
}
