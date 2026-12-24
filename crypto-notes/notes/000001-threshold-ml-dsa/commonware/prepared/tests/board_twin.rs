//! The board and the posts beside their second form (tests/twin), on seeded and hostile inputs.

#[allow(dead_code)]
#[path = "twin/board.rs"]
mod board;
#[allow(dead_code)]
#[path = "twin/posts.rs"]
mod posts;

use bytes::Bytes;
use chain_prepared::{
    board::{self as lib, Entry, Post, Record, Roots, Stage, only},
    mocks, posts as lib_posts,
    service::{identity, setup},
};
use commonware_codec::{Decode, DecodeExt, Encode, EncodeSize, ReadExt};
use std::sync::Arc;
use varve::{Identity, Listing, Plan, Setup, Step, log, tree};
use varve_keys::{
    Key, Step as KeyStep,
    hash::{key_leaf, keys_root, shown},
    key,
};

struct Coins(u64);

impl Coins {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.word() % n
    }

    fn one_in(&mut self, n: u64) -> bool {
        self.below(n) == 0
    }

    fn bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| self.word() as u8).collect()
    }

    /// The set, at times with a few parties flipped, or once in 40 calls any set.
    fn near(&mut self, set: u128, n: usize, odds: u64) -> u128 {
        let mut out = set;
        while self.one_in(odds) {
            out ^= 1 << self.below(n as u64 + 1);
        }
        if self.one_in(40) { u128::from(self.word()) << 64 | u128::from(self.word()) } else { out }
    }

    /// The bytes with at most one change: a bit, a byte at its largest, a cut or a tail.
    fn spoil(&mut self, bytes: &[u8]) -> Vec<u8> {
        let (mut out, at) = (bytes.to_vec(), self.below(bytes.len() as u64 + 1) as usize);
        match self.below(5) {
            0 if at < out.len() => out[at] ^= 1 << self.below(8),
            1 if at < out.len() => out[at] = 0xff,
            2 => out.truncate(at),
            3 => out.extend(self.bytes(at % 9)),
            _ => {}
        }
        out
    }
}

fn alt_post(post: &Post) -> board::Post {
    board::Post { step: post.step, size: post.size, digest: post.digest }
}

fn alt_entry(entry: &Entry) -> board::Entry {
    match entry.clone() {
        Entry::Post { round, sender, post, signature } => {
            board::Entry::Post { round, sender, post: alt_post(&post), signature }
        }
        Entry::Heads { round, reader, heads, parts, signature } => {
            board::Entry::Heads { round, reader, heads, parts, signature }
        }
        Entry::Show { round, sender, size, digest, signature } => {
            board::Entry::Show { round, sender, size, digest, signature }
        }
        Entry::Bundles { round, reader, bundles, signature } => {
            board::Entry::Bundles { round, reader, bundles, signature }
        }
        Entry::Root { root, cover, proof } => board::Entry::Root { root, cover, proof },
    }
}

fn alt_record(record: &Record) -> board::Record {
    let Roots { table, size, keys } = record.next;
    board::Record {
        view: record.view,
        parent: record.parent,
        seeds: record.seeds.clone(),
        next: board::Roots { table, size, keys },
        entries: record.entries.iter().map(alt_entry).collect(),
    }
}

/// The second forms of a stored board.
fn alt_bytes(board: &board::Board) -> Vec<u8> {
    [board.running.encode(), board.session.as_ref().map_or(Bytes::new(), Encode::encode)].concat()
}

fn alt_board(mut bytes: Bytes, setup: Option<&Arc<Setup>>) -> Option<board::Board> {
    let running = board::Roots::read(&mut bytes).ok()?;
    let session = match setup {
        Some(setup) if !bytes.is_empty() => Some(board::Session::decode_cfg(bytes, setup).ok()?),
        _ => None,
    };
    Some(board::Board { running, session })
}

/// All that a board holds: its bytes, what the last block must name, and the counted posts.
macro_rules! told {
    ($board:expr, $bytes:expr) => {
        $board.as_ref().map(|board| {
            let closed = board.session.as_ref().and_then(|session| session.closed.as_ref());
            ($bytes(board), format!("{:?} {closed:?}", board.next()))
        })
    };
}

/// Whether both forms read spoiled copies of a record, an entry and a stored board alike.
fn read_alike(coins: &mut Coins, record: &Record, board: &lib::Board, setup: &Arc<Setup>) -> bool {
    let bytes = Bytes::from(coins.spoil(&record.to_bytes()));
    let twin = board::Record::read(&mut bytes.clone()).ok().map(|twin| twin.encode().to_vec());
    let entry = Bytes::from(coins.spoil(&record.entries.first().map_or(Vec::new(), Entry::to_bytes)));
    let entry_twin = board::Entry::decode(entry.clone()).ok().map(|twin| twin.encode());
    let (stored, setup) = (Bytes::from(coins.spoil(&board.to_bytes())), (!coins.one_in(9)).then_some(setup));
    record.to_bytes() == alt_record(record).encode()
        && Record::from_head(&bytes).map(|read| read.to_bytes()) == twin
        && Entry::decode(entry).ok().map(|read| read.encode()) == entry_twin
        && told!(lib::Board::from_bytes(&stored, setup), lib::Board::to_bytes)
            == told!(alt_board(stored, setup), alt_bytes)
}

fn committee(n: u8, plan: Plan) -> (Vec<Identity>, Arc<Setup>) {
    let (identities, listings): (Vec<_>, Vec<_>) = (0..n).map(|i| identity(&[i; 32])).unzip();
    (identities, Arc::new(setup(plan, &[1; 48], 1, &listings).unwrap()))
}

fn certify(setup: &Setup, identities: &[Identity], step: u8, signed: &[u8; 48]) -> Bytes {
    let mut proof = Vec::new();
    for j in 1..=setup.t as u16 {
        let key = identities[usize::from(j) - 1].signing_key();
        let post = log::seal(key, j, &setup.sid, step, signed, &[], &[0; 32]).unwrap();
        proof.push(j as u8);
        proof.extend_from_slice(&post[post.len() - 3309..]);
    }
    proof.into()
}

/// An entry that most often fits the stage.
fn draw(coins: &mut Coins, session: &lib::Session, identities: &[Identity], roots: &[Entry]) -> Entry {
    let (setup, n) = (&session.setup, session.setup.n);
    let posted = |test: fn(&lib::Place) -> bool| {
        (1..=n as u16).filter(|j| session.post(*j).is_some_and(test)).fold(0, |set, j| set | only(j))
    };
    let round = if coins.one_in(8) {
        (session.round + coins.below(4) as u16).saturating_sub(1)
    } else {
        session.round
    };
    let round = if coins.one_in(100) { coins.word() as u16 } else { round };
    let j = if coins.one_in(30) {
        [0, n as u16 + 1, 128, 129, u16::MAX][coins.below(5) as usize]
    } else {
        1 + coins.below(n as u64) as u16
    };
    let kind = if coins.one_in(6) { coins.below(4) as u8 } else { session.stage as u8 };
    let (digest, signature) = ([coins.word() as u8; 48], Bytes::new());
    if coins.one_in(if session.round >= 8 && session.roots.table.is_none() { 10 } else { 300 }) {
        let Entry::Root { root, cover, proof } = roots[coins.below(2) as usize].clone() else {
            unreachable!()
        };
        return match coins.below(6) {
            0 => Entry::Root { root, cover: coins.spoil(&cover).into(), proof },
            1 => Entry::Root { root, cover, proof: coins.spoil(&proof).into() },
            2 => Entry::Root { root: digest, cover, proof },
            _ => Entry::Root { root, cover, proof },
        };
    }
    let entry = match kind {
        0 => {
            let keyed = KeyStep::Join as u8 + (round.wrapping_sub(session.named) % 10) as u8;
            let due = if session.roots.table.is_some() { keyed } else { round as u8 };
            let step =
                if coins.one_in(4) { due.wrapping_add(coins.below(4) as u8).wrapping_sub(1) } else { due };
            let step = if coins.one_in(40) { coins.word() as u8 } else { step };
            let most = lib::max_head(setup, step) as u32;
            let size = if coins.one_in(10) { most + coins.below(2) as u32 } else { 100 };
            Entry::Post { round, sender: j, post: Post { step, size, digest }, signature }
        }
        1 => {
            let heads = coins.near(posted(|_| true), n, 10);
            Entry::Heads {
                round,
                reader: j,
                heads,
                parts: coins.near(heads & session.bound(), n, 3),
                signature,
            }
        }
        2 => {
            let most = session
                .post(j)
                .map_or(0, |at| at.owed.count_ones() * (4 + lib::max_part(setup, at.post.step) as u32));
            let size = if coins.one_in(4) { most + coins.below(2) as u32 } else { 9 };
            Entry::Show { round, sender: j, size, digest, signature }
        }
        _ => Entry::Bundles {
            round,
            reader: j,
            bundles: coins.near(posted(|at| at.show.is_some()), n, 5),
            signature,
        },
    };
    let by =
        if coins.one_in(30) { coins.below(n as u64) as usize } else { usize::from(j).wrapping_sub(1) % n };
    let signed = entry.clone().sign(setup, &identities[by], &[0; 32]).unwrap();
    let alt = alt_entry(&entry).sign(setup, &identities[by], &[0; 32]).unwrap();
    assert_eq!(signed.encode(), alt.encode());
    if coins.one_in(50) { entry } else { signed }
}

/// Runs both forms on one chain of blocks, and gives the stages that it passed, or the first height at which they
/// differ. The second form gets `more` heights more in a window.
fn run(seed: u64, n: u8, count: usize, heights: u64, more: u64) -> Result<[usize; 6], u64> {
    let (identities, setup) = committee(n, Plan { count, ..Plan::plain(8) });
    let table = mocks::session(&setup, &identities, &[], 0).table;
    let (root, cover) = (table.root(), Bytes::from(lib_posts::cover(&setup, &table)));
    assert_eq!(cover, posts::cover(&setup, &table));
    let roots = [
        Entry::Root { root, cover, proof: certify(&setup, &identities, Step::Show as u8, &root) },
        Entry::Root {
            root: [5; 48],
            cover: Bytes::new(),
            proof: certify(&setup, &identities, KeyStep::Show as u8, &shown(&root, &[5; 48])),
        },
    ];
    let (mut coins, window, mut seen) = (Coins(seed), 3, [0; 6]);
    let (mut now, mut alt) = (lib::Board::default(), board::Board::default());
    for height in 1..heights {
        let stuck = now.session.as_ref().is_none_or(|session| session.since + 9 < height);
        let (last, opens) = (coins.one_in(150), stuck || coins.one_in(400));
        let seeds = vec![[height as u8; 32]; coins.below(19) as usize];
        let mut record = Record { view: height + 1, parent: height, seeds, ..Record::default() };
        if let (Some(session), Some(before)) = (&now.session, &alt.session) {
            let pool: Vec<_> = (0..coins.below(3 * u64::from(n)))
                .map(|_| draw(&mut coins, session, &identities, &roots))
                .collect();
            let alt_pool: Vec<_> = pool.iter().map(alt_entry).collect();
            for (entry, twin) in pool.iter().zip(&alt_pool) {
                let said = (session.admits(entry), session.awaits(entry), entry.authentic(&setup));
                let twin_said = (before.admits(twin), before.awaits(twin), twin.authentic(&setup));
                let form = (entry.encode(), entry.encode_size(), entry.signed(&setup));
                if said != twin_said || form != (twin.encode(), twin.encode_size(), twin.signed(&setup)) {
                    return Err(height);
                }
            }
            let room = [0, 8000, 20_000, 1 << 20, 1 << 20, 1 << 20][coins.below(6) as usize];
            record.entries = session.clone().fill(height, &pool, room);
            let twin = before.clone().fill(height, &alt_pool, room);
            if record.entries.encode() != twin.encode() || session.bound() != before.bound() {
                return Err(height);
            }
            if coins.one_in(8) {
                record.entries = pool;
            }
            seen[session.stage as usize] += 1;
            seen[4] += usize::from(session.roots.table.is_some());
            seen[5] += usize::from(session.roots.keys.is_some());
        } else if coins.one_in(8) {
            record.entries.push(roots[0].clone());
        }
        if last != coins.one_in(30) {
            record.next = now.next();
        }
        if last && !coins.one_in(4) {
            record.entries.clear();
        }
        let opens = opens.then(|| setup.clone());
        let next = now.step(window, height, last, opens.clone(), &record);
        let twin = alt.step(window + more, height, last, opens, &alt_record(&record));
        let alike = (0..8).all(|_| read_alike(&mut coins, &record, &now, &setup));
        if told!(next, lib::Board::to_bytes) != told!(twin, alt_bytes) || !alike {
            return Err(height);
        }
        if let (Some(next), Some(twin)) = (next, twin) {
            (now, alt) = (next, twin);
        }
    }
    Ok(seen)
}

#[test]
fn boards_agree_on_seeded_chains() {
    let mut seen = [0; 6];
    for (seed, n, count) in [(1, 4, 0), (2, 4, 1), (3, 7, 2), (4, 4, 1), (5, 5, 1), (6, 10, 1)] {
        let got = run(seed, n, count, 600, 0).unwrap();
        (0..6).for_each(|k| seen[k] += got[k]);
    }
    assert!(seen.iter().all(|count| *count >= 20), "{seen:?}");
    assert_eq!(Stage::Bundles as usize, 3);
}

#[test]
fn another_window_is_seen_to_differ() {
    assert!(run(1, 4, 0, 600, 1).is_err());
}

#[test]
fn bounds_and_views_agree() {
    let (_, base) = committee(4, Plan::plain(1));
    let mut coins = Coins(7);
    let plans = [
        Plan::plain(1),
        Plan { spare: 960, count: 1 << 14, ..Plan::plain(1 << 20) },
        Plan { count: 3, every: 5, ..Plan::plain(77) },
    ];
    for (plan, n) in plans.into_iter().zip([4, 128, 25]) {
        let listings: Vec<_> = (0..n).map(|_| identity(&[0; 32]).1).collect();
        let setup = setup(plan, &[2; 48], 3, &listings).unwrap();
        for step in 0..=255 {
            assert_eq!(lib::max_part(&setup, step), board::max_part(&setup, step));
            assert_eq!(lib::max_head(&setup, step), board::max_head(&setup, step));
        }
    }
    for _ in 0..2000 {
        let view = if coins.one_in(3) { coins.word() } else { coins.below(60) };
        let parent = if coins.one_in(3) { coins.below(40) } else { view.wrapping_sub(coins.below(30)) };
        let record = Record { view, parent: parent.min(u64::MAX - 1), ..Record::default() };
        let views: Vec<_> = alt_record(&record).views().collect();
        let seeded: Vec<_> = views.iter().copied().filter(|view| base.plan.row(*view).is_some()).collect();
        assert_eq!((record.views(), record.seeded(&base.plan)), (views, seeded));
    }
    for count in 0..18 {
        let due = Record { view: 9, parent: 7, seeds: vec![[3; 32]; count], ..Record::default() };
        let mut others = vec![Record { view: 8, ..due.clone() }, Record { parent: 8, ..due.clone() }];
        // These parents name as many views as the true one.
        let (near, far) = (Record { parent: 8, ..due.clone() }, Record { view: 40, ..due.clone() });
        assert!(!Record { parent: 13, ..near.clone() }.shows(&near));
        assert!(!Record { parent: 5, ..far.clone() }.shows(&far));
        for at in 0..=count {
            let mut seeds = due.seeds.clone();
            seeds.get_mut(at).map_or_else(|| (), |seed| seed[at] ^= 1);
            seeds.extend((at == count).then_some([3; 32]));
            others.push(Record { seeds, ..due.clone() });
        }
        assert!(
            due.clone().shows(&due) && others.iter().all(|other| !other.shows(&due) && !due.shows(other))
        );
    }
    for len in [0, 1, 127, 128, 3309, 16_383, 16_384, 2_097_151, 2_097_152] {
        let entry = Entry::Root { root: [0; 48], cover: vec![0; len].into(), proof: vec![0; len / 2].into() };
        assert_eq!(entry.size(), entry.encode().len());
        assert_eq!(entry.encode(), alt_entry(&entry).encode());
    }
    // Each 97th string of three bytes and the first 70,000, as the length of a cover with 600 bytes behind.
    for word in (0u32..1 << 24).step_by(97).chain(0..70_000) {
        let bytes = Bytes::from([&[4; 49][..], &word.to_le_bytes()[..3], &[0; 600]].concat());
        let first = |bytes: &Bytes| [&[0; 16][..], &[0; 7], &[1], bytes].concat().into();
        let (now, alt) = (Record::from_head(&first(&bytes)), board::Record::read(&mut first(&bytes)).ok());
        assert_eq!(now.map(|read| read.to_bytes()), alt.map(|twin: board::Record| twin.encode().to_vec()));
    }
}

#[test]
fn set_ups_agree() {
    let alt = |listings: &[Bytes]| {
        let split = |bytes: &Bytes| {
            let (verifying, encapsulation) = bytes.split_at_checked(chain_core::KEY)?;
            Some(Listing { verifying: verifying.to_vec(), encapsulation: encapsulation.to_vec() })
        };
        let name: Vec<u8> = [&[1; 16][..], &9u64.to_be_bytes(), &[0; 8]].concat();
        let listings = listings.iter().map(split).collect::<Option<Vec<_>>>()?;
        Setup::new(&name.try_into().unwrap(), Plan::plain(2), &listings)
    };
    let (mut coins, mut made) = (Coins(8), 0);
    for _ in 0..200 {
        let mut listings: Vec<_> = (0..3 + coins.below(3) as u8).map(|i| identity(&[i; 32]).1).collect();
        let at = coins.below(listings.len() as u64) as usize;
        listings[at] = coins.spoil(&listings[at]).into();
        let sid = setup(Plan::plain(2), &[1; 48], 9, &listings).map(|setup| setup.sid);
        assert_eq!(sid, alt(&listings).map(|setup| setup.sid));
        made += usize::from(sid.is_some());
    }
    assert!(made > 20 && made < 180);
}

#[test]
fn posts_agree_on_spoiled_bytes() {
    let (identities, setup) = committee(4, Plan { count: 2, ..Plan::plain(8) });
    let (mut coins, mut passed) = (Coins(9), [0; 5]);
    for round in 0..4000 {
        let count = [0, 4, 4, 3][coins.below(4) as usize];
        let parts: Vec<Vec<u8>> = (0..count)
            .map(|_| coins.below(6) as usize)
            .collect::<Vec<_>>()
            .into_iter()
            .map(|len| coins.bytes(len))
            .collect();
        let step = [2, 3, 8, 20][coins.below(4) as usize];
        let mut head = vec![step, count as u8];
        parts.iter().for_each(|part| head.extend(log::part_digest(part)));
        head.extend(coins.bytes(round % 5));
        let frame = |bytes: &[u8]| [&(bytes.len() as u32).to_le_bytes()[..], bytes].concat();
        let signed = [frame(&head), frame(&coins.bytes(3))].concat();
        let reply =
            coins.spoil(&[signed.clone(), parts.iter().flat_map(|part| frame(part)).collect()].concat());
        assert_eq!(lib_posts::split(&reply), posts::split(&reply));
        let signed = if coins.one_in(2) { coins.spoil(&signed) } else { signed };
        let post = Post { step, size: signed.len() as u32 + u32::from(coins.one_in(20)), digest: [0; 48] };
        let fits = lib_posts::fits(&setup, &post, &signed);
        assert_eq!(fits, posts::fits(&setup, &alt_post(&post), &signed));
        assert_eq!(lib_posts::body(&signed), posts::body(&signed));
        assert_eq!(lib_posts::unstore(&reply), posts::unstore(&reply));
        assert_eq!(lib_posts::store(&signed, &reply), posts::store(&signed, &reply));
        assert_eq!(lib_posts::digest(&signed), posts::digest(&signed));
        for j in [1, 2, 4, 5, 128, u16::MAX] {
            assert_eq!(lib_posts::part(&signed, j), posts::part(&signed, j));
        }
        let readers = coins.near(0b1111, 5, 2);
        let owed = |j: &u16| parts.get(usize::from(*j) - 1).map_or(Bytes::new(), |part| part.clone().into());
        let held: Vec<Bytes> = lib::each(readers).map(|j| owed(&j)).collect();
        let bundle = lib_posts::bundle(&held);
        assert_eq!(bundle, posts::bundle(held.iter().map(|part| &part[..])));
        assert_eq!(lib_posts::bundle_digest(&bundle), posts::bundle_digest(&bundle));
        let (bundle, most) = (Bytes::from(coins.spoil(&bundle)), 4 + coins.below(3) as usize);
        let opened = lib_posts::unbundle(&bundle, &signed, readers, most);
        assert_eq!(opened, posts::unbundle(&bundle, &signed, readers, most));
        passed[0] += usize::from(fits);
        passed[1] += usize::from(opened.is_some());
        passed[2] += usize::from(lib_posts::split(&reply).is_some());
    }
    let made = mocks::session(&setup, &identities, &[], 0);
    let (root, cover) = (made.table.root(), lib_posts::cover(&setup, &made.table));
    for _ in 0..500 {
        let cover = coins.spoil(&cover);
        let size = lib_posts::table_size(&setup, &root, &cover);
        assert_eq!(size, posts::table_size(&setup, &root, &cover));
        passed[3] += usize::from(size.is_some());
    }
    let run = [5; 48];
    let leaf = [&identity(&[0; 32]).1[chain_core::KEY..], &[0; 308]].concat();
    let leaves = [key_leaf(&run, setup.plan.keyed(0), &leaf), key_leaf(&run, setup.plan.keyed(1), &[])];
    let root = keys_root(&setup.sid, &run, &tree::build(&leaves)[1]);
    let keys = [&[1, 1][..], &leaf, &leaves[1], &[0, 1], &leaves[0]].concat();
    for _ in 0..1000 {
        let bytes = coins.spoil(&keys);
        let read =
            |keys: Option<Vec<Option<Key>>>| keys.map(|keys| keys.iter().map(key::leaf).collect::<Vec<_>>());
        let now = read(lib_posts::decode_keys(&setup, &root, &run, &bytes));
        assert_eq!(now, read(posts::decode_keys(&setup, &root, &run, &bytes)));
        passed[4] += usize::from(now.is_some());
    }
    assert!(passed.iter().all(|count| *count >= 20), "{passed:?}");
}
