//! From the draw of the masks to the drop of what is stored, no thread frees a block that holds a run of the secrets
//! named below. A first run on the same seeds tells them. The search knows vectors at the start of each 256 values. It
//! does not know the keys and products of MACs, partial sums, or transforms in the main ring. It watches a run on the
//! plain engine, which ends in a refused reply at one party and a refused share at another.
#![allow(unsafe_code)]
mod common;

use common::{committee, identity};
use graupel::fips::{LEN_K, LEN_L};
use graupel::hash::Digest;
use graupel::mark::NAME;
use graupel::sharing;
use graupel::table::uniform_half;
use graupel_fhe::dealer::residues;
use graupel_fhe::opening::{LIMBS, PRIMES, Ring};
use graupel_fhe::table::RowKind;
use graupel_keygen::claims::{BARE_AT, claims, digit_counts, groups, weights_at};
use graupel_keygen::draws::places::{
    A, BARE_GAMMA, BARE_M, BARE_M2, BARE_N, DIGITS, GAMMA, GROUPS, MAIN, OK, OPENING, PROJECTION, S,
};
use graupel_keygen::draws::{Streams, masks, row_errors};
use graupel_keygen::engine::Plain;
use graupel_keygen::hash::{label, pair_key_half, point};
use graupel_keygen::projection::{Projection, rounded_weight, signed, tie};
use graupel_keygen::rounds::{
    COIN, DIGIT_SUMS, LIST, MASK, OPEN, POINT, POINT_BYTES, PROJECT, STORE, UPLOAD, of_uploaders, streamed,
    travels,
};
use graupel_keygen::upload::{
    self, TRIAL_BOUND, adjust_digits, gamma_share, rows_in_order, t_part, write_row,
};
use graupel_keygen::{Admitted, Coordinator, Party, Step, reference_string};
use graupel_reshare::hash::record;
use harness::seed::Seeds;
use moulin_core::field::{Fp, P};
use moulin_core::secret::Secret;
use moulin_mpc::channel::Channel;
use moulin_mpc::coins::Coins;
use moulin_mpc::error::Abort;
use moulin_mpc::hash::{Stream, hash, prf};
use moulin_mpc::labels;
use moulin_mpc::task::Task;
use moulin_mpc::wire::{len, read_into};
use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};

const SEEDS: Seeds = Seeds::Fixed("vectors");
const T: usize = 2;
const N: usize = 3;
const CAPSULE: usize = 1_568;
/// An uploader draws its masks on the reply to this round.
const DRAW: usize = 17;

/// The runs of bytes that are sought, each under the hash of its first 24 bytes and with the number of its name.
#[derive(Default)]
struct Sought {
    names: Vec<&'static str>,
    runs: Vec<(u32, usize, Vec<u8>)>,
    hashes: Vec<u64>,
}

fn short_hash(bytes: &[u8]) -> u32 {
    let word = |k: usize| u64::from_le_bytes(bytes[8 * k..8 * k + 8].try_into().unwrap());
    let mix = |sum: u64, k| (sum.rotate_left(23) ^ word(k)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    ((0..3).fold(0, mix) >> 32) as u32
}

/// The word of the filter that a hash names, and its two bits there.
fn filter(hash: u32) -> (usize, u64) {
    (hash as usize >> 14, 1 << (hash >> 8 & 63) | 1 << (hash >> 2 & 63))
}

impl Sought {
    /// Adds the run of this length at each step of the bytes, unless it starts with zeros as a wiped block does.
    fn add(&mut self, name: &'static str, bytes: &[u8], step: usize, length: usize) {
        if !self.names.contains(&name) {
            self.names.push(name);
        }
        let number = self.names.iter().position(|&known| known == name).unwrap();
        for run in bytes.chunks(step).filter(|run| run.len() >= length && run[..24] != [0; 24]) {
            self.runs.push((short_hash(run), number, run[..length].to_vec()));
        }
    }

    /// Adds the first values of each 256, as many as fill this many bytes.
    fn values<const W: usize>(
        &mut self,
        name: &'static str,
        x: impl Iterator<Item = [u8; W]>,
        length: usize,
    ) {
        self.add(name, &Vec::from_iter(x.flatten()), 256 * W, length);
    }

    fn key(&mut self, name: &'static str, bytes: &[u8]) {
        self.add(name, bytes, 32, 32);
    }

    fn wide(&mut self, name: &'static str, x: &[i128]) {
        self.values(name, x.iter().map(|x| x.to_le_bytes()), 128);
    }

    fn integers(&mut self, name: &'static str, x: &[i64]) {
        self.values(name, x.iter().map(|x| x.to_le_bytes()), 128);
    }

    fn words(&mut self, name: &'static str, x: &[u32]) {
        self.values(name, x.iter().map(|x| x.to_le_bytes()), 64);
    }

    fn shares(&mut self, name: &'static str, x: &[Fp]) {
        self.values(name, x.iter().map(|x| x.value().to_le_bytes()), 32);
    }

    fn ready(mut self) -> Self {
        self.runs.sort();
        self.hashes = vec![0; 1 << 18];
        self.runs.iter().for_each(|run| self.hashes[filter(run.0).0] |= filter(run.0).1);
        self
    }

    /// One bit for each name of which a run starts at a multiple of step.
    fn within(&self, bytes: &[u8], step: usize) -> u64 {
        let mut found = 0;
        for at in (0..bytes.len().saturating_sub(31)).step_by(step) {
            let hash = short_hash(&bytes[at..]);
            let (word, bits) = filter(hash);
            if self.hashes[word] & bits == bits {
                let first = self.runs.partition_point(|run| run.0 < hash);
                let like = self.runs[first..].iter().take_while(|run| run.0 == hash);
                like.filter(|run| bytes[at..].starts_with(&run.2)).for_each(|run| found |= 1 << run.1);
            }
        }
        found
    }
}

static SOUGHT: OnceLock<Sought> = OnceLock::new();
static WATCHES: AtomicBool = AtomicBool::new(false);
static FOUND: AtomicU64 = AtomicU64::new(0);

/// An allocator that searches each block before it frees it, on each thread. A block that grows always moves.
struct Search;

// SAFETY: each call goes to the system's allocator with the same arguments, and a block is read before it is freed.
unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let (true, Some(sought)) = (WATCHES.load(SeqCst), SOUGHT.get()) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            FOUND.fetch_or(sought.within(bytes, layout.align().min(8)), SeqCst);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

/// The value of a call, and the names of the secrets in the blocks that any thread frees meanwhile.
fn watched<R>(call: impl FnOnce() -> R) -> (R, Vec<&'static str>) {
    FOUND.store(0, SeqCst);
    WATCHES.store(true, SeqCst);
    let value = call();
    WATCHES.store(false, SeqCst);
    let names = SOUGHT.get().map_or(&[][..], |sought| &sought.names);
    let found = (0..names.len()).filter(|k| FOUND.load(SeqCst) >> k & 1 == 1);
    (value, Vec::from_iter(found.map(|k| names[k])))
}

/// What a run shows: the messages and replies of each round, what each party stores, and what the search found.
#[derive(Default)]
struct Run {
    task: Vec<u8>,
    messages: Vec<Vec<Vec<u8>>>,
    common: Vec<Vec<u8>>,
    private: Vec<Vec<Vec<u8>>>,
    stored: Vec<Admitted>,
    refused: Vec<graupel_keygen::Abort>,
    found: Vec<(usize, usize, Vec<&'static str>)>,
}

/// One run up to the store. In the watched one the first party evaluates the trial block, the second gets a false last
/// reply, and the third finds its place taken.
fn run(watch: bool) -> Run {
    let told = committee(SEEDS, T as u8, N);
    let crs = reference_string(&told);
    let (mut coordinator, task) = Coordinator::<Plain>::start(&told).unwrap();
    let start = |i| Party::<Plain>::start(&crs, &identity(SEEDS, i), &told, &[], &task, &fresh(i)).unwrap();
    let trial = |i| (watch && i == 0).then_some(TRIAL_BOUND);
    let mut taken = [[3; NAME]];
    taken[0][64..128].copy_from_slice(&told.hash());
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..N)
        .map(|i| (i, start(i)))
        .map(|(i, (party, message))| (party.with_trial(trial(i)), message))
        .unzip();
    let mut run = Run { task, ..Run::default() };
    for round in 0..STORE {
        for place in coordinator.owing() {
            coordinator.take(place, &messages[place]).unwrap();
        }
        let replies = coordinator.close(&crs).unwrap();
        run.messages.push(std::mem::take(&mut messages));
        for (place, party) in parties.iter_mut().enumerate() {
            let mut reply = replies.to(place);
            if watch && round == OPEN && place == 1 {
                reply[0] ^= 1;
            }
            let mut call = || match party.round(&crs, &reply)? {
                Step::Send(message) => Ok((message, None)),
                Step::Listen => Ok((Vec::new(), None)),
                Step::Store(stored) => Ok((Vec::new(), Some(stored.admit(&taken[..watch as usize])?))),
            };
            let (step, found) = if round < DRAW { (call(), Vec::new()) } else { watched(call) };
            if !found.is_empty() {
                run.found.push((round, place, found));
            }
            match step {
                Ok((message, stored)) => {
                    messages.push(message);
                    run.stored.extend(stored);
                }
                Err(cause) => run.refused.push(cause),
            }
        }
        run.common.push(replies.common);
        run.private.push(replies.private);
    }
    assert_eq!(watched(|| drop(parties)).1, [""; 0]);
    run
}

fn fresh(i: usize) -> [u8; 64] {
    SEEDS.get("keygen fresh", i, 0)
}

fn read(bytes: &[u8], count: usize) -> Vec<Fp> {
    let mut values = Vec::new();
    read_into(&bytes[..count / 2 * 11], &mut values);
    values
}

fn less(a: &[Fp], b: &[Fp]) -> Vec<Fp> {
    Vec::from_iter(a.iter().zip(b).map(|(&a, &b)| a - b))
}

fn narrowed(x: &[i128]) -> Vec<i64> {
    Vec::from_iter(x.iter().map(|&x| x as i64))
}

struct ErrorKey([u8; 64]);

impl Streams for ErrorKey {
    fn stream(&self, step: &[u8], number: u16) -> Result<Stream, Abort> {
        Ok(prf(&self.0, labels::DRAW, &[step, &number.to_le_bytes()]))
    }
}

/// The public values of a run that the secrets depend on. digests[r] is the digest on which round r is sent.
struct Public<'a> {
    run: &'a Run,
    sid: Digest,
    digests: Vec<Digest>,
    opened: Vec<Fp>,
}

impl Public<'_> {
    /// The key of each two parties, with the secrets of their capsules.
    fn pair_keys(&self, sought: &mut Sought) -> [[[u8; 32]; N]; N] {
        let (mut keys, hash) = ([[[0; 32]; N]; N], committee(SEEDS, T as u8, N).hash());
        let capsule = |from: usize, to: usize| {
            let got = &self.run.private[1][to];
            &got[got.len() - CAPSULE * (N - 1)..][CAPSULE * (from - (from > to) as usize)..][..CAPSULE]
        };
        for (a, b) in (0..N).flat_map(|a| (0..N).map(move |b| (a, b))).filter(|(a, b)| a != b) {
            let seed = identity(SEEDS, b).kem_seed;
            let secret = kem::decapsulate(kem::Set::MlKem1024, &seed, capsule(a, b)).unwrap();
            let (low, high) = (a.min(b), a.max(b));
            let half =
                pair_key_half(&secret[..], a + 1, b + 1, &hash, capsule(low, high), capsule(high, low));
            for k in 0..32 {
                keys[a][b][k] ^= half[k];
                keys[b][a][k] ^= half[k];
            }
            sought.key("secret of a capsule", &secret[..]);
            sought.key("half of a pair key", &half[..]);
        }
        keys
    }

    /// The shares that a party sent in a round, without their pad.
    fn unpadded(
        &self,
        sought: &mut Sought,
        keys: &[[u8; 32]],
        i: usize,
        round: usize,
        count: usize,
    ) -> Vec<Fp> {
        let task = Task::read(*b"graupel1", &self.run.task).unwrap();
        let (channel, mut pad) =
            (Channel::party(task, 0, i, Secret::new(keys.concat()), None), vec![Fp::ZERO; count]);
        let input = [(round as u16).to_le_bytes().to_vec(), self.digests[round].to_vec()];
        channel.add_zero(label::LATE, &input, &mut pad);
        let own = of_uploaders(round).filter(|_| i < T).map_or(0, |field| len(&field.entry));
        let shares = less(&read(&self.run.messages[round][i][own..], count), &pad);
        sought.shares("pad on shares", &pad);
        sought.shares("shares without their pad", &shares);
        shares
    }

    /// An uploader's draws. It gives the integer that it takes from each value of the long row.
    fn draws(&self, sought: &mut Sought, i: usize, coins: &Coins) -> Vec<i64> {
        let drawn = masks(coins, &digit_counts()).unwrap();
        let lists = [&drawn.projections, &drawn.m2, &drawn.m3, &drawn.digits];
        lists.iter().for_each(|list| sought.wide("drawn mask", list));
        sought.wide("drawn mask", &drawn.secrets);
        sought.wide("noise of Gamma", &drawn.gamma_noise);
        let (secrets, gamma) = (narrowed(&drawn.secrets), gamma_share(&drawn.secrets[A], &drawn.gamma_noise));
        let mut bare = Vec::from_iter(lists.iter().flat_map(|list| narrowed(list)));
        adjust_digits(&mut bare[BARE_N], &claims());
        bare.extend_from_slice(&gamma);
        sought.integers("mask", &secrets);
        sought.integers("bare mask", &bare);
        sought.integers("part of Gamma", &[&gamma[..], &gamma].concat());
        let (rows, ring, mut key) = (rows_in_order(), Ring::new(), [0; 64]);
        let chain = &rows.iter().max_by_key(|row| row.primes.len()).unwrap().primes;
        chain.iter().for_each(|&p| sought.words("residues of masks", &residues(&secrets, p)));
        sought.words("residues of masks", &residues(&secrets[S], graupel::fips::Q));
        let key_slots = ring.from_integers(&secrets[OK]);
        sought.words("transform of the mask on ok", &key_slots);
        coins.dither(0, &self.digests[UPLOAD]).unwrap()[0].fill(&mut key);
        sought.key("key of errors", &key);
        let (mut errors, mut grouped) = (Vec::new(), vec![0; GROUPS * MAIN]);
        for (r, (row, [group, quarter])) in rows.iter().zip(groups()).enumerate() {
            let error = row_errors(&ErrorKey(key), r, row.count, row.kind == RowKind::Seed).unwrap();
            let place = grouped[group * MAIN + quarter * OPENING..].iter_mut();
            place.zip(error.iter()).for_each(|(to, &x)| *to = x as i16);
            sought.integers("error", &error);
            row.primes.iter().for_each(|&p| sought.words("residues of errors", &residues(&error[..256], p)));
            errors.push(error);
        }
        sought.values("error", grouped.iter().map(|x| x.to_le_bytes()), 32);
        let matrix = Projection::new(&self.sid, &read(&self.run.common[PROJECT - 1], COIN));
        let tie = tie(&gamma, &secrets[A]);
        sought.wide("projection without its mask", &matrix.of_errors(&grouped));
        sought.wide("projection without its mask", &matrix.of_integers(&tie));
        sought.wide("tie", &tie);
        // These are the draws of the run, since they give its rows.
        let coin = std::array::from_fn(|k| self.opened[self.opened.len() - COIN + k].value());
        let seed = upload::seeds(&coin, P).1;
        let (formed, mut bytes) = (upload::rows(&secrets, &gamma, &seed, &errors), Vec::new());
        rows.iter().zip(&formed).for_each(|(row, c0)| write_row(&mut bytes, row, c0));
        assert!(self.run.messages[UPLOAD][i].starts_with(&bytes));
        let (mut s1, q) = (ring.from_integers(&secrets[S][..LEN_L]), graupel::fips::Q);
        sought.words("transform of the mask on s1", &s1);
        ring.scale(&mut s1, &ring.scaled(1, q));
        sought.words("transform of the mask on s1", &s1);
        ring.add(&mut s1, &ring.from_integers(&errors[0]));
        sought.words("payload of the row on s1", &s1);
        let without_s2 = [&secrets[S][..LEN_L], &[0; LEN_K]].concat();
        sought.words("product with A", &t_part(&upload::seeds(&coin, P).0, &without_s2));
        let bare_rows = rows.iter().zip(upload::rows(&secrets, &gamma, &seed, &[]));
        let locks = bare_rows.filter(|(row, _)| row.kind == RowKind::Lock);
        locks.for_each(|(_, c0)| sought.words("lock row with no error", &c0));
        let small = |kind| matches!(kind, RowKind::SigningKey | RowKind::Zero);
        for (row, error) in rows.iter().zip(&errors).filter(|(row, _)| small(row.kind)) {
            let c1 = ring.from_residues(&uniform_half(&seed, row));
            sought.words("product with the mask on ok", &ring.mul(&c1, &key_slots));
            sought.words("transform of an error", &ring.from_integers(error));
        }
        [secrets, vec![0; 2], bare].concat()
    }

    /// The points that an uploader deals and keeps, and the pads of those that travel.
    fn points(&self, sought: &mut Sought, keys: &[[u8; 32]], i: usize) {
        let (message, ring, mut sent) = (&self.run.messages[UPLOAD][i], Ring::new(), 0);
        let (mut numbers, mut points) = (Vec::new(), Vec::new());
        for to in 0..N {
            let stream =
                |label| point(label, &keys[to], &self.sid, i + 1, to + 1, &self.digests[UPLOAD], POINT);
            if streamed(i, to, T, N) {
                points.push(stream(label::POINT));
            } else if travels(i, to, T, N) {
                let bytes = &message[message.len() - POINT_BYTES * (N - T - sent)..][..POINT_BYTES];
                let (mut point, pad) = (sharing::read(bytes, POINT).unwrap(), stream(label::ENCRYPT));
                ring.subtract(&mut point, &pad);
                sought.words("pad on a point", &pad);
                points.push(point);
                sent += 1;
            }
            numbers.extend((to != i).then_some(to as u8 + 1));
        }
        points.iter().for_each(|point| sought.words("dealt point", point));
        sought.words("kept point", &ring.combine(&points, &weights_at(&numbers, i + 1)));
    }

    /// What a party stores, and the sum of its points.
    fn stored(&self, sought: &mut Sought, stored: &Admitted) {
        let (share, tags) = (&stored.share, stored.tags.encode());
        sought.words("share", share.share());
        sought.add("share", &sharing::write(share.share()), 7 * 128, 32);
        let others = share.pair_keys().chunks(32).filter(|key| *key != [0; 32]);
        others.for_each(|key| sought.key("stored pair key", key));
        sought.key("coin key", &share.coin_key()[..]);
        sought.key("hash of the record", &record(&sharing::write(share.share()), share.pair_keys()));
        sought.key("last tag", &tags[66..]);
        let opened = Vec::from_iter(self.opened[OK].iter().map(|x| x.centred()));
        let mut sum = share.share().to_vec();
        Ring::new().subtract(
            &mut sum,
            &Vec::from_iter((0..LIMBS).flat_map(|k| residues(&opened, PRIMES[k]).to_vec())),
        );
        sought.words("sum of points", &sum);
    }
}

fn secrets(run: &Run) -> Sought {
    let sid = Task::read(*b"graupel1", &run.task).unwrap().sid(&run.common[0]);
    let mut digests = vec![sid];
    for common in &run.common {
        digests.push(hash(labels::VIEW, &[digests.last().unwrap(), common]));
    }
    assert_eq!(digests[digests.len() - 1], run.stored[0].share.group().handle);
    let count = BARE_AT + BARE_GAMMA.end + COIN;
    let (public, mut sought) =
        (Public { run, sid, digests, opened: read(&run.common[MASK], count) }, Sought::default());
    let keys = public.pair_keys(&mut sought);
    let matrix = Projection::new(&sid, &read(&run.common[PROJECT - 1], COIN));
    for i in 0..N {
        let own = identity(SEEDS, i);
        [&own.kem_seed[..], &own.lasting[..], &fresh(i)].iter().for_each(|seed| sought.key("seed", seed));
        for name in [&b"early"[..], b"dither", b"check"] {
            let key = prf(&own.lasting[..], labels::COINS, &[&fresh(i), &sid, name]).bytes::<64>();
            sought.key("key of coins", &key);
        }
        let others = (0..N).filter(|&other| other != i);
        others.for_each(|other| sought.key("pair key", &keys[i][other]));
        let mut coins = Coins::new(&own.lasting[..], &fresh(i));
        coins.derive(&sid);
        let mut values = public.unpadded(&mut sought, &keys[i], i, MASK, count);
        if i < T {
            let integers = public.draws(&mut sought, i, &coins);
            values.iter_mut().zip(integers).for_each(|(value, x)| *value = *value + signed(x));
            public.points(&mut sought, &keys[i], i);
        }
        sought.shares("share of the long row", &values);
        sought.shares("shares without their pad", &values[count - COIN..]);
        // The first party adds public values to its shares of bare masks.
        if i > 0 {
            let lengths = public.unpadded(&mut sought, &keys[i], i, PROJECT, 2 * PROJECTION);
            let sums = public.unpadded(&mut sought, &keys[i], i, DIGIT_SUMS, DIGITS);
            let projected = less(&lengths, &values[BARE_AT + BARE_M2.start..]);
            let u = |k| values[BARE_AT + BARE_GAMMA.start + k] - rounded_weight(k) * values[A.start + k];
            let (m, u) = (&values[BARE_AT..BARE_AT + BARE_M.end], Vec::from_iter((0..GAMMA).map(u)));
            // Both rounds fit, so keys, digests and pads are those of the run.
            assert!(projected == [matrix.of_values(m), matrix.of_values(&u)].concat());
            sought.shares("share of u", &u);
            sought.shares("share without its mask", &projected);
            sought.shares("share without its mask", &less(&sums, &values[BARE_AT + BARE_N.start..]));
        }
        for round in [PROJECT - 1, DIGIT_SUMS - 1, LIST] {
            public.unpadded(&mut sought, &keys[i], i, round, COIN);
        }
        public.stored(&mut sought, &run.stored[i]);
    }
    sought.ready()
}

#[test]
fn no_thread_frees_a_run_of_a_secret() {
    let sought = SOUGHT.get_or_init(|| secrets(&run(false)));
    // The controls: each run is found at an odd place of a block of bytes, and on a thread of the pool.
    for (_, name, bytes) in sought.runs.iter().step_by(97) {
        let copy = [&[1, 2, 3][..], bytes].concat();
        assert!(watched(|| drop(black_box(copy))).1.contains(&sought.names[*name]));
    }
    let freed = watched(|| rayon::broadcast(|_| drop(black_box(sought.runs[0].2.clone())))).1;
    assert_eq!(freed, [sought.names[sought.runs[0].1]]);
    let second = run(true);
    assert_eq!(second.refused, [Abort::Echo.into(), graupel_keygen::Abort::Committee]);
    assert_eq!(second.found, []);
    assert_eq!(watched(|| drop(second.stored)).1, [""; 0]);
}
