//! A batch of preprocessing: m helpers run a program on packed shares through one untrusted coordinator, and
//! then the batch check. A helper passes only if every opened point fits, every relation holds, and every other
//! helper has confirmed by a MAC that it saw the same common data. A batch for signing reads no key share and no
//! message, while key generation runs its two programs here on points of the key.
//!
//! Rounds: (1) nonces; (2) dealings; (3) the program's rounds, in which each reply holds masked points of the
//! round's shows and each broadcast holds their lanes; (4) an echo with the check's dealings; (5) an echo that all
//! have taken them; (6) the first coin; (7) for each fold: its shows, an echo and its coin; (8) an echo on the last
//! coin; (9) the last opening; (10) the last echo.
use crate::check::{self, Fold, Log};
use crate::deal::{self, Own};
use crate::extension::F16;
use crate::field::{add, sub};
use crate::hash::{self, Digest};
use crate::pack::Geometry;
use crate::shows::{Fresh, Kind, Out, Program, Show, View, wipe_whole};
use crate::wire::{Abort, Reader, Writer, same};
use alloc::boxed::Box;
use alloc::vec::Vec;
use zeroize::Zeroize;

/// What a reply asks the coordinator to do.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tag {
    /// Forward all nonces to all.
    Nonce = 1,
    /// Forward to each helper what each other helper addressed to it.
    Route = 2,
    /// Read the lanes of each show over all points, and send them to all.
    Show = 3,
    /// Forward all lists to all.
    Open = 4,
}

/// The tag of a reply, read from its first byte.
pub fn tag_of(reply: &[u8]) -> Result<Tag, Abort> {
    if reply.is_empty() {
        return Err(Abort::Malformed);
    }
    match reply[0] {
        1 => Ok(Tag::Nonce),
        2 => Ok(Tag::Route),
        3 => Ok(Tag::Show),
        4 => Ok(Tag::Open),
        _ => Err(Abort::Malformed),
    }
}

/// Where a helper stands in its batch. A fold's number takes one byte, so that a step holds no unset word.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Step {
    /// Waits for the task.
    Start,
    /// Waits for all nonces.
    Deal,
    /// Waits for its dealings.
    First,
    /// Waits for the lanes of the program's last round.
    Run,
    /// Waits for the first echo and the check's dealings.
    Echo,
    /// Waits for the echo that every helper has taken the check's dealings, before any coin opens.
    Dealt,
    /// Waits for a coin: the first one (n = 0), or that of fold n - 1.
    Coin(u8),
    /// Waits for the lanes of fold n's shows.
    Folded(u8),
    /// Waits for the echo before fold n's coin.
    FoldEcho(u8),
    /// Waits for the echo after the last coin, before the last opening.
    Sealed,
    /// Waits for all points of the last opening.
    Final,
    /// Waits for the last echo.
    Last,
    /// Passed the check.
    Passed,
    /// Stopped.
    Failed,
}

/// The stage of the echo after the last coin. Fold echoes take stages 1 + f, the first echo 0, the last u32::MAX.
const SEALED_STAGE: u32 = u32::MAX - 1;
/// The stage of the echo after the check's dealings.
const DEALT_STAGE: u32 = u32::MAX - 2;

/// Phases of the dealing streams.
const FIRST_PHASE: u8 = 1;
const SECOND_PHASE: u8 = 2;

/// The most shows and random sharings of degree d that one batch may hold. The check's error grows with their
/// number, and the bound on it is printed for this many (about 2^-217 at h = 63 and M = 128).
pub const MOST_RELATIONS: usize = 1 << 24;

/// The most pairs that the shows of one batch may hold: 16^7, so that the check folds at most seven times.
pub const MOST_PAIRS: usize = 1 << 28;

/// Whether a program of this many fresh values and kept and opened shows fits the cap: its shows, and its random
/// sharings (fresh values and the masks of kept shows).
pub fn within_cap(fresh: usize, shows: [usize; 2]) -> bool {
    let [kept, opened] = shows;
    fresh + kept + kept + opened <= MOST_RELATIONS
}

/// Shared sharings that open a coin, so that its lanes hold at least 16 uniform values: as many as the coin itself
/// has coordinates, so that a guess of its input costs as much as a guess of the coin.
pub fn coin_sharings(k: usize) -> usize {
    16usize.div_ceil(k)
}

/// The check's counts for a log of this many pairs: random sharings (coins, masks of the folds' shows, the random
/// chunk and the mask of the degree test) and covers.
pub fn check_counts(k: usize, pairs: usize) -> (usize, usize) {
    let plan = check::schedule(pairs);
    let mut shown = 0;
    for f in 0..plan.len() {
        shown += if f + 1 == plan.len() { 2 * plan[f] } else { 2 * plan[f] - 2 };
    }
    let coins = (plan.len() + 1) * coin_sharings(k);
    (coins + 16 * shown + 32 + 16, 16 * shown)
}

/// What a helper receives by routing: a list of values and a MAC from each helper.
type Delivery = (Vec<Vec<u32>>, Vec<[u8; 32]>);

/// A helper's part in one batch.
pub struct Helper<P: Program> {
    id: usize,
    m: usize,
    shape: [usize; 3],
    keys: Vec<[u8; 32]>,
    kid: Digest,
    task: [u8; 32],
    nonce: Digest,
    step: Step,
    program: P,
    view: View,
    rid: Digest,
    dg: Digest,
    own: Own,
    fresh: Fresh,
    randoms: Vec<u32>,
    covers: Vec<u32>,
    at_random: usize,
    at_cover: usize,
    pending: Vec<Show>,
    pending_masks: Vec<u32>,
    log: Log,
    plan: Vec<usize>,
    u: Vec<F16>,
    v: Vec<F16>,
    // The claim and the random chunk live on the heap, so that a move of the helper does not copy them.
    z: Box<F16>,
    chunk: Box<[F16; 2]>,
    gamma: F16,
    last_coin: F16,
    h_masks: Vec<u32>,
    tested: Vec<u32>,
    sent: Vec<u32>,
}

impl<P: Program> Drop for Helper<P> {
    fn drop(&mut self) {
        self.forget();
    }
}

/// The MAC of an echo from helper i to helper j on a digest.
fn mac(key: &[u8; 32], rid: &Digest, (i, j): (usize, usize), stage: u32, dg: &Digest) -> [u8; 32] {
    let (a, b, s) = ((i as u32).to_le_bytes(), (j as u32).to_le_bytes(), stage.to_le_bytes());
    hash::short(b"gyre-helped/echo", &[key, rid, &a, &b, &s, dg])
}

/// Reads m lists of n values, one from each helper, as a broadcast holds them.
fn lists(r: &mut Reader, m: usize, n: usize) -> Result<Vec<Vec<u32>>, Abort> {
    let count = r.number(m)?;
    if count != m {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(m);
    let mut ok = true;
    for _ in 0..m {
        match r.values(n) {
            Ok(v) => out.push(v),
            Err(_) => ok = false,
        }
    }
    if ok { Ok(out) } else { Err(Abort::Malformed) }
}

impl<P: Program> Helper<P> {
    /// Helper id of a batch named task, under the key named kid, with pair keys keys[j] for each helper j; its own
    /// entry is a secret of its own (its private seed, or in key generation its run key with itself), which keys its
    /// nonce. The caller gives a fresh seed and the program, built on this helper's view.
    pub fn new(
        geo: &Geometry,
        id: usize,
        keys: Vec<[u8; 32]>,
        kid: Digest,
        task: [u8; 32],
        seed: &[u8; 32],
        program: P,
    ) -> Helper<P> {
        ct::wiped!(crate::STACK, {
            // A helper built on a number or keys that do not fit the geometry fails at its first round.
            let fits = id < geo.m && keys.len() == geo.m;
            let view = View::of(if fits { geo.to_points[id].clone() } else { Vec::new() });
            // The nonce hashes the helper's own secret key (its private seed, or in key generation its key with itself)
            // and its number beside the caller's seed, so that a stuck or repeated seed gives no nonce away and no two
            // helpers share one.
            let mut own = if fits { keys[id] } else { [0u8; 32] };
            let nonce = hash::digest(b"gyre-helped/nonce", &[&own, &(id as u32).to_le_bytes(), seed, &task]);
            own.zeroize();
            Helper {
                id,
                m: geo.m,
                shape: [geo.m, geo.h, geo.k],
                keys,
                kid,
                task,
                nonce,
                step: if fits { Step::Start } else { Step::Failed },
                program,
                view,
                rid: [0; 64],
                dg: [0; 64],
                own: Own::default(),
                fresh: Fresh::of(Vec::new()),
                randoms: Vec::new(),
                covers: Vec::new(),
                at_random: 0,
                at_cover: 0,
                pending: Vec::new(),
                pending_masks: Vec::new(),
                log: Log::default(),
                plan: Vec::new(),
                u: Vec::new(),
                v: Vec::new(),
                z: Box::new(F16::ZERO),
                chunk: Box::new([F16::ZERO; 2]),
                gamma: F16::ZERO,
                last_coin: F16::ZERO,
                h_masks: Vec::new(),
                tested: Vec::new(),
                sent: Vec::new(),
            }
        })
    }

    /// Erases the keys and every unopened point of the batch but the program's, which go when the helper
    /// drops. The points that it last opened stay. A pass, a refusal and a drop all end here.
    fn forget(&mut self) {
        self.keys.zeroize();
        self.own = Own::default();
        self.fresh = Fresh::of(Vec::new());
        self.pending = Vec::new();
        self.log = Log::default();
        self.randoms.zeroize();
        self.randoms = Vec::new();
        self.covers.zeroize();
        self.covers = Vec::new();
        self.pending_masks.zeroize();
        self.pending_masks = Vec::new();
        self.h_masks.zeroize();
        self.h_masks = Vec::new();
        self.tested.zeroize();
        self.tested = Vec::new();
        self.u.zeroize();
        self.u = Vec::new();
        self.v.zeroize();
        self.v = Vec::new();
        self.z.zeroize();
        self.chunk.zeroize();
    }

    /// Where the helper stands.
    pub fn step(&self) -> Step {
        self.step
    }

    /// The program, whose outputs may be used once the helper has passed.
    pub fn program(&self) -> Option<&P> {
        if self.step == Step::Passed { Some(&self.program) } else { None }
    }

    /// The program, to take its outputs once the helper has passed.
    pub fn program_mut(&mut self) -> Option<&mut P> {
        if self.step == Step::Passed { Some(&mut self.program) } else { None }
    }

    /// The shape of the geometry on which every round of the batch runs: helpers m, corrupt helpers h and lanes k.
    pub fn shape(&self) -> [usize; 3] {
        self.shape
    }

    /// The key under which the batch runs.
    pub fn kid(&self) -> Digest {
        self.kid
    }

    /// The batch's name, which hashes kid, the task and all nonces.
    pub fn rid(&self) -> Digest {
        self.rid
    }

    /// The digest of all common data that the helper saw.
    pub fn digest(&self) -> Digest {
        self.dg
    }

    /// One round: the coordinator's message in, this helper's reply out. Any refusal stops the batch, and so does a
    /// geometry of another shape than new was given. A message after the end is refused and changes nothing.
    pub fn round(&mut self, geo: &Geometry, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::STACK, {
            if self.step == Step::Passed {
                return Err(Abort::Step);
            }
            let result = self.dispatch(geo, incoming);
            if result.is_err() {
                self.step = Step::Failed;
            }
            if self.step == Step::Passed || self.step == Step::Failed {
                self.forget();
            }
            result
        })
    }

    fn dispatch(&mut self, geo: &Geometry, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        if self.step != Step::Failed && [geo.m, geo.h, geo.k] != self.shape {
            return Err(Abort::Rule);
        }
        match self.step {
            Step::Start => self.start(incoming),
            Step::Deal => self.deal(geo, incoming),
            Step::First => self.first(geo, incoming),
            Step::Run => self.run(geo, incoming),
            Step::Echo => self.echo(geo, incoming),
            Step::Dealt => self.dealt(geo, incoming),
            Step::Coin(0) => self.first_coin(geo, incoming),
            Step::Folded(f) => self.folded(geo, incoming, f as usize),
            Step::FoldEcho(f) => self.fold_echo(incoming, f as usize),
            Step::Coin(f) => self.fold_coin(geo, incoming, f as usize - 1),
            Step::Sealed => self.sealed(incoming),
            Step::Final => self.last_opening(geo, incoming),
            Step::Last => self.last_echo(incoming),
            Step::Passed | Step::Failed => Err(Abort::Step),
        }
    }

    fn start(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        // The task comes from the caller; the coordinator's bytes must name the same one.
        if !same(incoming, &self.task) {
            return Err(Abort::Rule);
        }
        self.step = Step::Deal;
        let mut w = Writer::new();
        w.bytes(&[Tag::Nonce as u8]);
        // The nonce leaves in this reply, so the copy that the helper keeps is public.
        ct::open_slice(&self.nonce);
        w.bytes(&self.nonce);
        Ok(w.finish())
    }

    fn deal(&mut self, geo: &Geometry, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut r = Reader::new(incoming);
        let nonces = r.bytes(64 * self.m)?;
        r.end()?;
        if !same(&nonces[64 * self.id..64 * self.id + 64], &self.nonce) {
            return Err(Abort::Rule);
        }
        self.rid = hash::digest(b"gyre-helped/batch", &[&self.kid, &self.task, nonces]);
        self.dg = self.rid;
        let [kept, opened] = self.program.shows();
        let (randoms, covers) = (self.program.fresh() + kept, kept + opened);
        if !within_cap(self.program.fresh(), [kept, opened]) {
            return Err(Abort::Rule);
        }
        let (dr, dc) = (deal::dealings(geo, randoms), deal::dealings(geo, covers));
        let (out, own) = deal::deal(geo, self.id, &self.keys, &self.rid, FIRST_PHASE, dr, dc);
        self.own = own;
        self.step = Step::First;
        Ok(route(&out, &alloc::vec![[0u8; 32]; self.m]))
    }

    /// Reads a delivery of routed lists and MACs: from each helper i, n(i) values and a MAC.
    fn delivery(&self, incoming: &[u8], counts: &[usize]) -> Result<Delivery, Abort> {
        let mut r = Reader::new(incoming);
        let (mut values, mut macs) = (Vec::with_capacity(self.m), Vec::with_capacity(self.m));
        let mut ok = true;
        for i in 0..self.m {
            match r.values(counts[i]) {
                Ok(v) => values.push(v),
                Err(_) => ok = false,
            }
            match r.short() {
                Ok(d) => macs.push(d),
                Err(_) => ok = false,
            }
        }
        if !ok {
            return Err(Abort::Malformed);
        }
        r.end()?;
        Ok((values, macs))
    }

    fn first(&mut self, geo: &Geometry, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let [kept, opened] = self.program.shows();
        let fresh = self.program.fresh();
        let (n_random, n_cover) = (fresh + kept, kept + opened);
        let (dr, dc) = (deal::dealings(geo, n_random), deal::dealings(geo, n_cover));
        let mut counts = Vec::with_capacity(self.m);
        for i in 0..self.m {
            counts.push(deal::sent(geo, i, self.id, dr, dc));
        }
        let (values, _) = self.delivery(incoming, &counts)?;
        let own = core::mem::take(&mut self.own);
        let (randoms, covers) = deal::receive(
            geo,
            self.id,
            &self.keys,
            &self.rid,
            FIRST_PHASE,
            &values,
            &own,
            (n_random, n_cover),
        );
        self.fresh = Fresh::of(randoms[..fresh].to_vec());
        self.tested = randoms.clone();
        self.randoms = randoms;
        self.covers = covers;
        self.at_random = fresh;
        self.at_cover = 0;
        self.step = Step::Run;
        self.ask(geo)
    }

    /// Asks the program for its next round, and sends the shows under masks; once it is done, starts the check.
    fn ask(&mut self, geo: &Geometry) -> Result<Vec<u8>, Abort> {
        let shows = self.program.ask(&mut self.fresh);
        // A program that took fresh values past what it declared read zeros, which are public: nothing it shows
        // may leave.
        if self.fresh.taken() > self.program.fresh() {
            return Err(Abort::Rule);
        }
        if shows.is_empty() {
            return self.begin_check(geo);
        }
        let mut kept = 0;
        for t in 0..shows.len() {
            if shows[t].kind == Kind::Keep {
                kept += 1;
            }
        }
        if self.at_cover + shows.len() > self.covers.len() || self.at_random + kept > self.randoms.len() {
            return Err(Abort::Rule);
        }
        let mut values = Vec::with_capacity(shows.len());
        let mut masks = Vec::with_capacity(shows.len());
        for t in 0..shows.len() {
            let cover = self.take_cover();
            let mask = if shows[t].kind == Kind::Keep { self.take_random() } else { 0 };
            values.push(sub(sub(shows[t].value(), mask), cover));
            masks.push(mask);
        }
        self.pending = shows;
        self.pending_masks.zeroize();
        self.pending_masks = masks;
        Ok(shown(&values))
    }

    /// The next random sharing; the caller has tested that one is left.
    fn take_random(&mut self) -> u32 {
        self.at_random += 1;
        self.randoms[self.at_random - 1]
    }

    /// The next cover; the caller has tested that one is left.
    fn take_cover(&mut self) -> u32 {
        self.at_cover += 1;
        self.covers[self.at_cover - 1]
    }

    /// n random sharings, or a refusal if fewer are left.
    fn take_randoms(&mut self, n: usize) -> Result<Vec<u32>, Abort> {
        if self.at_random + n > self.randoms.len() {
            return Err(Abort::Rule);
        }
        let out = self.randoms[self.at_random..self.at_random + n].to_vec();
        self.at_random += n;
        Ok(out)
    }

    /// Folds the broadcast bytes into the digest of common data.
    fn absorb(&mut self, incoming: &[u8]) {
        self.dg = hash::digest(b"gyre-helped/common", &[&self.dg, incoming]);
    }

    fn run(&mut self, geo: &Geometry, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let k = geo.k;
        let mut r = Reader::new(incoming);
        let lanes = r.values(k * self.pending.len())?;
        r.end()?;
        self.absorb(incoming);
        self.log.reserve(&self.pending);
        let mut outs = Vec::with_capacity(self.pending.len());
        for t in 0..self.pending.len() {
            let l = &lanes[k * t..k * t + k];
            let at = self.view.at(l);
            let out = if self.pending[t].kind == Kind::Keep {
                Out::Kept(add(self.pending_masks[t], at))
            } else {
                Out::Opened(l.to_vec(), at)
            };
            self.log.record(&self.pending[t], out.point());
            outs.push(out);
        }
        self.pending = Vec::new();
        self.pending_masks.zeroize();
        self.pending_masks = Vec::new();
        self.program.take(&outs);
        wipe_whole(&mut outs);
        self.ask(geo)
    }

    /// The echo after the program, with the check's dealings.
    fn begin_check(&mut self, geo: &Geometry) -> Result<Vec<u8>, Abort> {
        // At most 16^7 pairs, so that the check folds at most six times by 16 and then once more.
        if self.log.pairs() > MOST_PAIRS {
            return Err(Abort::Rule);
        }
        self.plan = check::schedule(self.log.pairs());
        let (n_random, n_cover) = check_counts(geo.k, self.log.pairs());
        let (dr, dc) = (deal::dealings(geo, n_random), deal::dealings(geo, n_cover));
        let (out, own) = deal::deal(geo, self.id, &self.keys, &self.rid, SECOND_PHASE, dr, dc);
        self.own = own;
        self.step = Step::Echo;
        Ok(route(&out, &self.macs(0)))
    }

    /// This helper's MACs to each other helper on its digest.
    fn macs(&self, stage: u32) -> Vec<[u8; 32]> {
        let mut out = Vec::with_capacity(self.m);
        for j in 0..self.m {
            out.push(if j == self.id {
                [0u8; 32]
            } else {
                mac(&self.keys[j], &self.rid, (self.id, j), stage, &self.dg)
            });
        }
        out
    }

    /// Tests each other helper's MAC on this helper's own digest.
    fn test_macs(&self, macs: &[[u8; 32]], stage: u32) -> Result<(), Abort> {
        let mut ok = true;
        for i in 0..self.m {
            if i != self.id && !same(&macs[i], &mac(&self.keys[i], &self.rid, (i, self.id), stage, &self.dg))
            {
                ok = false;
            }
        }
        if ok { Ok(()) } else { Err(Abort::Echo) }
    }

    fn echo(&mut self, geo: &Geometry, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let (n_random, n_cover) = check_counts(geo.k, self.log.pairs());
        let (dr, dc) = (deal::dealings(geo, n_random), deal::dealings(geo, n_cover));
        let mut counts = Vec::with_capacity(self.m);
        for i in 0..self.m {
            counts.push(deal::sent(geo, i, self.id, dr, dc));
        }
        let (values, macs) = self.delivery(incoming, &counts)?;
        self.test_macs(&macs, 0)?;
        let own = core::mem::take(&mut self.own);
        let (randoms, covers) = deal::receive(
            geo,
            self.id,
            &self.keys,
            &self.rid,
            SECOND_PHASE,
            &values,
            &own,
            (n_random, n_cover),
        );
        self.randoms.zeroize();
        self.randoms = randoms;
        self.covers.zeroize();
        self.covers = covers;
        self.at_random = 0;
        self.at_cover = 0;
        // No coin opens before every helper has taken the check's dealings: else a rushing coordinator could show
        // a corrupt dealer some honest points of a coin before that dealer's last values leave.
        self.step = Step::Dealt;
        Ok(route(&alloc::vec![Vec::new(); self.m], &self.macs(DEALT_STAGE)))
    }

    fn dealt(&mut self, geo: &Geometry, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let counts = alloc::vec![0usize; self.m];
        let (_, macs) = self.delivery(incoming, &counts)?;
        self.test_macs(&macs, DEALT_STAGE)?;
        self.step = Step::Coin(0);
        self.coin_points(geo.k)
    }

    /// This helper's points of the sharings that open the next coin.
    fn coin_points(&mut self, k: usize) -> Result<Vec<u8>, Abort> {
        self.sent = self.take_randoms(coin_sharings(k))?;
        Ok(opened(&self.sent))
    }

    /// Reads the opened sharings of a coin, tests that each fits degree d, and draws the coin from their lanes.
    fn read_coin(&mut self, geo: &Geometry, incoming: &[u8], index: u32) -> Result<F16, Abort> {
        let n = coin_sharings(geo.k);
        let mut r = Reader::new(incoming);
        let all = lists(&mut r, self.m, n)?;
        r.end()?;
        // The broadcast must hold this helper's own points as it sent them: then, once an echo has shown that all
        // honest helpers saw one broadcast, every honest point in it is true, and they fix each polynomial.
        if all[self.id] != self.sent {
            return Err(Abort::Echo);
        }
        let (lanes, fits) = opened_lanes(geo, &all, n);
        if !fits {
            return Err(Abort::Fit);
        }
        self.absorb(incoming);
        let mut s =
            hash::stream(b"gyre-helped/coin", &[&self.dg, &index.to_le_bytes(), &hash::bytes_of(&lanes)]);
        let mut coin = [0u32; 16];
        for i in 0..16 {
            coin[i] = hash::uniform(&mut s);
        }
        Ok(crate::extension::Ext(coin))
    }

    fn first_coin(&mut self, geo: &Geometry, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let gamma = self.read_coin(geo, incoming, 0)?;
        self.gamma = gamma;
        *self.z = check::first_total(&self.log, gamma);
        // A log short enough for one masked fold is folded from a held vector; a longer one is read as it goes.
        if self.plan.len() == 1 {
            self.u = check::first_left(&self.log, gamma);
            let right = check::first_right(&self.log);
            let mut v = Vec::with_capacity(right.len());
            for i in 0..right.len() {
                v.push(F16::of(right[i]));
            }
            self.v = v;
        }
        self.fold_shows(0)
    }

    /// The length of the vectors that fold f cuts.
    fn length(&self, f: usize) -> usize {
        if f == 0 { self.log.pairs() } else { self.u.len() }
    }

    /// The masked points of fold f's inner products, as kept shows of their 16 components.
    fn fold_shows(&mut self, f: usize) -> Result<Vec<u8>, Abort> {
        let masked = f + 1 == self.plan.len();
        let fold = Fold::new(self.plan[f], self.length(f), masked);
        if masked {
            let mut a = self.take_randoms(32)?;
            *self.chunk = [F16::at(&a, 0), F16::at(&a, 16)];
            a.zeroize();
        }
        // Both sides of the fold that ends the check take a random chunk, so that neither opens bare.
        let mut h = if f == 0 && !masked {
            check::first_products(&fold, &self.log, self.gamma)
        } else {
            check::products(&fold, &self.u, &self.v, (self.chunk[0], self.chunk[1]))
        };
        if self.at_random + 16 * h.len() > self.randoms.len()
            || self.at_cover + 16 * h.len() > self.covers.len()
        {
            h.zeroize();
            return Err(Abort::Rule);
        }
        let mut values = Vec::with_capacity(16 * h.len());
        self.h_masks.zeroize();
        self.h_masks = Vec::with_capacity(16 * h.len());
        for i in 0..h.len() {
            for c in 0..16 {
                let (mask, cover) = (self.take_random(), self.take_cover());
                self.h_masks.push(mask);
                values.push(sub(sub(h[i].0[c], mask), cover));
            }
        }
        h.zeroize();
        self.step = Step::Folded(f as u8);
        Ok(shown(&values))
    }

    fn folded(&mut self, geo: &Geometry, incoming: &[u8], f: usize) -> Result<Vec<u8>, Abort> {
        let k = geo.k;
        let count = self.h_masks.len();
        let mut r = Reader::new(incoming);
        let lanes = r.values(k * count)?;
        r.end()?;
        self.absorb(incoming);
        let mut kept = Vec::with_capacity(count);
        for t in 0..count {
            kept.push(add(self.h_masks[t], self.view.at(&lanes[k * t..k * t + k])));
        }
        self.h_masks.zeroize();
        self.h_masks = kept;
        self.step = Step::FoldEcho(f as u8);
        Ok(route(&alloc::vec![Vec::new(); self.m], &self.macs(1 + f as u32)))
    }

    fn fold_echo(&mut self, incoming: &[u8], f: usize) -> Result<Vec<u8>, Abort> {
        let counts = alloc::vec![0usize; self.m];
        let (_, macs) = self.delivery(incoming, &counts)?;
        self.test_macs(&macs, 1 + f as u32)?;
        self.step = Step::Coin(f as u8 + 1);
        self.coin_points(self.view.lanes())
    }

    fn fold_coin(&mut self, geo: &Geometry, incoming: &[u8], f: usize) -> Result<Vec<u8>, Abort> {
        let r = self.read_coin(geo, incoming, 1 + f as u32)?;
        let masked = f + 1 == self.plan.len();
        let fold = Fold::new(self.plan[f], self.length(f), masked);
        if check::on_node(&fold, r) {
            return Err(Abort::Coin);
        }
        let mut kept = Vec::with_capacity(self.h_masks.len() / 16);
        for i in 0..self.h_masks.len() / 16 {
            kept.push(crate::extension::Ext::at(&self.h_masks, 16 * i));
        }
        *self.z = check::claim_at_coin(&fold, &kept, *self.z, r);
        kept.zeroize();
        let lambda = check::lagrange_at(&fold_base(&fold), r);
        let u = if f == 0 && !masked {
            check::first_at_coin(&fold, &self.log, self.gamma, &lambda)
        } else {
            check::at_coin(&fold, &self.u, &lambda, self.chunk[0])
        };
        let v = if f == 0 && !masked {
            check::at_coin(&fold, check::first_right(&self.log), &lambda, 0u32)
        } else {
            check::at_coin(&fold, &self.v, &lambda, self.chunk[1])
        };
        self.u.zeroize();
        self.u = u;
        self.v.zeroize();
        self.v = v;
        if !masked {
            return self.fold_shows(f + 1);
        }
        // The last opening waits for an echo on the last coin: without it, a coordinator could give each helper a
        // list of its own for that coin, so that each opens f, g and h at a point of its own, and the random chunk
        // masks only one of them.
        self.last_coin = r;
        self.step = Step::Sealed;
        Ok(route(&alloc::vec![Vec::new(); self.m], &self.macs(SEALED_STAGE)))
    }

    /// The last opening: f(r), g(r), h(r), and a test of degree d on every random sharing of the batch (a program
    /// may pass a fresh value on without any show, so the fits of f, g and h alone do not cover all of them).
    fn last_points(&mut self, r: F16) -> Result<Vec<u8>, Abort> {
        let mut s = hash::stream(b"gyre-helped/degree", &[&self.dg, &hash::bytes_of(&r.0)]);
        let mut gamma = [0u32; 16];
        for i in 0..16 {
            gamma[i] = hash::uniform(&mut s);
        }
        let gamma = crate::extension::Ext(gamma);
        let mut mask = self.take_randoms(16)?;
        let mut sum = F16::at(&mask, 0);
        mask.zeroize();
        let mut power = gamma;
        for i in 0..self.tested.len() {
            sum = sum.plus(power.scale(self.tested[i]));
            power = power.times(gamma);
        }
        let mut points = Vec::with_capacity(64);
        points.extend_from_slice(&self.u[0].0);
        points.extend_from_slice(&self.v[0].0);
        points.extend_from_slice(&self.z.0);
        points.extend_from_slice(&sum.0);
        self.step = Step::Final;
        self.sent = points;
        Ok(opened(&self.sent))
    }

    fn sealed(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let counts = alloc::vec![0usize; self.m];
        let (_, macs) = self.delivery(incoming, &counts)?;
        self.test_macs(&macs, SEALED_STAGE)?;
        let r = self.last_coin;
        self.last_points(r)
    }

    fn last_opening(&mut self, geo: &Geometry, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut r = Reader::new(incoming);
        let all = lists(&mut r, self.m, 64)?;
        r.end()?;
        // As for a coin: the broadcast must hold this helper's own points as it sent them.
        if all[self.id] != self.sent {
            return Err(Abort::Echo);
        }
        let (lanes, fits) = opened_lanes(geo, &all, 64);
        if !fits {
            return Err(Abort::Fit);
        }
        let mut holds = true;
        for s in 0..geo.k {
            // Lane s of coordinate c stands at lanes[c k + s].
            let mut row = [0u32; 48];
            for c in 0..48 {
                row[c] = lanes[c * geo.k + s];
            }
            let (f, g, h) = (
                crate::extension::Ext::<16>::at(&row, 0),
                crate::extension::Ext::<16>::at(&row, 16),
                crate::extension::Ext::<16>::at(&row, 32),
            );
            if f.times(g) != h {
                holds = false;
            }
        }
        if !holds {
            return Err(Abort::Check);
        }
        self.absorb(incoming);
        self.step = Step::Last;
        Ok(route(&alloc::vec![Vec::new(); self.m], &self.macs(u32::MAX)))
    }

    fn last_echo(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let counts = alloc::vec![0usize; self.m];
        let (_, macs) = self.delivery(incoming, &counts)?;
        self.test_macs(&macs, u32::MAX)?;
        self.step = Step::Passed;
        Ok(Vec::new())
    }
}

/// The lanes of n opened sharings, coordinate by coordinate (lane s of coordinate c at c k + s), and whether
/// every coordinate fits degree d.
fn opened_lanes(geo: &Geometry, all: &[Vec<u32>], n: usize) -> (Vec<u32>, bool) {
    let mut lanes = Vec::with_capacity(n * geo.k);
    let mut column = alloc::vec![0u32; geo.m];
    let mut fits = true;
    for c in 0..n {
        for j in 0..geo.m {
            column[j] = all[j][c];
        }
        if !geo.fits(&column, geo.d) {
            fits = false;
        }
        lanes.extend_from_slice(&geo.lanes(&column));
    }
    (lanes, fits)
}

/// The first base node: 0 holds the mask of a masked fold.
fn first_node(masked: bool) -> usize {
    if masked { 0 } else { 1 }
}

/// The base nodes of a fold.
fn fold_base(fold: &Fold) -> Vec<u32> {
    let first = first_node(fold.masked);
    let mut out = Vec::new();
    for c in first..fold.chunks + 1 {
        out.push(c as u32);
    }
    out
}

/// A reply that routes a list and a MAC to each helper. What a reply holds leaves the helper, so it is public.
fn route(values: &[Vec<u32>], macs: &[[u8; 32]]) -> Vec<u8> {
    let mut w = Writer::new();
    w.bytes(&[Tag::Route as u8]);
    w.number(values.len());
    ct::open_slice(macs);
    for j in 0..values.len() {
        ct::open_slice(&values[j]);
        w.values(&values[j]);
        w.bytes(&macs[j]);
    }
    w.finish()
}

/// A reply of masked points of shows.
fn shown(values: &[u32]) -> Vec<u8> {
    let mut w = Writer::new();
    w.bytes(&[Tag::Show as u8]);
    ct::open_slice(values);
    w.values(values);
    w.finish()
}

/// A reply of points to open.
fn opened(values: &[u32]) -> Vec<u8> {
    let mut w = Writer::new();
    w.bytes(&[Tag::Open as u8]);
    ct::open_slice(values);
    w.values(values);
    w.finish()
}

/// What the coordinator sends next.
pub enum Relay {
    /// One message for all helpers.
    All(Vec<u8>),
    /// One message for each helper.
    Each(Vec<Vec<u8>>),
}

/// The coordinator's step: from all m replies of a round, the next message. It needs no state: each reply says
/// what to do, and all must say the same.
pub fn relay(geo: &Geometry, replies: &[Vec<u8>]) -> Result<Relay, Abort> {
    let m = geo.m;
    if replies.len() != m {
        return Err(Abort::Malformed);
    }
    let tag = tag_of(&replies[0])?;
    let mut same = true;
    for i in 0..m {
        let agrees = match tag_of(&replies[i]) {
            Ok(t) => t == tag,
            Err(_) => false,
        };
        if !agrees {
            same = false;
        }
    }
    if !same {
        return Err(Abort::Malformed);
    }
    match tag {
        Tag::Nonce => relay_nonces(m, replies),
        Tag::Route => relay_route(m, replies),
        Tag::Show => relay_show(geo, replies),
        Tag::Open => relay_open(m, replies),
    }
}

fn relay_nonces(m: usize, replies: &[Vec<u8>]) -> Result<Relay, Abort> {
    let mut out = Vec::with_capacity(64 * m);
    let mut ok = true;
    for i in 0..m {
        if replies[i].len() == 65 {
            out.extend_from_slice(&replies[i][1..]);
        } else {
            ok = false;
        }
    }
    if ok { Ok(Relay::All(out)) } else { Err(Abort::Malformed) }
}

fn relay_route(m: usize, replies: &[Vec<u8>]) -> Result<Relay, Abort> {
    let mut parts: Vec<Vec<Part>> = Vec::with_capacity(m);
    let mut ok = true;
    for i in 0..m {
        match routed(&replies[i][1..], m) {
            Ok(row) => parts.push(row),
            Err(_) => ok = false,
        }
    }
    if !ok {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(m);
    for j in 0..m {
        let mut w = Writer::new();
        for i in 0..m {
            w.values(&parts[i][j].0);
            w.bytes(&parts[i][j].1);
        }
        out.push(w.finish());
    }
    Ok(Relay::Each(out))
}

/// A list and a MAC for one receiver.
type Part = (Vec<u32>, [u8; 32]);

/// Reads a routed reply: for each of m helpers a list and a MAC.
fn routed(bytes: &[u8], m: usize) -> Result<Vec<Part>, Abort> {
    let mut r = Reader::new(bytes);
    let count = r.number(m)?;
    if count != m {
        return Err(Abort::Malformed);
    }
    let mut row = Vec::with_capacity(m);
    let mut ok = true;
    for _ in 0..m {
        match (r.list(1 << 26), r.short()) {
            (Ok(v), Ok(d)) => row.push((v, d)),
            _ => ok = false,
        }
    }
    if !ok {
        return Err(Abort::Malformed);
    }
    r.end()?;
    Ok(row)
}

/// Reads one list from each reply, all of one length.
fn same_lists(replies: &[Vec<u8>], limit: usize) -> Result<Vec<Vec<u32>>, Abort> {
    let mut all = Vec::with_capacity(replies.len());
    let mut ok = true;
    for i in 0..replies.len() {
        let mut r = Reader::new(&replies[i][1..]);
        match r.list(limit) {
            Ok(v) => {
                if r.end().is_err() || (i > 0 && v.len() != all_len(&all)) {
                    ok = false;
                }
                all.push(v);
            }
            Err(_) => ok = false,
        }
    }
    if ok { Ok(all) } else { Err(Abort::Malformed) }
}

/// The length of the first list, or 0.
fn all_len(all: &[Vec<u32>]) -> usize {
    if all.is_empty() { 0 } else { all[0].len() }
}

fn relay_show(geo: &Geometry, replies: &[Vec<u8>]) -> Result<Relay, Abort> {
    let m = geo.m;
    let all = same_lists(replies, 1 << 26)?;
    let n = all[0].len();
    let mut lanes = Vec::with_capacity(n * geo.k);
    let mut column = alloc::vec![0u32; m];
    for t in 0..n {
        for i in 0..m {
            column[i] = all[i][t];
        }
        lanes.extend_from_slice(&geo.lanes(&column));
    }
    let mut w = Writer::new();
    w.values(&lanes);
    Ok(Relay::All(w.finish()))
}

fn relay_open(m: usize, replies: &[Vec<u8>]) -> Result<Relay, Abort> {
    let all = same_lists(replies, 1 << 20)?;
    let mut w = Writer::new();
    w.number(m);
    for i in 0..m {
        w.values(&all[i]);
    }
    Ok(Relay::All(w.finish()))
}

#[cfg(feature = "testing")]
impl<P: Program> Helper<P> {
    /// Lets a corrupt helper of a test pick its nonce.
    pub fn pick_nonce(&mut self, nonce: Digest) {
        self.nonce = nonce;
    }
}
