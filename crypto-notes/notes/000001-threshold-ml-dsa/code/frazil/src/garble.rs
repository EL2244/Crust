//! Two rounds: tables, rows and bundles, the terms of a body, and the coordinator's walk.
use crate::Abort;
use crate::items::Attempt;
use crate::items::LABEL;
use crate::items::Made;
use crate::key::Group;
use crate::key::Share;
use crate::profile::Profile;
use crate::rule;
use crate::small::Modulus;
use crate::small::PACKED;
use crate::sources;
use crate::sources::Expanded;
use crate::sources::Want;
use mldsa::Stream;
use seed_engine::Set;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::program::members;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The moduli and the public maps of the walk.
pub struct Walk {
    /// M_0.
    pub whole: Modulus,
    /// Its primes, each with the values of a vector and the inverse of M_0 / p.
    pub primes: Vec<(Modulus, usize, u64)>,
    /// p', with the values of a vector.
    pub last: (Modulus, usize),
    /// The arc of each d'.
    pub arcs: Vec<usize>,
    /// For each d' the number of its row among those that are sent, or None for the first row of an arc.
    rows: Vec<Option<usize>>,
    cells: usize,
}

/// The arc of d.
fn arc(p: &Profile, d: usize) -> usize {
    let (g, last) = (p.cells() as u128, p.last as u128);
    ((g * (((2 * d as u128 + 5) << 40) + 2 * last * p.level as u128)).div_ceil(last << 41) % g) as usize
}

/// The number of the next row that is sent, unless the row is the first of its arc.
fn numbered(seen: bool, sent: usize) -> Option<usize> {
    if seen { Some(sent) } else { None }
}

/// The arc of each d under last, and the number of its row.
fn arcs(p: &Profile, last: usize) -> (Vec<usize>, Vec<Option<usize>>) {
    let (mut arcs, mut rows, mut seen, mut sent) = (Vec::new(), Vec::new(), vec![false; p.cells()], 0);
    for d in 0..last {
        let at = arc(p, d);
        arcs.push(at);
        rows.push(numbered(seen[at], sent));
        sent += seen[at] as usize;
        seen[at] = true;
    }
    (arcs, rows)
}

impl Walk {
    /// For a profile in two rounds.
    pub fn new(p: &Profile) -> Walk {
        let (whole, last, all) = (Modulus::new(p.modulus()), Modulus::new(p.last as u64), p.primes());
        let (mut primes, (arcs, rows)) = (Vec::new(), arcs(p, p.last as usize));
        for t in 0..5 {
            let m = Modulus::new(all[t] as u64);
            primes.push((m, m.count(), m.inverse(whole.m / m.m)));
        }
        Walk { whole, primes, last: (last, last.count()), arcs, rows, cells: p.cells() }
    }

    /// a_p(x) for prime number t and a public x under it.
    pub fn share(&self, t: usize, x: u64) -> u64 {
        let (p, _, over) = self.primes[t];
        (2 * self.last.0.m * (x * over % p.m) + p.m) / (2 * p.m) % self.last.0.m
    }

    /// d'(v) for a public v.
    pub fn end(&self, v: u64) -> usize {
        let mut sum = 0;
        for t in 0..5 {
            sum += self.share(t, v % self.primes[t].0.m);
        }
        (sum % self.last.0.m) as usize
    }

    /// The place of row x >= 1 of the table for prime number t. The last table starts at t = 5 and x = 1.
    fn row(&self, t: usize, x: usize) -> usize {
        let mut before = 0;
        for i in 0..t {
            before += self.primes[i].0.m as usize - 1;
        }
        PACKED * (before + x - 1)
    }
}

/// Bytes of the tables of a garbler.
fn table_bytes(p: &Profile) -> usize {
    let (all, mut rows) = (p.primes(), 0);
    for t in 0..5 {
        rows += all[t] as usize - 1;
    }
    PACKED * rows + 32 * (p.last as usize - p.cells())
}

/// Bytes of its tables and bundles.
fn garbled_bytes(p: &Profile) -> usize {
    table_bytes(p) + 64 * (p.n - 1)
}

fn row_bytes(p: &Profile) -> usize {
    32 * p.cells() * (p.late() + 1)
}

/// Bytes of the part of Commit that holder j sends for an attempt under this turn.
pub fn sent_bytes(p: &Profile, turn: usize, attempt: usize, j: usize) -> usize {
    let (garbles, sends) = ((p.garblers(turn, attempt) >> j) & 1, (p.row_panel(turn, attempt) >> j) & 1);
    garbles as usize * garbled_bytes(p) + sends as usize * row_bytes(p)
}

fn xor(x: &mut [u8], y: &[u8]) {
    for i in 0..x.len() {
        x[i] ^= y[i];
    }
}

fn add(m: &Modulus, x: &mut [u64], y: &[u64]) {
    for i in 0..x.len() {
        x[i] = m.add(x[i], y[i]);
    }
}

fn sub(m: &Modulus, x: &mut [u64], y: &[u64]) {
    for i in 0..x.len() {
        x[i] = m.sub(x[i], y[i]);
    }
}

/// Adds a cover toward all garblers.
fn add_cover(row: &mut [u8], cover: &[u8], rank: usize, without: u64) {
    for i in 0..if rule::holds(without, rule::COVERS) { row.len() } else { 0 } {
        if i / 32 == rank || rule::holds(without, rule::OTHER_COVERS) {
            row[i] ^= cover[i];
        }
    }
}

/// What each hash on an attempt names.
pub struct Name {
    /// The name of the key.
    pub kid: Digest,
    /// The last digest of the batch.
    pub batch: Digest,
    /// The index.
    pub index: usize,
}

impl Name {
    fn oracle(&self, label: &str, numbers: [usize; 3], secret: &[u8]) -> Stream {
        let tail = [self.index as u8, numbers[0] as u8, numbers[1] as u8, numbers[2] as u8];
        hash::oracle(label, &[&self.kid, &self.batch, &tail, secret])
    }

    /// The cover of row x of the table of garbler g for prime number t, from its label.
    fn first(&self, walk: &Walk, (g, t, x): (usize, usize, usize), label: &[u64], out: &mut [u64]) {
        let mut packed = walk.primes[t].0.pack(label);
        walk.last.0.draw(&mut self.oracle("frazil/first", [g, t, x], &packed), out);
        packed.zeroize();
    }

    /// The cover of row d of its last table.
    fn last(&self, walk: &Walk, g: usize, d: usize, label: &[u64]) -> Key {
        let (mut packed, mut out) = (walk.last.0.pack(label), [0; 32]);
        self.oracle("frazil/last", [g, d, 0], &packed).squeeze(&mut out);
        packed.zeroize();
        out
    }

    /// Adds the covers of garbler number rank on row j, toward all garblers.
    fn cover(&self, (all, rank): (&[usize], usize), j: usize, key: &Key, without: u64, row: &mut [u8]) {
        let mut cover = Zeroizing::new(vec![0; row.len()]);
        self.oracle("frazil/cover", [all[rank], j, 0], key).squeeze(&mut cover);
        add_cover(row, &cover, rank, without);
    }

    /// rho^b of garbler g for holder l, under their layer key.
    fn part(&self, key: &Key, g: usize, l: usize, b: usize) -> Key {
        hash::short(
            key,
            "frazil/part",
            &[&self.kid, &self.batch, &[self.index as u8, g as u8, l as u8, b as u8]],
        )
    }

    /// Adds the stream of a bundle.
    fn wrap(&self, g: usize, b: usize, seed: &[u8], bundle: &mut [u8]) {
        let mut pad = Zeroizing::new(vec![0; bundle.len()]);
        self.oracle("frazil/bundle", [g, b, 0], seed).squeeze(&mut pad);
        xor(bundle, &pad);
    }

    /// k^b of holder l, from the parts of all garblers.
    fn key(&self, l: usize, b: usize, parts: &[u8]) -> Digest {
        let mut out = [0; 64];
        self.oracle("frazil/key", [l, b, 0], parts).squeeze(&mut out);
        out
    }
}

/// The first values of a vector, modulo a prime.
fn reduce(p: &Modulus, x: &[u32], out: &mut [u64]) {
    for i in 0..out.len() {
        out[i] = p.reduce(x[i] as u64);
    }
}

/// Adds a delta to a row.
fn add_times(last: &Modulus, row: &mut [u64], a: u64, delta: &[u64]) {
    for i in 0..row.len() {
        row[i] = last.add(row[i], a.wrapping_mul(delta[i]));
    }
}

/// Appends the rows from 1 on, from the label of row 0 and its step.
fn first_rows(
    (walk, name): (&Walk, &Name),
    (g, t): (usize, usize),
    (by, delta, zero): (&[u64], &[u64], &[u64]),
    label: &mut [u64],
    row: &mut [u64],
    out: &mut Vec<u8>,
) {
    let (p, last) = (walk.primes[t].0, walk.last.0);
    for x in 1..p.m as usize {
        add(&p, label, by);
        name.first(walk, (g, t, x), label, row);
        add_times(&last, row, walk.share(t, x as u64), delta);
        sub(&last, row, zero);
        out.extend_from_slice(&last.pack(row));
    }
}

/// Appends the table of garbler g for prime number t, and takes the cover of its row 0 from sum.
fn first_table(
    (walk, name): (&Walk, &Name),
    (g, t): (usize, usize),
    (own, step): (&[u32], &[u32]),
    delta: &[u64],
    sum: &mut [u64],
    out: &mut Vec<u8>,
) {
    let ((p, n, _), (last, count)) = (walk.primes[t], walk.last);
    let (mut label, mut by) = (Zeroizing::new(vec![0; n]), Zeroizing::new(vec![0; n]));
    let (mut zero, mut row) = (Zeroizing::new(vec![0; count]), Zeroizing::new(vec![0; count]));
    reduce(&p, own, &mut label);
    reduce(&p, step, &mut by);
    name.first(walk, (g, t, 0), &label, &mut zero);
    sub(&last, sum, &zero);
    first_rows((walk, name), (g, t), (&by, delta, &zero), &mut label, &mut row, out);
}

/// Appends the five first tables.
fn first_tables(
    at: (&Walk, &Name),
    g: usize,
    labels: (&[u32], &[u32]),
    delta: &[u64],
    sum: &mut [u64],
    out: &mut Vec<u8>,
) {
    for t in 0..5 {
        first_table(at, (g, t), labels, delta, sum, out);
    }
}

/// The first cover of an arc is its key, and each later one is sent under this key.
fn last_row(first: bool, cover: &mut Key, key: &mut Key, out: &mut Vec<u8>) {
    if first {
        *key = *cover;
    } else {
        xor(cover, key);
        out.extend_from_slice(cover);
    }
}

/// Appends the last table of garbler g, and fills in its key for each arc.
fn last_table(
    (walk, name): (&Walk, &Name),
    g: usize,
    delta: &[u64],
    sum: &mut [u64],
    keys: &mut [Key],
    out: &mut Vec<u8>,
) {
    for d in 0..walk.arcs.len() {
        let mut cover = name.last(walk, g, d, sum);
        last_row(walk.rows[d].is_none(), &mut cover, &mut keys[walk.arcs[d]], out);
        cover.zeroize();
        add(&walk.last.0, sum, delta);
    }
}

/// Appends the tables of garbler g, and gives its key for each arc.
fn tables(
    walk: &Walk,
    name: &Name,
    g: usize,
    (own, step): (&[u32], &[u32]),
    fresh: &mut Stream,
    out: &mut Vec<u8>,
) -> Zeroizing<Vec<Key>> {
    let (last, count) = walk.last;
    let (mut delta, mut sum) = (Zeroizing::new(vec![0; count]), Zeroizing::new(vec![0; count]));
    last.draw(fresh, &mut delta);
    first_tables((walk, name), g, (own, step), &delta, &mut sum, out);
    let mut keys = Zeroizing::new(vec![[0u8; 32]; walk.cells]);
    last_table((walk, name), g, &delta, &mut sum, &mut keys, out);
    keys
}

/// L z^c delta for c under m, and L sigma at place 8.
fn factors(p: &Profile, weight: &K, seeds: &[K], out: &mut [K]) {
    let (e, z) = (p.small(), K::powers(p.small()));
    out[8] = weight.times(&seeds[0]);
    for c in 0..e.m {
        out[c] = weight.times(&z[c]).times(&seeds[1]);
    }
}

/// Adds x to a term under a mask.
fn add_masked(term: &mut [u64; 4], x: &K, mask: u64) {
    for w in 0..4 {
        term[w] ^= x.0[w] & mask;
    }
}

/// Appends L (sigma + b delta) for the point b with these m bits.
fn row_term(by: &[K], m: usize, bits: u8, out: &mut Vec<u8>) {
    let mut term = by[8].0;
    for c in 0..m {
        add_masked(&mut term, &by[c], (((bits >> c) & 1) as u64).wrapping_neg());
    }
    K(term).encode(out);
}

/// These factors for all garblers, nine places each.
fn all_factors(p: &Profile, weight: &K, seeds: &[K], out: &mut [K]) {
    for g in 0..out.len() / 9 {
        factors(p, weight, &seeds[2 * g..], &mut out[9 * g..]);
    }
}

/// Appends the terms of all rows.
fn put_rows(by: &[K], m: usize, bits: &[u8], out: &mut Vec<u8>) {
    for j in 0..bits.len() {
        for g in 0..by.len() / 9 {
            row_term(&by[9 * g..], m, bits[j], out);
        }
    }
}

/// The terms L (sigma_g + b_j delta_g), by row j and then by garbler g.
fn row_terms(p: &Profile, weight: &K, bits: &[u8], seeds: &[K]) -> Zeroizing<Vec<u8>> {
    let mut by = Zeroizing::new(vec![K::ZERO; 9 * (p.late() + 1)]);
    all_factors(p, weight, seeds, &mut by);
    let mut out = Zeroizing::new(Vec::with_capacity(row_bytes(p)));
    put_rows(&by, p.small().m, bits, &mut out);
    out
}

/// Lists sigma and delta of each garbler of attempt a.
fn want(p: &Profile, made: &Made, a: usize, wants: &mut Vec<Want>) {
    let all = members(p.garblers(made.order.turn, a));
    for g in 0..all.len() {
        let (block, slot, owner) = (sources::seed(a, all[g]), made.kits[a].slot, 1 << all[g]);
        wants.push(Want { block, slot, owner });
        wants.push(Want { block: block + 2, slot, owner });
    }
}

/// The seeds that holder me reads, and the bytes that it sends.
fn wants(p: &Profile, made: &Made, me: usize) -> (Vec<Want>, usize) {
    let (mut out, mut room) = (Vec::new(), 0);
    for a in 0..made.attempts.len() {
        if (p.row_panel(made.order.turn, a) >> me) & 1 == 1 {
            want(p, made, a, &mut out);
        }
        room += sent_bytes(p, made.order.turn, a, me);
    }
    (out, room)
}

/// The place of me in a list, or the length of the list.
fn rank(all: &[usize], me: usize) -> usize {
    let mut out = all.len();
    for g in 0..all.len() {
        if all[g] == me {
            out = g;
        }
    }
    out
}

/// Appends rho^b of garbler number g for holder me, which is sigma^b at the garbler. own holds the values of the seeds.
fn put_part(
    (name, layer): (&Name, &[Key]),
    (all, g): (&[usize], usize),
    (me, b): (usize, usize),
    own: &[K],
    out: &mut Vec<u8>,
) {
    if all[g] != me {
        out.extend_from_slice(&name.part(&layer[all[g]], all[g], me, b));
    } else if b == 0 {
        own[2 * g].encode(out);
    } else {
        own[2 * g].plus(&own[2 * g + 1]).encode(out);
    }
}

/// Appends the parts of all garblers for b.
fn put_parts(at: (&Name, &[Key]), all: &[usize], by: (usize, usize), own: &[K], out: &mut Vec<u8>) {
    for g in 0..all.len() {
        put_part(at, (all, g), by, own, out);
    }
}

/// These parts, by b and then by garbler.
fn parts(name: &Name, layer: &[Key], all: &[usize], me: usize, own: &[K]) -> Zeroizing<Vec<u8>> {
    let mut out = Zeroizing::new(Vec::with_capacity(64 * all.len()));
    put_parts((name, layer), all, (me, 0), own, &mut out);
    put_parts((name, layer), all, (me, 1), own, &mut out);
    out
}

/// Appends the bundle of garbler me for b, among n holders.
fn bundle(name: &Name, layer: &[Key], (n, me, b): (usize, usize, usize), seed: &[u8], out: &mut Vec<u8>) {
    let from = out.len();
    for l in 0..n {
        if l != me {
            out.extend_from_slice(&name.part(&layer[l], me, l, b));
        }
    }
    name.wrap(me, b, seed, &mut out[from..]);
}

/// Appends the tables and bundles of the garbler with this rank, and gives its key for each arc.
fn garble(
    (share, layer): (&Share, &[Key]),
    (walk, name): (&Walk, &Name),
    (made, fresh): (&Made, &[u8; 48]),
    (parts, rank): (&[u8], usize),
    out: &mut Vec<u8>,
) -> Zeroizing<Vec<Key>> {
    let (n, me, a) = (share.group.profile.n, share.me, name.index);
    let seed: [&[u8]; 5] = [fresh, &share.own[..], &[me as u8], &made.digest, &[a as u8, 0]];
    #[cfg(not(feature = "sealed"))]
    let mut fresh = hash::oracle("frazil/garble", &seed);
    #[cfg(feature = "sealed")]
    let mut fresh = match crate::sealed::tables(&name.kid, &made.nonces[a]) {
        Some(stream) => stream,
        None => hash::oracle("frazil/garble", &seed),
    };
    let arcs = tables(walk, name, me, (&made.nonces[a].own, &made.own_step), &mut fresh, out);
    bundle(name, layer, (n, me, 0), &parts[32 * rank..][..32], out);
    bundle(name, layer, (n, me, 1), &parts[parts.len() / 2 + 32 * rank..][..32], out);
    arcs
}

/// Adds a pad whose bytes repeat after a period.
fn xor_around(rows: &mut [u8], pad: &[u8], period: usize) {
    for i in 0..rows.len() {
        rows[i] ^= pad[i % period];
    }
}

/// Two numbers, the lower one first.
fn ends(a: usize, b: usize) -> (u8, u8) {
    if a < b { (a as u8, b as u8) } else { (b as u8, a as u8) }
}

/// Adds the pads with the other members of the panel. pad is room for one of them.
fn pad_rows(
    (name, layer): (&Name, &[Key]),
    (panel, me): (Set, usize),
    period: usize,
    pad: &mut [u8],
    rows: &mut [u8],
) {
    let others = members(panel & !(1 << me));
    for o in 0..others.len() {
        let (low, high) = ends(me, others[o]);
        let tail = [name.index as u8, low, high];
        hash::prf(&layer[others[o]], "frazil/rows", &[&name.kid, &name.batch, &tail]).squeeze(pad);
        xor_around(rows, pad, period);
    }
}

/// Adds the covers of the garbler with this rank, under its keys.
fn cover_rows(name: &Name, (all, rank): (&[usize], usize), arcs: &[Key], without: u64, rows: &mut [u8]) {
    let len = 32 * all.len();
    for j in 0..arcs.len() {
        name.cover((all, rank), j, &arcs[j], without, &mut rows[len * j..][..len]);
    }
}

/// The bytes after which a pad repeats: never, unless tests leave the rule out.
fn period(p: &Profile, without: u64) -> usize {
    if rule::holds(without, rule::ROW_NUMBER) { row_bytes(p) } else { 32 * (p.late() + 1) }
}

/// The padded terms of the rows, from the points of the seeds.
fn rows(
    share: &Share,
    layer: &[Key],
    name: &Name,
    made: &Made,
    seeds: &[K],
    without: u64,
) -> Zeroizing<Vec<u8>> {
    let (p, me, kit) = (&share.group.profile, share.me, &made.kits[name.index]);
    let (e, panel) = (p.small(), p.row_panel(made.order.turn, name.index));
    let weight = K::embed(e, e.lagrange_at(panel, me, p.slot(kit.slot)));
    let mut out = row_terms(p, &weight, &kit.bits, seeds);
    let mut pad = Zeroizing::new(vec![0; out.len()]);
    pad_rows((name, layer), (panel, me), period(p, without), &mut pad, &mut out);
    out
}

/// Appends what holder me sends for an attempt, and gives its keys. The seeds of the attempt start at place at.
fn attempt(
    (share, layer): (&Share, &[Key]),
    (walk, name): (&Walk, &Name),
    (made, fresh): (&Made, &[u8; 48]),
    (drawn, at): (&Expanded, usize),
    without: u64,
    out: &mut Vec<u8>,
) -> [Digest; 2] {
    let (p, me, turn) = (&share.group.profile, share.me, made.order.turn);
    let all = members(p.garblers(turn, name.index));
    let (rank, half) = (rank(&all, me), 32 * all.len());
    let (parts, mut arcs) = (parts(name, layer, &all, me, &drawn.own_k[at..]), Zeroizing::new(Vec::new()));
    if rank < all.len() {
        arcs = garble((share, layer), (walk, name), (made, fresh), (&parts, rank), out);
    }
    if (p.row_panel(turn, name.index) >> me) & 1 == 1 {
        let mut rows = rows(share, layer, name, made, &drawn.k[at..], without);
        cover_rows(name, (&all, rank), &arcs, without, &mut rows);
        out.extend_from_slice(&rows);
    }
    [name.key(me, 0, &parts[..half]), name.key(me, 1, &parts[half..])]
}

/// The same for all attempts in order.
fn attempts(
    (share, layer): (&Share, &[Key]),
    (walk, drawn): (&Walk, &Expanded),
    (made, fresh): (&Made, &[u8; 48]),
    without: u64,
    own: &mut [[Digest; 2]],
    out: &mut Vec<u8>,
) {
    let (p, mut at) = (&share.group.profile, 0);
    for a in 0..own.len() {
        let name = Name { kid: share.group.kid, batch: made.digest, index: a };
        own[a] = attempt((share, layer), (walk, &name), (made, fresh), (drawn, at), without, out);
        at += 2 * (p.late() + 1) * ((p.row_panel(made.order.turn, a) >> share.me) & 1) as usize;
    }
}

/// Appends tables, bundles and rows of all attempts of a batch in order, and gives the keys k^0 and k^1 of each. The
/// caller wipes the stack.
pub fn send(
    share: &Share,
    keys: &Keys,
    layer: &[Key],
    made: &Made,
    fresh: &[u8; 48],
    without: u64,
    out: &mut Vec<u8>,
) -> Zeroizing<Vec<[Digest; 2]>> {
    let (p, me, start) = (&share.group.profile, share.me, out.len());
    let (walk, (wants, room)) = (Walk::new(p), wants(p, made, me));
    out.reserve(room + 8);
    let drawn = sources::expand(keys, &made.rid, &wants, &[]);
    let mut own = Zeroizing::new(vec![[[0; 64]; 2]; made.attempts.len()]);
    attempts((share, layer), (&walk, &drawn), (made, fresh), without, &mut own, out);
    ct::open_slice(&out[start..]);
    own
}

/// What the coordinator keeps of an attempt.
pub struct Left {
    /// The garblers.
    pub garblers: Set,
    /// The tables and bundles of each.
    pub garbled: Vec<Vec<u8>>,
    /// The sum of the rows.
    pub rows: Vec<u8>,
}

impl Left {
    /// Its bytes.
    pub fn bytes(&self) -> usize {
        self.rows.len() + self.garbled.len() * self.garbled[0].len()
    }
}

/// Whether each holder has sent a part of its length.
fn sized(p: &Profile, turn: usize, attempt: usize, parts: &[Vec<u8>]) -> bool {
    let mut good = true;
    for j in 0..parts.len() {
        good &= parts[j].len() == sent_bytes(p, turn, attempt, j);
    }
    good
}

/// Takes a part whose rows start at this byte.
fn take(left: &mut Left, part: &[u8], at: usize) {
    if at > 0 {
        left.garbled.push(part[..at].to_vec());
    }
    xor(&mut left.rows[..part.len() - at], &part[at..]);
}

/// From the parts of all holders for this attempt.
pub fn keep(p: &Profile, turn: usize, attempt: usize, parts: &[Vec<u8>]) -> Result<Left, Abort> {
    if parts.len() != p.n || !sized(p, turn, attempt, parts) {
        return Err(Abort::Malformed);
    }
    let garblers = p.garblers(turn, attempt);
    let mut out = Left { garblers, garbled: Vec::new(), rows: vec![0; row_bytes(p)] };
    for j in 0..p.n {
        take(&mut out, &parts[j], ((garblers >> j) & 1) as usize * garbled_bytes(p));
    }
    Ok(out)
}

/// Bytes of the terms of a body.
pub fn term_bytes(p: &Profile) -> usize {
    4 + 5 * PACKED * (p.late() + 1)
}

/// What the terms of a body read beside the attempt.
pub struct Answer {
    /// The signers.
    pub signers: Set,
    /// The garblers of the attempt.
    pub garblers: Set,
    /// The point of v modulo M_0.
    pub v: u64,
}

/// The terms of v and of the labels.
fn weigh(
    m: &Modulus,
    (weight, v): (u64, u64),
    all: &[usize],
    (labels, steps): (&[u32], &[u32]),
    x: &mut [u64],
) {
    let first = m.mul(weight, v);
    x[0] = first;
    for i in 0..x.len() - 1 {
        let step = steps[LABEL * all[i / LABEL] + i % LABEL] as u64;
        x[1 + i] = m.add(m.mul(weight, labels[i] as u64), first.wrapping_mul(step));
    }
}

/// Adds or subtracts the next pads of a stream.
fn add_pad(m: &Modulus, (stream, plus): &mut (Stream, bool), pad: &mut [u64], x: &mut [u64]) {
    m.draw(stream, pad);
    if *plus {
        add(m, x, pad);
    } else {
        sub(m, x, pad);
    }
}

/// The same for all streams.
fn add_pads(m: &Modulus, pads: &mut [(Stream, bool)], pad: &mut [u64], x: &mut [u64]) {
    for o in 0..pads.len() {
        add_pad(m, &mut pads[o], pad, x);
    }
}

/// Appends the packed vector for one prime from the first values of a label.
fn put_label(prime: &Modulus, label: &[u64], room: &mut [u64], out: &mut Vec<u8>) {
    for i in 0..room.len() {
        room[i] = prime.reduce(label[i]);
    }
    out.extend_from_slice(&prime.pack(room));
}

/// The same for all labels and primes.
fn put_labels(walk: &Walk, labels: &[u64], room: &mut [u64], out: &mut Vec<u8>) {
    for i in 0..5 * (labels.len() / LABEL) {
        let (prime, n, _) = walk.primes[i % 5];
        put_label(&prime, &labels[LABEL * (i / 5)..], &mut room[..n], out);
    }
}

/// Appends the padded terms of v and of the labels. steps holds the points of Delta of all holders in the batch of the
/// attempt, and pads one unread stream for each other signer, with whether its pads are added.
pub fn terms(
    p: &Profile,
    me: usize,
    (attempt, steps): (&Attempt, &[u32]),
    answer: &Answer,
    pads: &mut [(Stream, bool)],
    out: &mut Vec<u8>,
) {
    let (walk, all) = (Walk::new(p), members(answer.garblers));
    let (m, len) = (walk.whole, 1 + LABEL * all.len());
    let (mut x, mut pad) = (Zeroizing::new(vec![0; len]), Zeroizing::new(vec![0; len]));
    weigh(&m, (m.lagrange(answer.signers, me), answer.v), &all, (&attempt.labels, steps), &mut x);
    add_pads(&m, pads, &mut pad, &mut x);
    out.extend_from_slice(&(x[0] as u32).to_le_bytes());
    put_labels(&walk, &x[1..], &mut pad, out);
}

/// Adds a packed vector, unless it is out of range.
fn add_packed(prime: &Modulus, b: &[u8], label: &mut [u64]) -> bool {
    match prime.unpack(b, label.len()) {
        Some(part) => {
            add(prime, label, &part);
            true
        }
        None => false,
    }
}

/// Adds the terms of one signer, and says whether they are in range.
fn add_terms(p: &Profile, walk: &Walk, b: &[u8], v: &mut u64, labels: &mut [Vec<u64>]) -> bool {
    if b.len() != term_bytes(p) {
        return false;
    }
    let term = u32::from_le_bytes([b[0], b[1], b[2], b[3]]) as u64;
    let mut good = term < walk.whole.m;
    *v = walk.whole.add(*v, term);
    for i in 0..labels.len() {
        good &= add_packed(&walk.primes[i % 5].0, &b[4 + PACKED * i..][..PACKED], &mut labels[i]);
    }
    good
}

/// The sums of the terms of some signers: v, and the label for each garbler and prime. None if a term is out of range.
pub fn sums(p: &Profile, walk: &Walk, terms: &[Vec<u8>]) -> Option<(u64, Vec<Vec<u64>>)> {
    let (mut v, mut labels, mut good) = (0, Vec::new(), true);
    for i in 0..5 * (p.late() + 1) {
        labels.push(vec![0; walk.primes[i % 5].1]);
    }
    for j in 0..terms.len() {
        good &= add_terms(p, walk, &terms[j], &mut v, &mut labels);
    }
    if good { Some((v, labels)) } else { None }
}

/// Adds row x of the table for prime number t, unless it is out of range. Row 0 is zero.
fn add_row(walk: &Walk, table: &[u8], t: usize, x: usize, sum: &mut [u64]) -> bool {
    x == 0 || add_packed(&walk.last.0, &table[walk.row(t, x)..][..PACKED], sum)
}

/// The key of garbler g for the arc of v, from its tables and its five labels. None if a row is out of range.
pub fn walk_to(walk: &Walk, name: &Name, g: usize, table: &[u8], v: u64, labels: &[Vec<u64>]) -> Option<Key> {
    let (last, count) = walk.last;
    let (mut sum, mut cover, mut good) = (vec![0; count], vec![0; count], true);
    for t in 0..5 {
        let x = (v % walk.primes[t].0.m) as usize;
        good &= add_row(walk, table, t, x, &mut sum);
        name.first(walk, (g, t, x), &labels[t], &mut cover);
        sub(&last, &mut sum, &cover);
    }
    let d = walk.end(v);
    let mut out = name.last(walk, g, d, &sum);
    if let Some(row) = walk.rows[d] {
        xor(&mut out, &table[walk.row(5, 1) + 32 * row..]);
    }
    if good { Some(out) } else { None }
}

/// Row j with the covers under these keys of all garblers taken off.
pub fn uncover(name: &Name, left: &Left, j: usize, keys: &[Key], without: u64) -> Vec<u8> {
    let all = members(left.garblers);
    let mut out = left.rows[32 * all.len() * j..][..32 * all.len()].to_vec();
    for g in 0..all.len() {
        name.cover((&all, g), j, &keys[g], without, &mut out);
    }
    out
}

/// Appends the part of garbler g for holder l, from its seed and its opened bundle.
fn hand(g: usize, l: usize, seed: &[u8], bundle: &[u8], out: &mut Vec<u8>) {
    if l == g {
        out.extend_from_slice(seed);
    } else {
        out.extend_from_slice(&bundle[32 * (l - (g < l) as usize)..][..32]);
    }
}

/// The same for all holders.
fn hand_out(g: usize, seed: &[u8], bundle: &[u8], parts: &mut [Vec<u8>]) {
    for l in 0..parts.len() {
        hand(g, l, seed, bundle, &mut parts[l]);
    }
}

/// The keys of all holders, if these are the seeds of the garblers for b.
pub fn keys_of(p: &Profile, name: &Name, left: &Left, seeds: &[u8], b: usize) -> Vec<Digest> {
    let (all, len) = (members(left.garblers), 32 * (p.n - 1));
    let (mut parts, mut out) = (vec![Vec::new(); p.n], Vec::with_capacity(p.n));
    for g in 0..all.len() {
        let (seed, mut bundle) =
            (&seeds[32 * g..32 * (g + 1)], left.garbled[g][table_bytes(p) + b * len..][..len].to_vec());
        name.wrap(all[g], b, seed, &mut bundle);
        hand_out(all[g], seed, &bundle, &mut parts);
    }
    for l in 0..p.n {
        out.push(name.key(l, b, &parts[l]));
    }
    out
}

/// Appends a key, and says whether there is one.
fn put_key(key: Option<Key>, keys: &mut Vec<Key>) -> bool {
    match key {
        Some(key) => {
            keys.push(key);
            true
        }
        None => false,
    }
}

/// Adds the terms of all signers and walks the tables. It gives the keys of all holders for b = 0 and for b = 1, of
/// which one list is true. None if a term or a row is out of range.
pub fn open(
    group: &Group,
    (batch, index): (&Digest, usize),
    left: &Left,
    terms: &[Vec<u8>],
    without: u64,
) -> Option<[Vec<Digest>; 2]> {
    let (p, name) = (&group.profile, Name { kid: group.kid, batch: *batch, index });
    let (walk, all, mut keys, mut good) = (Walk::new(p), members(left.garblers), Vec::new(), true);
    let (v, labels) = sums(p, &walk, terms)?;
    for g in 0..all.len() {
        let key = walk_to(&walk, &name, all[g], &left.garbled[g], v, &labels[5 * g..5 * (g + 1)]);
        good &= put_key(key, &mut keys);
    }
    if !good {
        return None;
    }
    let seeds = uncover(&name, left, walk.arcs[walk.end(v)], &keys, without);
    Some([keys_of(p, &name, left, &seeds, 0), keys_of(p, &name, left, &seeds, 1)])
}

#[cfg(all(test, feature = "lab"))]
mod tests;
