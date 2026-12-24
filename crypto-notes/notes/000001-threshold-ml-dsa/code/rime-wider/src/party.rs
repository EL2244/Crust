//! A party: Load, which expands its pieces and estimates and runs the key check, and its steps in a signing session.
//! Each step takes the state that the step before it left and uses it up, whatever the result, so that no state serves
//! twice.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::accept;
use crate::ext;
use crate::ext::KEM;
use crate::group::Group;
use crate::group::power;
use crate::hash;
use crate::keycheck;
use crate::labels;
use crate::lists;
use crate::pack;
use crate::pack::Reader;
use crate::padded;
use crate::params::ANSWERS;
use crate::params::Estimates;
use crate::params::HASH;
use crate::params::K;
use crate::params::L;
use crate::params::RESPONSE;
use crate::params::Row;
use crate::params::Test;
use crate::piece;
use crate::piece::Vector;
use crate::sets;
use crate::share;
use crate::share::SIZE;
use crate::steer;
use crate::steer::Pick;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wipe::xor;
use gauss::Shape;
use mldsa::Poly;
use mldsa::SignedPoly;
use mldsa::ring;

pub(crate) mod bound;

/// A party that holds pieces of a key.
pub struct Signer {
    pub(crate) g: Group,
    pub(crate) i: Party,
    /// The holder sets of the pieces that it holds, in the order of the family, and the pieces on the grid, one after
    /// the other.
    pub(crate) held: Vec<Parties>,
    pub(crate) pieces: Wiped<Vec<i32>>,
    /// For a party loaded for one signer set alone, with its pieces streamed and not kept: that set, and the party's
    /// scaled share and rest in it.
    pub(crate) fixed: Option<(Parties, Wiped<piece::Long>, Wiped<piece::Long>)>,
    /// For a party loaded for benchmarks with the key check on some sets alone: those sets, in which alone it signs.
    pub(crate) only: Option<Vec<Parties>>,
    /// Its groups, each with the noise of its estimate.
    pub(crate) noises: Vec<(Parties, Wiped<Vector>)>,
    /// With group estimates, each held piece's mean given the party's own estimates, in units of 2^-fixed; empty
    /// on the ramp.
    pub(crate) residuals: Wiped<Vec<i64>>,
    /// The key of each pair i, j at place j - 1, and the lasting key of the party at place i - 1.
    pub(crate) keys: Vec<Wiped<Key>>,
}

/// The key and the party that a state belongs to. No other signer takes it.
#[derive(Clone, Copy)]
pub(crate) struct Owner {
    gid: Digest,
    i: Party,
}

/// The state after Commit: the nonces and the seed of their pads.
pub(crate) struct Committed {
    owner: Owner,
    token: Wiped<Digest>,
    nonces: Vec<Wiped<Vector>>,
    seed: Wiped<[u8; 48]>,
    digest: Digest,
}

/// The state after Reveal.
pub(crate) struct Revealed {
    c: Committed,
    signers: Vec<Party>,
    set: Parties,
    mu: Digest,
    session: Digest,
    digests: Vec<u8>,
    sum: Vec<u8>,
}

impl Committed {
    pub(crate) fn owner(&self) -> &Owner {
        &self.owner
    }

    pub(crate) fn digest(&self) -> &Digest {
        &self.digest
    }
}

impl Flagged {
    pub(crate) fn owner(&self) -> &Owner {
        &self.owner
    }
}

impl Revealed {
    pub(crate) fn owner(&self) -> &Owner {
        &self.c.owner
    }

    pub(crate) fn session(&self) -> &Digest {
        &self.session
    }

    pub(crate) fn set(&self) -> Parties {
        self.set
    }
}

/// The state after the accept bits.
pub(crate) struct Flagged {
    owner: Owner,
    label: Digest,
    signers: Vec<Party>,
    nonces: Vec<Wiped<Vector>>,
    /// The first part of the share mod q.
    share: Wiped<Vec<Poly>>,
    picks: Vec<Option<Pick>>,
    bits: Wiped<Vec<u8>>,
}

/// Bytes of coins that one attempt's test reads: one word for a matched table, 64 for Rime's own test.
fn coin_len(row: &Row) -> usize {
    if matches!(row.test, Test::Matched { .. }) { 8 } else { 512 }
}

/// Signer sets of one block of the key check.
const BLOCK: usize = 24;

/// For each attempt, a byte that says whether it has a challenge, then its commitment hash or zeros.
fn hashes(picks: &[Option<Pick>]) -> Vec<u8> {
    let mut out = vec![0; (1 + HASH) * picks.len()];
    for k in 0..picks.len() {
        if let Some(p) = &picks[k] {
            let at = (1 + HASH) * k;
            out[at] = 1;
            out[at + 1..at + 1 + HASH].copy_from_slice(&p.hash);
        }
    }
    out
}

/// Value p of a run of polynomials.
fn value(v: &[SignedPoly], p: usize) -> i32 {
    v[p / 256][p % 256]
}

/// 2^40 mod q.
const HIGH: u64 = (1 << 40) % 8_380_417;

/// The five bytes from place at on, low end first.
fn half(b: &[u8], at: usize) -> u64 {
    let low = u64::from(b[at]) | (u64::from(b[at + 1]) << 8) | (u64::from(b[at + 2]) << 16);
    low | (u64::from(b[at + 3]) << 24) | (u64::from(b[at + 4]) << 32)
}

/// Adds to z, or takes from it, a mask whose values are ten bytes each, mod q.
pub(crate) fn add_mask(bytes: &[u8], up: bool, z: &mut [Poly]) {
    for p in 0..256 * z.len() {
        let high = u64::from(ring::reduce(half(bytes, 10 * p + 5)));
        let m = ring::reduce(half(bytes, 10 * p).wrapping_add(high.wrapping_mul(HIGH)));
        let x = z[p / 256][p % 256];
        z[p / 256][p % 256] = if up { ring::add(x, m) } else { ring::sub(x, m) };
    }
}

/// Whether the party accepted each listed attempt.
fn accepted(bits: &[u8], list: &[usize]) -> bool {
    let mut all = true;
    for m in 0..list.len() {
        all &= bits[list[m]] == 1;
    }
    all
}

/// The attempts that a Respond request lists: one or two numbers below count, in rising order.
pub(crate) fn wanted(request: &[u8], count: usize) -> Option<Vec<usize>> {
    if request.is_empty() || request.len() > 2 * ANSWERS || request.len() % 2 == 1 {
        return None;
    }
    let (mut out, mut fine, mut least) = (Vec::new(), true, 0);
    for m in 0..request.len() / 2 {
        let k = usize::from(request[2 * m]) + 256 * usize::from(request[2 * m + 1]);
        fine &= least <= k && k < count;
        least = k + 1;
        out.push(k);
    }
    if fine { Some(out) } else { None }
}

/// The seeds of the listed pieces, in the order of the list.
fn seeds_of(seeds: &[u8], places: &[usize]) -> Wiped<Vec<u8>> {
    let mut out = Wiped::new(vec![0; 32 * places.len()]);
    for m in 0..places.len() {
        out.0[32 * m..32 * m + 32].copy_from_slice(&seeds[32 * places[m]..32 * places[m] + 32]);
    }
    out
}

/// The signer set that 8 bytes name, if it has T parties of 1..N with i among them, and its members.
fn signer_set(g: &Group, i: Party, bytes: &[u8]) -> Option<(Parties, Vec<Party>)> {
    let mut word = [0u8; 8];
    word.copy_from_slice(bytes);
    let s = u64::from_le_bytes(word);
    if sets::quorum(g.row.t, g.row.n, s, i) { Some((s, sets::members(s))) } else { None }
}

/// Writes a piece into pieces from place at on.
fn store(pieces: &mut [i32], at: usize, x: &[SignedPoly]) {
    for l in 0..L + K {
        pieces[at + 256 * l..at + 256 * (l + 1)].copy_from_slice(&x[l]);
    }
}

/// The pieces at the listed places of the family, one after the other, and whether all draws are good.
fn pieces_of(g: &Group, mine: &[usize], seeds: &[u8]) -> (Wiped<Vec<i32>>, bool) {
    let (shape, mut drawn) = (piece::piece_shape(&g.row), true);
    let mut pieces = Wiped::new(vec![0i32; SIZE * mine.len()]);
    for m in 0..mine.len() {
        let (x, good) = piece::piece(&shape, &seeds[32 * m..32 * m + 32], &g.salt, mine[m]);
        drawn &= ct::open(good);
        store(&mut pieces.0, SIZE * m, &x.0);
    }
    (pieces, drawn)
}

/// Adds a piece to the vector of class from place at on.
fn add_to_class(class: &mut [i64], at: usize, x: &[SignedPoly]) {
    for c in 0..SIZE {
        class[at + c] = class[at + c].wrapping_add(i64::from(x[c / 256][c % 256]));
    }
}

/// The sums of the classes in s of the pieces at the listed places, which it draws one at a time and does not keep, and
/// whether all draws are good.
fn classes_of(g: &Group, mine: &[usize], seeds: &[u8], s: Parties) -> (Wiped<Vec<i64>>, bool) {
    let (shape, mut drawn) = (piece::piece_shape(&g.row), true);
    let mut class = Wiped::new(vec![0i64; share::kinds(&g.row) * SIZE]);
    for m in 0..mine.len() {
        let (x, good) = piece::piece(&shape, &seeds[32 * m..32 * m + 32], &g.salt, mine[m]);
        drawn &= ct::open(good);
        let at = ((g.holders[mine[m]] & s).count_ones() as usize - 1) * SIZE;
        add_to_class(&mut class.0, at, &x.0);
    }
    (class, drawn)
}

/// The holder sets at the listed places of the family.
fn held_at(holders: &[Parties], mine: &[usize]) -> Vec<Parties> {
    let mut held = Vec::new();
    for m in 0..mine.len() {
        held.push(holders[mine[m]]);
    }
    held
}

/// The key of a set of parties, from the seeds of the held pieces that all of them hold.
fn common_key(set: Parties, held: &[Parties], seeds: &[u8]) -> Wiped<Key> {
    hash::group_key(set, &seeds_of(seeds, &sets::holding(held, set)).0)
}

/// The key of the pair i, j, or for j = i the lasting key of the party.
fn key_of(i: Party, j: Party, held: &[Parties], seeds: &[u8]) -> Wiped<Key> {
    if j == i { hash::own_key(i, seeds) } else { common_key(sets::one(i) | sets::one(j), held, seeds) }
}

/// The keys of party i for j = 1 to n.
fn keys_of(n: u16, i: Party, held: &[Parties], seeds: &[u8]) -> Vec<Wiped<Key>> {
    let mut keys = Vec::new();
    for j in 1..n + 1 {
        keys.push(key_of(i, j, held, seeds));
    }
    keys
}

/// The groups of a list of noises.
fn groups_of(noises: &[(Parties, Wiped<Vector>)]) -> Vec<Parties> {
    let mut out = Vec::with_capacity(noises.len());
    for m in 0..noises.len() {
        out.push(noises[m].0);
    }
    out
}

/// With group estimates, each held piece's mean given the party's own estimates; on the ramp nothing.
fn residuals_of(
    row: &Row,
    held: &[Parties],
    pieces: &[i32],
    noises: &[(Parties, Wiped<Vector>)],
) -> Wiped<Vec<i64>> {
    match &row.estimates {
        Estimates::Family { fixed, .. } => {
            let weights = crate::posterior::of(row, held, &groups_of(noises), *fixed);
            share::residuals(held, pieces, noises, &weights)
        }
        Estimates::Every { .. } => Wiped::new(Vec::new()),
    }
}

/// Whether each set of the list is s.
fn all_same(list: &[Parties], s: Parties) -> bool {
    let mut all = true;
    for a in 0..list.len() {
        all &= list[a] == s;
    }
    all
}

/// The seeds that party i's parcel carries, then their tag, once the parcel has passed its tests. The party's number
/// lies in 1..N.
pub(crate) fn opened(g: &Group, seed: &[u8; 64], i: Party, parcel: &[u8]) -> Result<Wiped<Vec<u8>>, Abort> {
    let _wipe = mldsa::wipe::StackWipe::<{ crate::STACK }>;
    let count = sets::holding(&g.holders, sets::one(i)).len();
    let (end, seal) = (32 * count, KEM + 32 * count + 64);
    if parcel.len() != seal + 32 {
        return Err(Abort::Malformed);
    }
    let at = 64 * usize::from(i - 1);
    if g.digests[at..at + 64] != hash::parcel_digest(&parcel[..seal])[..] {
        return Err(Abort::Coordinator);
    }
    let shared = ext::decaps(&hash::sub_seed64(seed, b"kem").0, &parcel[..KEM]);
    let mut seeds = hash::parcel_pad(&shared.0, end + 64);
    xor(&mut seeds.0, &parcel[KEM..seal]);
    if !same(&hash::seeds_tag(&g.head, i, &seeds.0[..end]), &seeds.0[end..]) {
        return Err(Abort::Nobody);
    }
    // The tag reads no digest of a parcel, and the seal reads the whole record.
    if !same(&labels::record_tag(&shared.0, i, &g.gid), &parcel[seal..]) {
        return Err(Abort::Coordinator);
    }
    Ok(seeds)
}

/// The nonce of attempt k and whether its draw is good. It adds the cells of the nonce's image to cells.
fn attempt(g: &Group, token: &Digest, k: usize, cells: &mut [Poly]) -> (Wiped<Vector>, bool) {
    let (y, fine) = piece::draw(&g.nonce, &hash::nonce(token, k as u16, g.nonce.blocks()).0);
    let mut lifted = Wiped::new(vec![[0u32; 256]; L + K]);
    for l in 0..L + K {
        lifted.0[l] = ring::lifted(&y.0[l]);
    }
    let mut w = piece::image(&g.key.a, &lifted.0);
    for l in 0..K {
        padded::high(g.row.bits, &mut w.0[l]);
    }
    padded::add(&w.0, g.row.bits, cells);
    (y, fine)
}

/// The pick of each attempt, on the opened sums w.
fn picks_of(g: &Group, mu: &Digest, w: &[Poly]) -> Vec<Option<Pick>> {
    let mut picks = Vec::new();
    for k in 0..g.row.attempts {
        picks.push(steer::steer(&g.steer, g.row.hidden, mu, &w[K * k..K * (k + 1)]));
    }
    picks
}

/// The pad of attempt k, from its four draws.
fn pad_of(pads: &[SignedPoly], k: usize) -> i64 {
    let mut draws = [0i32; accept::PAD_DRAWS];
    for d in 0..accept::PAD_DRAWS {
        draws[d] = value(pads, accept::PAD_DRAWS * k + d);
    }
    accept::pad(&draws)
}

impl Signer {
    /// Party i, from the row and the enrolments that it trusts (its own list, which must be the one that the dealer
    /// served), its seed, the record and its parcel from the dealer. It refuses a record that names another row or
    /// other enrolments, and then runs as assemble does. A row with no key check takes parts::load.
    pub fn load(
        row: &Row,
        seed: &[u8; 64],
        i: Party,
        record: &[u8],
        enrolments: &[Vec<u8>],
        parcel: &[u8],
    ) -> Result<Signer, Abort> {
        if !row.tested() {
            return Err(Abort::Refused);
        }
        Signer::load_on(row, seed, i, record, enrolments, parcel)
    }

    /// The same on any row.
    pub(crate) fn load_on(
        row: &Row,
        seed: &[u8; 64],
        i: Party,
        record: &[u8],
        enrolments: &[Vec<u8>],
        parcel: &[u8],
    ) -> Result<Signer, Abort> {
        ct::wiped!(crate::DEEP, {
            let g = crate::dealer::trusted(row.clone(), record, enrolments)?;
            Signer::load_group(g, seed, i, parcel)
        })
    }

    /// Load on a group whose record has been read.
    pub(crate) fn load_group(g: Group, seed: &[u8; 64], i: Party, parcel: &[u8]) -> Result<Signer, Abort> {
        let _wipe = mldsa::wipe::StackWipe::<{ crate::STACK }>;
        if i == 0 || i > g.row.n {
            return Err(Abort::Refused);
        }
        let seeds = opened(&g, seed, i, parcel)?;
        Signer::assemble(g, i, &seeds.0[..seeds.0.len() - 64])
    }

    /// Party i of a group, from the seeds of the pieces that it holds, in the order of the family. It expands its
    /// pieces and its estimates' noise under the group's salt and their places, and runs the key check on its rest in
    /// every signer set that holds it. A failed check ends the run.
    pub(crate) fn assemble(g: Group, i: Party, seeds: &[u8]) -> Result<Signer, Abort> {
        let party = Signer::unchecked(g, i, seeds)?;
        if party.checked() { Ok(party) } else { Err(Abort::Check) }
    }

    /// Party i of a group with its pieces, noise and keys, before the key check.
    pub(crate) fn unchecked(g: Group, i: Party, seeds: &[u8]) -> Result<Signer, Abort> {
        let _wipe = mldsa::wipe::StackWipe::<{ crate::STACK }>;
        let mine = sets::holding(&g.holders, sets::one(i));
        if seeds.len() != 32 * mine.len() {
            return Err(Abort::Malformed);
        }
        let held = held_at(&g.holders, &mine);
        let (pieces, drawn) = pieces_of(&g, &mine, seeds);
        let noises = noises(&g, i, &held, seeds)?;
        let keys = keys_of(g.row.n, i, &held, seeds);
        if !drawn {
            return Err(Abort::Nobody);
        }
        let residuals = residuals_of(&g.row, &held, &pieces.0, &noises);
        Ok(Signer { g, i, held, pieces, noises, residuals, keys, fixed: None, only: None })
    }

    /// Party i of a ramp's group for the one signer set s alone: it draws each held piece, adds it to the sum of its
    /// class in s, and keeps none, so that a party of 17 of 25 with all holder sets (735,471 pieces) fits in memory.
    /// It can sign in s alone; for benchmarks, with the key check on s (parts::load_checking).
    pub(crate) fn for_set(g: Group, i: Party, seeds: &[u8], s: Parties) -> Result<Signer, Abort> {
        let _wipe = mldsa::wipe::StackWipe::<{ crate::STACK }>;
        if !matches!(g.row.estimates, Estimates::Every { .. }) {
            return Err(Abort::Refused);
        }
        let mine = sets::holding(&g.holders, sets::one(i));
        if seeds.len() != 32 * mine.len() || !sets::has(s, i) {
            return Err(Abort::Malformed);
        }
        let held = held_at(&g.holders, &mine);
        let (class, drawn) = classes_of(&g, &mine, seeds, s);
        let noises = noises(&g, i, &held, seeds)?;
        let keys = keys_of(g.row.n, i, &held, seeds);
        if !drawn {
            return Err(Abort::Nobody);
        }
        let (x, rest) = share::finish(&g.row, i, s, &class.0, &noises);
        let (pieces, residuals) = (Wiped::new(Vec::new()), Wiped::new(Vec::new()));
        Ok(Signer {
            g,
            i,
            held,
            pieces,
            noises,
            residuals,
            keys,
            fixed: Some((s, x, rest)),
            only: Some(vec![s]),
        })
    }

    /// Whether the rest passes the key check in every signer set that holds the party. The sets go in blocks, so
    /// that each piece is read once for a block.
    fn checked(&self) -> bool {
        self.checked_in(&self.sets())
    }

    /// The signer sets that hold this party.
    pub fn sets(&self) -> Vec<Parties> {
        lists::with(&lists::all(self.g.row.n, self.g.row.t), self.i)
    }

    /// Whether the rest passes the key check in each signer set of one block.
    fn block_passes(&self, block: &[Parties]) -> bool {
        let (row, held, noises) = (&self.g.row, &self.held, &self.noises);
        let rests =
            share::shares_and_rests(row, self.i, block, held, &self.pieces.0, noises, &self.residuals.0);
        let mut fine = true;
        for b in 0..rests.len() {
            fine &= keycheck::passes(row, &rests[b].1.0);
        }
        fine
    }

    /// The same for a list, block by block.
    fn blocks_pass(&self, list: &[Parties]) -> bool {
        let (mut fine, mut start) = (true, 0);
        while start < list.len() {
            let end = list.len().min(start + BLOCK);
            fine &= self.block_passes(&list[start..end]);
            start = end;
        }
        fine
    }

    /// Whether the rest passes the key check in each signer set of the list. Load runs it on every set that holds
    /// the party; a caller may split that list to measure it.
    pub fn checked_in(&self, list: &[Parties]) -> bool {
        ct::wiped!(crate::STACK, {
            // A set that is no quorum of the row holding this party has no rest; it fails.
            if !lists::quorums(self.g.row.t, self.g.row.n, list, self.i) {
                return false;
            }
            match &self.fixed {
                Some((fixed, _, rest)) => all_same(list, *fixed) && keycheck::passes(&self.g.row, &rest.0),
                None => self.blocks_pass(list),
            }
        })
    }

    /// Whether the party serves the set s: a party loaded for benchmarks serves only the sets whose rests it
    /// checked.
    pub(crate) fn serves(&self, s: Parties) -> bool {
        match &self.only {
            Some(only) => lists::listed(only, s),
            None => true,
        }
    }

    /// Refuses a state of another key or party.
    pub(crate) fn owns(&self, o: &Owner) -> Result<(), Abort> {
        if o.gid[..] == self.g.gid[..] && o.i == self.i { Ok(()) } else { Err(Abort::Refused) }
    }

    /// The scaled share and rest of this party in the signer set s.
    pub(crate) fn share(&self, s: Parties) -> (Wiped<piece::Long>, Wiped<piece::Long>) {
        if let Some((fixed, x, rest)) = &self.fixed {
            // A party loaded for one set alone serves that set; flag and parts::share refuse any other first.
            assert!(*fixed == s, "a party loaded for one signer set");
            return (Wiped::new((*x.0).clone()), Wiped::new((*rest.0).clone()));
        }
        let (row, held, noises) = (&self.g.row, &self.held, &self.noises);
        share::share_and_rest(row, self.i, s, held, &self.pieces.0, noises, &self.residuals.0)
    }

    /// The group of the key.
    pub fn group(&self) -> &Group {
        &self.g
    }
    /// This party's number.
    pub fn party(&self) -> Party {
        self.i
    }
    fn key(&self, j: Party) -> &Key {
        &self.keys[usize::from(j - 1)].0
    }
    /// Whether the party streamed its pieces for one signer set and keeps only that set's share (a benchmark's party).
    pub fn cached(&self) -> bool {
        self.fixed.is_some()
    }

    /// Bytes of its pieces, noises, residuals, keys and holder sets, without the group's record and tables.
    pub fn stored(&self) -> usize {
        // The share and rest of a party loaded for one signer set alone are left out too.
        let noises = self.noises.len() * (8 + 4 * SIZE);
        4 * self.pieces.0.len()
            + noises
            + 8 * self.residuals.0.len()
            + 32 * self.keys.len()
            + 8 * self.held.len()
    }

    /// Commit, ahead of the message: the nonces of all attempts, from 48 fresh bytes that serve once. The message is
    /// the digest of a seed, then the high bits of each nonce's image under a pad from that seed.
    pub(crate) fn commit(&self, fresh: &[u8; 48]) -> Result<(Committed, Vec<u8>), Abort> {
        ct::wiped!(crate::STACK, {
            let (g, row) = (&self.g, &self.g.row);
            if matches!(row.test, Test::None) {
                return Err(Abort::Refused);
            }
            let token = hash::token(&g.gid, self.i, self.key(self.i), fresh);
            let seed = hash::seed(&token.0);
            let pads = hash::commit_pad(&g.gid, self.i, &seed.0[..], 0, row.attempts, row.padded_len());
            let mut cells = Wiped::new(pack::take(&pads.0, row.bits, K * row.attempts));
            let (mut nonces, mut good) = (Vec::new(), true);
            for k in 0..row.attempts {
                let (y, fine) = attempt(g, &token.0, k, &mut cells.0[K * k..K * (k + 1)]);
                good &= fine;
                nonces.push(y);
            }
            if !ct::open(good) {
                return Err(Abort::Nobody);
            }
            let digest = ct::open(hash::commit(&g.gid, self.i, &seed.0[..]));
            let mut out = vec![0; 64 + row.attempts * row.padded_len()];
            out[..64].copy_from_slice(&digest);
            pack::put(&cells.0, row.bits, &mut out, 64);
            Ok((Committed { owner: Owner { gid: g.gid, i: self.i }, token, nonces, seed, digest }, out))
        })
    }

    /// Reveal. The caller names the context and the message that it approves, and the request holds the signer set
    /// in 8 bytes, the digests of its members in their order and the padded sum. The reply is the seed.
    pub(crate) fn reveal(
        &self,
        c: Committed,
        request: &[u8],
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<(Revealed, Vec<u8>), Abort> {
        ct::wiped!(crate::STACK, {
            self.owns(&c.owner)?;
            let row = &self.g.row;
            let mut r = Reader::new(Abort::Malformed);
            let (set, signers) = match signer_set(&self.g, self.i, r.take(request, 8)?) {
                Some(x) => x,
                None => return Err(Abort::Refused),
            };
            if !self.serves(set) {
                return Err(Abort::Refused);
            }
            let digests = r.take(request, 64 * signers.len())?.to_vec();
            let sum = r.take(request, row.attempts * row.padded_len())?.to_vec();
            r.done(request)?;
            let at = 64 * sets::place(set, self.i);
            if digests[at..at + 64] != c.digest[..] {
                return Err(Abort::Coordinator);
            }
            let mu = self.g.mu(ctx, msg)?;
            let session = hash::session(&self.g.gid, &mu, set, &digests, &sum);
            let seed = c.seed.0.to_vec();
            Ok((Revealed { c, signers, set, mu, session, digests, sum }, seed))
        })
    }

    /// Four draws for the pad of each attempt, and whether all draws are good.
    fn pads(&self, token: &Digest, label: &Digest) -> (Wiped<Vec<SignedPoly>>, bool) {
        let draws = (accept::PAD_DRAWS * self.g.row.attempts).div_ceil(256 * L);
        let (mut out, mut spare) = (Wiped::new(vec![[0; 256]; L * draws]), Wiped::new(vec![[0; 256]; K]));
        let mut good = true;
        for d in 0..draws {
            let blocks = hash::pad(token, label, d as u16, self.g.pad.blocks());
            good &= self.g.pad.sample(&blocks.0, &mut out.0[L * d..L * (d + 1)], &mut spare.0);
        }
        (out, good)
    }

    /// The accept bit for a nonce, a challenge and the scaled rest, by the row's test.
    fn test(&self, y: &Vector, c: &Poly, rest: &piece::Long, pad: i64, coin: &[u8]) -> u8 {
        match &self.g.row.test {
            Test::Matched { .. } => {
                let v = piece::shift(c, rest);
                let entry =
                    accept::entry(&self.g.row, accept::weighed(y, &v.0), accept::weighed_self(&v.0), pad);
                ct::open(accept::accept(entry, u64::from_le_bytes(*cut::<8>(coin, 0).0)))
            }
            Test::Own { ln_mz, .. } => {
                let den = share::scale(&self.g.row) as u64;
                crate::own::accept(den, *ln_mz, &self.g.trials, y, c, rest, coin)
            }
            Test::None => 0,
        }
    }

    /// The accept bit on inputs that a test chooses.
    #[cfg(test)]
    pub(crate) fn accepts(&self, y: &Vector, c: &Poly, rest: &piece::Long, pad: i64, coin: &[u8]) -> u8 {
        self.test(y, c, rest, pad, coin)
    }

    /// The accept bit of each attempt, which is 0 where it has no pick.
    fn bits(
        &self,
        nonces: &[Wiped<Vector>],
        picks: &[Option<Pick>],
        rest: &piece::Long,
        pads: &[SignedPoly],
        coins: &[u8],
    ) -> Wiped<Vec<u8>> {
        let each = coin_len(&self.g.row);
        let mut bits = Wiped::new(vec![0; picks.len()]);
        for k in 0..picks.len() {
            if let Some(p) = &picks[k] {
                let coin = &coins[each * k..each * (k + 1)];
                bits.0[k] = self.test(&nonces[k].0, &p.c, rest, pad_of(pads, k), coin);
            }
        }
        bits
    }

    /// Flag. The request lists the seeds of the signers in their order. The party opens the sum, steers each attempt
    /// itself, and replies with one accept bit for each.
    pub(crate) fn flag(&self, r: Revealed, seeds: &[u8]) -> Result<(Flagged, Vec<u8>), Abort> {
        ct::wiped!(crate::STACK, {
            self.owns(&r.c.owner)?;
            // A party loaded for some sets alone takes no state of another set.
            if !self.serves(r.set) {
                return Err(Abort::Refused);
            }
            let (g, row) = (&self.g, &self.g.row);
            if seeds.len() != 48 * r.signers.len() {
                return Err(Abort::Malformed);
            }
            // The coordinator tests each seed before it relays, so a false seed is no evidence against its signer.
            if padded::unopened(g, &r.signers, &r.digests, seeds) != 0 {
                return Err(Abort::Coordinator);
            }
            let w = padded::open(g, &r.signers, &r.sum, seeds, 0, row.attempts);
            let picks = picks_of(g, &r.mu, &w);
            let label = hash::label(&r.session, &hashes(&picks));
            let (pads, good) = self.pads(&r.c.token.0, &label);
            if !ct::open(good) {
                return Err(Abort::Nobody);
            }
            let coins = hash::coins(&r.c.token.0, &label, coin_len(row) * row.attempts);
            let (x, rest) = self.share(r.set);
            let bits = self.bits(&r.c.nonces, &picks, &rest.0, &pads.0, &coins.0);
            let out = pack::put_bits(&bits.0);
            let share = first_part_mod_q(&self.g, &x.0);
            let owner = r.c.owner;
            Ok((Flagged { owner, label, signers: r.signers, nonces: r.c.nonces, share, picks, bits }, out))
        })
    }

    /// The first part of the nonce plus c times the share, mod q, under the masks of attempt k with the other signers.
    fn response(&self, f: &Flagged, k: usize, c: &Poly) -> Wiped<Vec<Poly>> {
        let mut z = Wiped::new(vec![[0; 256]; L]);
        for l in 0..L {
            z.0[l] = ring::lifted(&f.nonces[k].0[l]);
            ring::add_assign(&mut z.0[l], &piece::times_challenge(c, &f.share.0[l]));
        }
        for m in 0..f.signers.len() {
            let j = f.signers[m];
            if j != self.i {
                add_mask(&hash::mask(self.key(j), &f.label, k as u16, 2560 * L).0, self.i < j, &mut z.0);
            }
        }
        z
    }

    /// Respond. The request lists one or two attempts, and the party answers only if it accepted each.
    pub(crate) fn respond(&self, f: Flagged, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::STACK, {
            self.owns(&f.owner)?;
            let list = match wanted(request, self.g.row.attempts) {
                Some(list) => list,
                None => return Err(Abort::Malformed),
            };
            if !accepted(&f.bits.0, &list) {
                return Err(Abort::Refused);
            }
            let mut out = vec![0; RESPONSE * list.len()];
            for m in 0..list.len() {
                if let Some(p) = &f.picks[list[m]] {
                    let z = self.response(&f, list[m], &p.c);
                    pack::put(&z.0, 23, &mut out, RESPONSE * m);
                }
            }
            Ok(out)
        })
    }
}

/// The first part of a scaled share divided by D, mod q.
fn first_part_mod_q(g: &Group, x: &piece::Long) -> Wiped<Vec<Poly>> {
    let inverse = power(share::scale(&g.row) as u32, mldsa::Q - 2);
    // The first part goes to reduce in a wiped copy, so that no freed block holds the share.
    let first = Wiped::new(x[..L].to_vec());
    let mut out = piece::reduce(&first.0);
    piece::scale_by(&mut out.0, inverse);
    out
}

/// A draw of the shape for the group at place m of the list of groups, under its key and the salt.
fn noise(shape: &Shape, key: &Key, salt: &Digest, m: usize) -> (Wiped<Vector>, bool) {
    piece::draw(shape, &hash::noise(key, salt, m as u64, shape.blocks()).0)
}

/// The noise of a group at place m, of the shape of its size in a family, or else of the shape every.
fn noise_of(g: &Group, every: &Shape, group: Parties, key: &Key, m: usize) -> (Wiped<Vector>, bool) {
    match g.row.estimates.noise_of(group.count_ones() as u16) {
        Some(v) => noise(&piece::shape(v), key, &g.salt, m),
        None => noise(every, key, &g.salt, m),
    }
}

/// Each group that holds i, with the noise of its estimate: a draw under a key that hashes the seeds of all pieces that
/// every member holds, under the salt and the group's place in the list of groups.
fn noises(
    g: &Group,
    i: Party,
    held: &[Parties],
    seeds: &[u8],
) -> Result<Vec<(Parties, Wiped<Vector>)>, Abort> {
    let every = piece::noise_shape(&g.row);
    let (mut out, mut drawn) = (Vec::new(), true);
    let all = crate::family::groups(&g.row);
    // A party subtracts only its own groups' estimates.
    for m in 0..all.len() {
        if sets::has(all[m], i) {
            let (x, good) = noise_of(g, &every, all[m], &common_key(all[m], held, seeds).0, m);
            drawn &= ct::open(good);
            out.push((all[m], x));
        }
    }
    if drawn { Ok(out) } else { Err(Abort::Nobody) }
}
