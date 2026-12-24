//! Cases: what an account is on. A sheet holds the rows of one prover, as parts from a holder's seeds or as public
//! parts, which the engine calls the shadow's.
use crate::Abort;
use crate::Group;
use crate::Profile;
use crate::Share;
use crate::ahead::Ahead;
use crate::audit;
use crate::audit::SUMS;
use crate::audit::Sums;
use crate::audit::Weights;
use crate::batch;
use crate::batch::DESCRIBED;
use crate::batch::Layout;
use crate::batch::Opening;
use crate::batch::Row;
use crate::commit::At;
use crate::draw;
use crate::draw::OfAttempt;
use crate::holder::Holder;
use crate::items;
use crate::items::Source;
use crate::letter::Reader;
use crate::rebuild;
use crate::rebuild::Wants;
use crate::story;
use crate::story::Bunch;
use crate::story::Item;
use crate::story::Open;
use crate::story::Quarrel;
use crate::story::Story;
use frazil::profile::BOTH;
use frazil::profile::CIRCLE;
use frazil::profile::PLACES;
use frazil::sources;
use frazil::sources::Want;
use moulin_core::fips;
use seed_engine::Set;
use seed_engine::firm::Data;
use seed_engine::firm::Lam;
use seed_engine::firm::account;
use seed_engine::firm::account::Record;
use seed_engine::firm::account::Sent;
use seed_engine::firm::account::Sheet;
use seed_engine::firm::account::Unread;
use seed_engine::firm::dispute::Basic;
use seed_engine::firm::mirror::Mirror;
use seed_engine::firm::tally::Birth;
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::keys::Terms;
use seed_engine::large;
use seed_engine::large::Six;
use seed_engine::lifts;
use seed_engine::program::Check;
use seed_engine::program::Plan;
use seed_engine::program::Ring;
use seed_engine::program::members;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The kinds of cases.
const DISPUTE: u8 = 1;
const LANES: u8 = 2;
pub const AUDIT: u8 = 3;
pub const KEYS: u8 = 4;
pub const CHECK: u8 = 5;
pub const BASIC: u8 = 6;
/// Bytes of stack that a call overwrites when it ends.
const STACK: usize = 1 << 19;

/// The weight of a signer at a slot.
fn weight(terms: &Terms, signers: Set, j: usize, slot: usize) -> K {
    K::embed(terms.small(), terms.small().lagrange_at(signers, j, terms.slot(slot)))
}

/// The left and right factors of a row and its linear part.
type Line = (Data, Data, Data);

/// The row of each ring. That modulo P is there if it has elements.
fn both(mut sheet: Sheet, k: &Line, p: &Line, wide: bool) -> Result<Sheet, Abort> {
    sheet.row(Ring::K, &k.0, &k.1, &k.2)?;
    if wide {
        sheet.row(Ring::Large6, &p.0, &p.1, &p.2)?;
    }
    Ok(sheet)
}

/// The first byte of a case and its source.
fn head(kind: u8, source: &Source) -> Vec<u8> {
    let mut out = vec![kind];
    out.extend_from_slice(&source.birth.encode());
    out
}

/// The public parts of T(c) plus the mask at all masked positions.
fn numbers_told(story: &Story) -> Vec<u64> {
    let mut out = Vec::new();
    for i in 0..story.hashes.len() {
        let x = &story.positions[i];
        out.push(rebuild::number_told(&story.hashes[i], &x.shown, x.told.shown));
    }
    out
}

/// The public parts of the rows of a dispute: right factors in both rings, and the linear part modulo P.
struct Shadow {
    right: Vec<K>,
    gaps: Vec<Six>,
    p: Six,
}

impl Shadow {
    /// Adds a bunch, whose weights modulo P start this slice.
    fn add(&mut self, (p, story): (&Profile, &Story), b: &Bunch, weights: &[Six], (told, by): (&[u64], u64)) {
        if b.kind == story::KEYS {
            self.right.extend_from_slice(&[K::decode(&story.shown[..32]), K::decode(&story.shown[32..])]);
        } else if b.kind == story::BODY {
            let cell = p.first_cell(story.numbers[b.position]);
            self.right.push(K([(story.positions[b.position].told.kept >> cell) as u64 & 1, 0, 0, 0]));
        } else if b.kind == story::MASK {
            self.p = self.p.plus(&weights[0].scale(large::mul(by, told[b.position])));
        }
        for i in b.position..if b.kind == story::KEEPERS { b.end } else { 0 } {
            self.gaps.push(Six::embed(large::sub(told[i], story.numbers[i])));
        }
    }

    /// The same for all bunches.
    fn add_all(&mut self, (p, story): (&Profile, &Story), bunches: &[Bunch], weights: &[Six], by: u64) {
        let (told, mut at) = (numbers_told(story), 0);
        for b in 0..bunches.len() {
            self.add((p, story), &bunches[b], &weights[at..], (&told, by));
            at += bunches[b].count * story::over_p(bunches[b].kind) as usize;
        }
    }
}

/// Adds the sketches of j, with the sign of each pair.
fn sketched(sketches: &Open, (others, j): (&[usize], usize), mut k: K, mut p: Six) -> (K, Six) {
    for o in 0..others.len() {
        k = k.plus(&sketches.k[o]);
    }
    for o in 0..sketches.p.len() {
        p = if j < others[o] { p.plus(&sketches.p[o]) } else { p.minus(&sketches.p[o]) };
    }
    (k, p)
}

/// The case and the shadow's sheet on the rows of holder j in a dispute, from its open elements and its sketches (by
/// other signer, rising).
pub fn dispute(
    (group, terms, j): (&Group, &Terms, usize),
    (story, q): (&Story, &Quarrel),
    sent: &Open,
    sketches: &Open,
) -> Result<(Vec<u8>, Sheet), Abort> {
    let (bunches, others) = (story.bunches(group, q.height), members(story.signers & !(1 << j)));
    let counts = story::counts(&bunches);
    let fits = [sent.k.len(), sent.p.len()] == counts && sketches.k.len() == others.len();
    if !fits || sketches.p.len() != others.len() * (counts[1] > 0) as usize || (story.signers >> j) & 1 == 0 {
        return Err(Abort::Order);
    }
    let (weights, by) = (q.weights(counts), large::lagrange(story.signers, j));
    let (k, minus) = sent.under(&weights);
    let mut x = Shadow { right: Vec::new(), gaps: Vec::new(), p: Six::default().minus(&minus) };
    x.add_all((&group.profile, story), &bunches, &weights.p, by);
    let (k, p) = sketched(sketches, (&others, j), k, x.p);
    let over_k = (Data::K(vec![K::ZERO; x.right.len()]), Data::K(x.right), Data::K(vec![k]));
    let over_p = (Data::Large(vec![Six::default(); x.gaps.len()]), Data::Large(x.gaps), Data::Large(vec![p]));
    let (sheet, mut case) =
        (both(Sheet::new(terms, j, None), &over_k, &over_p, counts[1] > 0)?, vec![DISPUTE]);
    case.extend_from_slice(&story.encode(q));
    Ok((case, sheet))
}

/// Appends the key of a keeper and its blinds at the positions of a bunch.
fn keeper_wants(story: &Story, b: &Bunch, keeper: usize, out: &mut Vec<(usize, Want)>) {
    let (at, kit) = story.positions[b.position].kit;
    out.push((at, Want { block: sources::keeper_key(kit, keeper), slot: 0, owner: 1 << keeper }));
    for i in b.position..b.end {
        let (at, kit) = story.positions[i].kit;
        out.push((at, Want { block: sources::keeper_blind(kit, keeper), slot: 0, owner: 0 }));
    }
}

/// Appends what term number l of a bunch reads, toward signer j.
fn want(story: &Story, b: &Bunch, (l, j): (usize, usize), out: &mut Wants) {
    let ((coin, index), owner) = (story.coin, 1 << j);
    if b.kind == story::COIN {
        out.k.push((coin, Want { block: sources::coin(index) + 2 * l, slot: 0, owner: 0 }));
    } else if b.kind == story::KEYS {
        let block = sources::coin_key(index, j);
        out.k.push((coin, Want { block, slot: 0, owner }));
        out.k.push((coin, Want { block: block + 2, slot: 0, owner: 0 }));
        out.k.push((coin, Want { block: block + 4, slot: 0, owner: 0 }));
    } else if b.kind == story::BODY {
        let (at, kit) = story.positions[b.position].kit;
        let (block, slot) = (sources::seed(kit, j), story.sources[at].slot(kit));
        out.k.push((at, Want { block, slot, owner }));
        out.k.push((at, Want { block: block + 2, slot, owner }));
    } else if b.kind == story::KEEPERS {
        keeper_wants(story, b, j, &mut out.p);
    }
}

/// The same for all terms of a bunch.
fn want_all(story: &Story, b: &Bunch, all: &[usize], out: &mut Wants) {
    for l in 0..b.count {
        want(story, b, (l, all[l]), out);
    }
}

/// The whole values that the terms of these bunches read, in their order.
fn wants(story: &Story, bunches: &[Bunch]) -> Wants {
    let (all, mut out) = (members(story.signers), Wants::default());
    for b in 0..bunches.len() {
        want_all(story, &bunches[b], &all, &mut out);
    }
    out
}

/// Whether a set holds all provers.
fn within(set: Set, provers: &[usize]) -> bool {
    let mut out = true;
    for i in 0..provers.len() {
        out &= (set >> provers[i]) & 1 == 1;
    }
    out
}

/// The attempts and the kits of all positions.
fn items(story: &Story) -> (Vec<Item>, Vec<Item>) {
    let (mut attempts, mut kits) = (Vec::new(), Vec::new());
    for i in 0..story.positions.len() {
        attempts.push(story.positions[i].attempt);
        kits.push(story.positions[i].kit);
    }
    (attempts, kits)
}

/// The cell that each open body reads.
fn cells(p: &Profile, story: &Story, height: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for i in 0..height {
        out.push(p.first_cell(story.numbers[i]));
    }
    out
}

/// A holder's parts of the rows of a dispute, less the weight of the prover.
struct Parts {
    /// Left factors with their slots, right factors, and linear parts by slot.
    left: Vec<K>,
    slots: Vec<usize>,
    right: Vec<K>,
    linear: Vec<K>,
    /// The same modulo P.
    blinds: Vec<Six>,
    gaps: Vec<Six>,
    rest: Six,
    /// The weights and the points that were read, over K and modulo P.
    weights: [usize; 2],
    points: [usize; 2],
}

impl Drop for Parts {
    fn drop(&mut self) {
        self.left.zeroize();
        self.right.zeroize();
        self.linear.zeroize();
        self.blinds.zeroize();
        self.gaps.zeroize();
        self.rest.zeroize();
    }
}

impl Parts {
    fn new(room: usize, slots: usize) -> Parts {
        Parts {
            left: Vec::with_capacity(room),
            slots: Vec::new(),
            right: Vec::with_capacity(room),
            linear: vec![K::ZERO; slots],
            blinds: Vec::with_capacity(room),
            gaps: Vec::with_capacity(room),
            rest: Six::default(),
            weights: [0; 2],
            points: [0; 2],
        }
    }

    /// Adds the products over K of a bunch, and gives the slot of its terms.
    fn factors(&mut self, story: &Story, b: &Bunch, k: &[K], bits: &[K]) -> usize {
        if b.kind == story::KEYS {
            self.left.extend_from_slice(&[K::ZERO; 2]);
            self.right.extend_from_slice(&k[..2]);
            self.slots.extend_from_slice(&[0, 0]);
            0
        } else if b.kind == story::BODY {
            let (at, kit) = story.positions[b.position].kit;
            let slot = story.sources[at].slot(kit);
            self.left.push(K::ZERO);
            self.right.push(bits[b.position]);
            self.slots.push(slot);
            slot
        } else {
            0
        }
    }

    /// Adds those modulo P.
    fn guards(&mut self, b: &Bunch, numbers: &[u64]) {
        for i in b.position..if b.kind == story::KEEPERS { b.end } else { 0 } {
            self.blinds.push(Six::default());
            self.gaps.push(Six::embed(numbers[i]));
        }
    }

    /// Adds a term over K, whose each points start this slice.
    fn term(&mut self, w: &K, k: &[K], (first, each, slot): (usize, usize, usize)) {
        self.linear[slot] = self.linear[slot].plus(&w.times(&k[0]));
        for i in 1..each {
            self.left[first + i - 1] = self.left[first + i - 1].plus(&w.times(&k[i]));
        }
    }

    /// Adds the term for a keeper, whose points start this slice.
    fn keeper(&mut self, w: &Six, p: &[Six], (from, len): (usize, usize)) {
        self.rest = self.rest.plus(&w.times(&p[0]));
        for i in 0..len {
            self.blinds[from + i] = self.blinds[from + i].plus(&w.times(&p[1 + i]));
        }
    }

    /// Adds the next element over K.
    fn next_k(&mut self, weights: &[K], k: &[K], (first, each, slot): (usize, usize, usize)) {
        let (w, at) = (weights[self.weights[0]], self.points[0]);
        self.term(&w, &k[at..], (first, each, slot));
        self.points[0] = at + each;
        self.weights[0] += 1;
    }

    /// Adds the next element modulo P.
    fn next_p(&mut self, b: &Bunch, weights: &[Six], (p, numbers): (&[Six], &[u64]), from: usize) {
        let (w, at) = (weights[self.weights[1]], self.points[1]);
        if b.kind == story::MASK {
            self.rest = self.rest.plus(&w.scale(numbers[b.position]));
        } else {
            self.keeper(&w, &p[at..], (from, b.end - b.position));
            self.points[1] = at + 1 + b.end - b.position;
        }
        self.weights[1] += 1;
    }

    /// Adds a bunch.
    fn add(
        &mut self,
        (story, b): (&Story, &Bunch),
        weights: &Open,
        (k, bits): (&[K], &[K]),
        (p, numbers): (&[Six], &[u64]),
    ) {
        let (first, from) = (self.left.len(), self.blinds.len());
        let slot = self.factors(story, b, k, bits);
        let each = 1 + self.left.len() - first;
        self.guards(b, numbers);
        for _ in 0..b.count {
            if story::over_p(b.kind) {
                self.next_p(b, &weights.p, (p, numbers), from);
            } else {
                self.next_k(&weights.k, k, (first, each, slot));
            }
        }
    }

    /// Adds all bunches.
    fn add_all(
        &mut self,
        (story, bunches): (&Story, &[Bunch]),
        weights: &Open,
        (k, bits): (&[K], &[K]),
        (p, numbers): (&[Six], &[u64]),
    ) {
        for i in 0..bunches.len() {
            self.add((story, &bunches[i]), weights, (k, bits), (p, numbers));
        }
    }

    /// The left factors over K under the weights of prover j.
    fn left_at(&self, terms: &Terms, signers: Set, j: usize) -> Vec<K> {
        let mut out = self.left.to_vec();
        for t in 0..self.slots.len() {
            out[t] = out[t].times(&weight(terms, signers, j, self.slots[t]));
        }
        out
    }

    /// The linear part over K, added to the sum of masks.
    fn linear_at(&self, terms: &Terms, signers: Set, j: usize, mut sum: K) -> K {
        for s in 0..terms.slots {
            sum = sum.plus(&self.linear[s].times(&weight(terms, signers, j, s)));
        }
        sum
    }

    /// The left factors modulo P under a weight.
    fn blinds_at(&self, by: u64) -> Vec<Six> {
        let mut out = self.blinds.to_vec();
        for t in 0..out.len() {
            out[t] = out[t].scale(by);
        }
        out
    }

    /// The sheet on prover j, with its sums of masks.
    fn sheet(
        &self,
        keys: &Keys,
        (signers, j): (Set, usize),
        (k, p): (&K, &Six),
        wide: bool,
    ) -> Result<Sheet, Abort> {
        let (terms, by) = (&keys.terms, large::lagrange(signers, j));
        let (left, linear) = (self.left_at(terms, signers, j), self.linear_at(terms, signers, j, *k));
        let over_k = (Data::K(left), Data::K(self.right.to_vec()), Data::K(vec![linear]));
        let rest = p.plus(&self.rest.scale(by));
        let over_p =
            (Data::Large(self.blinds_at(by)), Data::Large(self.gaps.to_vec()), Data::Large(vec![rest]));
        both(Sheet::new(terms, j, Some(keys)), &over_k, &over_p, wide)
    }

    /// The sheets on all provers.
    fn sheets(
        &self,
        keys: &Keys,
        (signers, provers): (Set, &[usize]),
        (k, p): (&[K], &[Six]),
        wide: bool,
    ) -> Result<Vec<Sheet>, Abort> {
        let (mut out, mut fault) = (Vec::with_capacity(provers.len()), None);
        for i in 0..provers.len() {
            if fault.is_none() {
                match self.sheet(keys, (signers, provers[i]), (&k[i], &p[i]), wide) {
                    Ok(sheet) => out.push(sheet),
                    Err(why) => fault = Some(why),
                }
            }
        }
        match fault {
            Some(why) => Err(why),
            None => Ok(out),
        }
    }
}

fn disputed((share, keys): (&Share, &Keys), b: &[u8], provers: &[usize]) -> Result<Vec<Sheet>, Abort> {
    let (story, q) = Story::decode(share.group(), b)?;
    let bunches = story.bunches(share.group(), q.height);
    if !within(story.signers, provers) {
        return Err(Abort::Order);
    }
    let (counts, (attempts, kits)) = (story::counts(&bunches), items(&story));
    let cells = cells(&share.group().profile, &story, q.height);
    let (weights, (k, p)) = (q.weights(counts), wants(&story, &bunches).expand(keys, &story.sources));
    let numbers = rebuild::numbers((share, keys), &story.sources, (&attempts, &kits), &story.hashes);
    let bits = rebuild::verdicts((share, keys), &story.sources, &kits[..q.height], &cells)?;
    let masks = rebuild::masks(keys, &q, story.signers, provers);
    let mut parts = Parts::new(2 + story.positions.len(), keys.terms.slots);
    parts.add_all((&story, &bunches), &weights, (&k, &bits), (&p, &numbers));
    parts.sheets(keys, (story.signers, provers), (&masks.0, &masks.1), counts[1] > 0)
}

/// The same on the sums that j has sent in (Z1), for a position and the coordinator's bytes.
pub fn lanes(
    (group, terms, j): (&Group, &Terms, usize),
    story: &Story,
    (position, late): (usize, &[u8]),
    sums: &[F],
) -> Result<(Vec<u8>, Sheet), Abort> {
    let Some(d) = story.sent_under(position) else { return Err(Abort::Order) };
    let ((source, index), mut rows, mut sheet) =
        (story.positions[position].attempt, Vec::new(), Sheet::new(terms, j, None));
    if late.len() != 32 || sums.len() != group.profile.lanes() {
        return Err(Abort::Order);
    }
    for s in 0..sums.len() {
        rows.push(F::ZERO.minus(&sums[s]));
    }
    sheet.plain(Ring::F, sums.len(), &Data::F(rows))?;
    let mut case = vec![LANES, index as u8, position as u8];
    case.extend_from_slice(&story.hashes[position]);
    case.extend_from_slice(&d);
    case.extend_from_slice(late);
    case.extend_from_slice(&story.sources[source].birth.encode());
    Ok((case, sheet))
}

/// A source, from the next bytes. Order unless all provers are among its preparers.
fn source(group: &Group, b: &[u8], r: &mut Reader, provers: &[usize]) -> Result<Source, Abort> {
    let out = Source::new(group, Birth::decode(&group.kid, &group.setup, r.take(b, Source::BYTES)?)?)?;
    if within(out.preparers(), provers) { Ok(out) } else { Err(Abort::Order) }
}

/// A holder's empty sheets on these provers.
fn blank(keys: &Keys, provers: &[usize]) -> Vec<Sheet> {
    let mut out = Vec::with_capacity(provers.len());
    for i in 0..provers.len() {
        out.push(Sheet::new(&keys.terms, provers[i], Some(keys)));
    }
    out
}

/// Its sheets with the same count rows on each.
fn plain(
    keys: &Keys,
    provers: &[usize],
    (ring, count): (Ring, usize),
    rows: &Data,
) -> Result<Vec<Sheet>, Abort> {
    let (mut out, mut result) = (blank(keys, provers), Ok(()));
    for i in 0..out.len() {
        if result.is_ok() {
            result = out[i].plain(ring, count, rows);
        }
    }
    result?;
    Ok(out)
}

fn summed((share, keys): (&Share, &Keys), b: &[u8], provers: &[usize]) -> Result<Vec<Sheet>, Abort> {
    let (group, mut r, mut hash) = (share.group(), Reader(0), [0; 48]);
    let (index, position) = (r.number(b, 1)?, r.number(b, 1)?);
    hash.copy_from_slice(r.take(b, 48)?);
    let (d, late) = (r.digest(b)?, r.take(b, 32)?);
    let source = source(group, b, &mut r, provers)?;
    r.end(b)?;
    if index >= source.order.attempts {
        return Err(Abort::Order);
    }
    let drawn = draw::items(keys, &group.profile, (&source.rid, source.slots), &[index], &[]).0;
    let places = draw::response(share.points().0, &fips::ball(&hash), &drawn[0].lanes);
    let weights = story::bundle_weights(group, &d, position, late);
    let sums = Data::F(story::lane_sums(group, &weights, &places));
    plain(keys, provers, (Ring::F, sums.f().len()), &sums)
}

/// The digest by which a case names what comes beside it.
fn beside(b: &[u8]) -> Digest {
    hash::digest("frazil-robust/beside", &[b])
}

/// The descriptions that came beside a case. A preparer gets none, and takes them from memory.
fn told(source: &Source, these: &[usize], more: &[u8], memory: Option<&Ahead>) -> Vec<u8> {
    let Some(ahead) = memory else { return more.to_vec() };
    if more.is_empty() && ahead.source.rid == source.rid { ahead.described(these) } else { more.to_vec() }
}

/// The rows of (A2) for one attempt.
fn audit_rows(sheet: &mut Sheet, x: &Sums) -> Result<(), Abort> {
    sheet.plain_in(17, 17, SUMS, &x.x[0])?;
    sheet.plain_in(17, 17, SUMS, &x.x[1])?;
    sheet.plain(Ring::F, 1, &Data::F(vec![x.mu]))?;
    sheet.plain(Ring::K, 1, &Data::K(vec![x.keys]))
}

/// Subtracts the points that were sent from the public parts.
fn less(x: &mut Sums, sent: &Sums) {
    rebuild::subtract(&mut x.x[0], &sent.x[0]);
    rebuild::subtract(&mut x.x[1], &sent.x[1]);
    (x.mu, x.keys) = (F::ZERO.minus(&sent.mu), sent.keys);
}

/// The shadow's rows of (A2) for one attempt.
fn shadow_rows(
    sheet: &mut Sheet,
    (p, m, source): (&Profile, usize, &Source),
    (last, late): (&Digest, &[u8]),
    (attempt, described): (usize, &[u8]),
    sent: &Sums,
) -> Result<(), Abort> {
    let told = rebuild::nonce_told(m, described)?;
    let keys = vec![K::ZERO; At::new(p, source, attempt).keys().len()];
    let mut x = Weights::new(p, last, attempt, late).sums(&told, &[0; PLACES[0]], &keys);
    less(&mut x, sent);
    audit_rows(sheet, &x)
}

/// The case and the shadow's sheet on the sums that j has sent in (A2), from the last digest of the run, the
/// coordinator's bytes and the audited attempts with their descriptions in a row, which go beside the case.
pub fn sums(
    (group, terms, j): (&Group, &Terms, usize),
    (source, last, late): (&Source, &Digest, &[u8]),
    (set, described): (&[usize], &[u8]),
    sent: &[Sums],
) -> Result<(Vec<u8>, Sheet), Abort> {
    let (mut sheet, m, mut result) = (Sheet::new(terms, j, None), terms.small().m, Ok(()));
    if sent.len() != set.len() || described.len() != DESCRIBED * set.len() || late.len() != 32 {
        return Err(Abort::Order);
    }
    for i in 0..set.len() {
        if result.is_ok() {
            let this = (set[i], &described[DESCRIBED * i..DESCRIBED * (i + 1)]);
            result = shadow_rows(&mut sheet, (&group.profile, m, source), (last, late), this, &sent[i]);
        }
    }
    result?;
    let mut case = head(AUDIT, source);
    case.extend_from_slice(last);
    case.extend_from_slice(late);
    case.extend_from_slice(&beside(described));
    case.extend_from_slice(&audit::put_set(source.order.attempts, set));
    Ok((case, sheet))
}

/// The keys of these attempts.
fn keys_of(group: &Group, source: &Source, set: &[usize]) -> Vec<Want> {
    let mut out = Vec::new();
    for i in 0..set.len() {
        out.extend_from_slice(&At::new(&group.profile, source, set[i]).keys());
    }
    out
}

/// The rows of (A2) for one attempt, on all sheets.
fn audit_all(sheets: &mut [Sheet], x: &Sums) -> Result<(), Abort> {
    let mut result = Ok(());
    for i in 0..sheets.len() {
        if result.is_ok() {
            result = audit_rows(&mut sheets[i], x);
        }
    }
    result
}

/// The same for all audited attempts, from the parts of their nonces, their sources and the points of their keys.
fn audit_each(
    sheets: &mut [Sheet],
    (p, set): (&Profile, &[usize]),
    (last, late): (&Digest, &[u8]),
    x: &[Zeroizing<Vec<u64>>],
    (drawn, keys): (&[OfAttempt], &[K]),
) -> Result<(), Abort> {
    let mut result = Ok(());
    for a in 0..set.len() {
        if result.is_ok() {
            let each = keys.len() / set.len();
            let these = &keys[each * a..each * (a + 1)];
            result =
                audit_all(sheets, &Weights::new(p, last, set[a], late).sums(&x[a], &drawn[a].mask, these));
        }
    }
    result
}

fn audited(
    (share, keys): (&Share, &Keys),
    (b, more, memory): (&[u8], &[u8], Option<&Ahead>),
    provers: &[usize],
) -> Result<Vec<Sheet>, Abort> {
    let (p, mut r) = (&share.group().profile, Reader(0));
    let source = source(share.group(), b, &mut r, provers)?;
    let (last, late, named) = (r.digest(b)?, r.take(b, 32)?, r.digest(b)?);
    let set = audit::take_set(source.order.attempts, r.rest(b))?;
    let more = told(&source, &set, more, memory);
    if named != beside(&more) {
        return Err(Abort::Malformed);
    }
    let x = rebuild::nonces((share, keys), &source, (&set, &more), memory)?;
    let drawn = draw::items(keys, p, (&source.rid, source.slots), &set, &[]).0;
    let points = sources::expand(keys, &source.rid, &keys_of(share.group(), &source, &set), &[]);
    let mut out = blank(keys, provers);
    audit_each(&mut out, (p, &set), (&last, late), &x, (&drawn, &points.k))?;
    Ok(out)
}

/// The same on the points of single keys that j has sent for the audited attempts.
pub fn keys(
    (group, terms, j): (&Group, &Terms, usize),
    source: &Source,
    set: &[usize],
    sent: &[K],
) -> Result<(Vec<u8>, Sheet), Abort> {
    let mut sheet = Sheet::new(terms, j, None);
    if sent.len() != keys_of(group, source, set).len() {
        return Err(Abort::Order);
    }
    sheet.plain(Ring::K, sent.len(), &Data::K(sent.to_vec()))?;
    let mut case = head(KEYS, source);
    case.extend_from_slice(&audit::put_set(source.order.attempts, set));
    Ok((case, sheet))
}

fn single((share, keys): (&Share, &Keys), b: &[u8], provers: &[usize]) -> Result<Vec<Sheet>, Abort> {
    let mut r = Reader(0);
    let source = source(share.group(), b, &mut r, provers)?;
    let set = audit::take_set(source.order.attempts, r.rest(b))?;
    let mut points = sources::expand(keys, &source.rid, &keys_of(share.group(), &source, &set), &[]);
    let points = Data::K(core::mem::take(&mut points.k));
    plain(keys, provers, (Ring::K, points.k().len()), &points)
}

/// The m planes of x for the count attempts of a slot.
fn planes(x: &[Zeroizing<Vec<u64>>], (slots, slot): (usize, usize), m: usize, count: usize) -> Vec<u64> {
    let mut out = vec![0; m * BOTH * count];
    for k in 0..m * count {
        let (a, c) = (slots * (k % count) + slot, k / count);
        out[BOTH * k..BOTH * (k + 1)].copy_from_slice(&x[a][BOTH * c..BOTH * (c + 1)]);
    }
    out
}

/// Writes minus one plane of r.
fn negate(out: &mut [u64], r: &[u64]) {
    for i in 0..out.len() {
        out[i] = r[i].wrapping_neg();
    }
}

/// The same planes of minus r.
fn minus(drawn: &[OfAttempt], (slots, slot): (usize, usize), m: usize, count: usize) -> Vec<u64> {
    let mut out = vec![0; m * 256 * count];
    for k in 0..m * count {
        let (a, c) = (slots * (k % count) + slot, k / count);
        negate(&mut out[256 * k..256 * (k + 1)], &drawn[a].r[256 * c..]);
    }
    out
}

/// Gives the wires of the run for u in a slot, at a shadow.
fn fill_shadow(mirror: &mut Mirror, row: Row, at: (usize, usize), m: usize, x: &[Zeroizing<Vec<u64>>]) {
    let count = mirror.plan().count(row.minus) / 256;
    mirror.give_wide(row.x, planes(x, at, m, count));
    mirror.give_wide(row.minus, vec![0; m * 256 * count]);
    mirror.give_wide(row.key, vec![0; m * BOTH]);
}

/// The same at a holder, with r and the key.
fn fill_holder(
    mirror: &mut Mirror,
    (row, at, m): (Row, (usize, usize), usize),
    x: &[Zeroizing<Vec<u64>>],
    (drawn, key): (&[OfAttempt], &[u64]),
) {
    let (count, held) = (mirror.plan().count(row.minus) / 256, mirror.plan().held(17));
    let (mut nonces, mut masks) = (planes(x, at, m, count), minus(drawn, at, m, count));
    lifts::cut(&mut nonces, held);
    lifts::cut(&mut masks, held);
    mirror.give_wide(row.x, nonces);
    mirror.give_wide(row.minus, masks);
    mirror.give_wide(row.key, key.to_vec());
}

/// What gives the sheets on a run for u. These are large, so they are formed one at a time.
pub struct Rows {
    terms: Terms,
    mirror: Mirror,
    record: Record,
    rid: Digest,
    check: Check,
}

impl Rows {
    /// The sheet on prover j, at a holder with its keys or from the messages that were sent.
    pub fn sheet<S: Sent>(&mut self, j: usize, keys: Option<&Keys>, sent: &S) -> Result<Sheet, Abort> {
        ct::wiped!(STACK, {
            let mut out = Sheet::new(&self.terms, j, keys);
            out.check(keys, &mut self.mirror, (&[self.rid], &self.record), sent, self.check)?;
            Ok(out)
        })
    }
}

/// The public parts of count nonces, from their descriptions in a row.
fn nonces_told(m: usize, described: &[u8], count: usize) -> Result<Vec<Zeroizing<Vec<u64>>>, Abort> {
    let (mut out, mut fault) = (Vec::new(), None);
    for a in 0..count {
        if fault.is_none() {
            match rebuild::nonce_told(m, &described[DESCRIBED * a..DESCRIBED * (a + 1)]) {
                Ok(x) => out.push(x),
                Err(why) => fault = Some(why),
            }
        }
    }
    match fault {
        Some(why) => Err(why),
        None => Ok(out),
    }
}

/// The case on all that the preparers have sent in the run for u, after its check has failed, and its public rows. It
/// takes the last digest of the batch and the descriptions of all its nonces in a row, which go beside the case.
pub fn check<S: Sent>(
    terms: &Terms,
    (source, digest): (&Source, &Digest),
    described: &[u8],
    sent: &S,
) -> Result<(Vec<u8>, Rows), Abort> {
    let ((opening, plan), m) = (Opening::new(terms, source)?, terms.small().m);
    let (mut mirror, record) = sent.shadow(plan.last_tally().0)?;
    if described.len() != DESCRIBED * source.order.attempts {
        return Err(Abort::Order);
    }
    let x = nonces_told(m, described, source.order.attempts)?;
    for slot in 0..opening.rows.len() {
        fill_shadow(&mut mirror, opening.rows[slot], (source.slots, slot), m, &x);
    }
    let mut case = head(CHECK, source);
    case.extend_from_slice(digest);
    case.extend_from_slice(&beside(described));
    case.extend_from_slice(&record.encode());
    Ok((case, Rows { terms: *terms, mirror, record, rid: source.rid, check: opening.check }))
}

/// The set of these holders.
fn set_of(provers: &[usize]) -> Set {
    let mut set = 0;
    for i in 0..provers.len() {
        set |= 1 << provers[i];
    }
    set
}

fn checked(
    (share, keys): (&Share, &Keys),
    (b, more, memory): (&[u8], &[u8], Option<&Ahead>),
    provers: &[usize],
) -> Result<Rows, Abort> {
    let mut r = Reader(0);
    let source = source(share.group(), b, &mut r, provers)?;
    let (digest, named) = (r.digest(b)?, r.digest(b)?);
    let ((record, len), (opening, plan)) = (Record::decode(r.rest(b))?, Opening::new(&keys.terms, &source)?);
    let (all, m) = (items::upto(source.order.attempts), keys.terms.small().m);
    let more = told(&source, &all, more, memory);
    if len != r.rest(b).len() || named != beside(&more) || record.done() != plan.last_tally().0 {
        return Err(Abort::Malformed);
    }
    if record.views[0] != batch::name(share.group(), &source, &digest) {
        return Err(Abort::Order);
    }
    let x = rebuild::nonces((share, keys), &source, (&all, &more), memory)?;
    let mut mirror = Mirror::holder(plan);
    let drawn = draw::items(keys, &share.group().profile, (&source.rid, source.slots), &all, &[]).0;
    for slot in 0..opening.rows.len() {
        let at = (opening.rows[slot], (source.slots, slot), m);
        fill_holder(&mut mirror, at, &x, (&drawn, &share.points().1[slot]));
    }
    mirror.serve(set_of(provers));
    Ok(Rows { terms: keys.terms, mirror, record, rid: source.rid, check: opening.check })
}

/// The nine bytes that name a basic row of a dead batch: its kind and two numbers.
pub fn ask(row: Basic) -> Vec<u8> {
    let (kind, a, b) = match row {
        Basic::Join => (0, 0, 0),
        Basic::Word(ring) => (1, (ring != Ring::K) as usize, 0),
        Basic::Lane(w, lane) => (2, w.number(), lane),
        Basic::Carried(_, number) => (3, number, 0),
    };
    let mut out = vec![kind];
    out.extend_from_slice(&(a as u32).to_le_bytes());
    out.extend_from_slice(&(b as u32).to_le_bytes());
    out
}

/// The lane of a wire that is drawn or the low bit of a drawn one.
fn lane(plan: &Plan, number: usize, lane: usize) -> Result<Basic, Abort> {
    match plan.basic(number, lane) {
        Some((w, _, None)) => Ok(Basic::Lane(w, lane)),
        _ => Err(Abort::Order),
    }
}

/// The row from the next bytes. Carried value number n is the scaled mask of kit n.
pub fn row(source: &Source, plan: &Plan, bytes: &[u8], r: &mut Reader) -> Result<Basic, Abort> {
    let (kind, a, b) = (r.number(bytes, 1)?, r.number(bytes, 4)?, r.number(bytes, 4)?);
    let rings = plan.last_tally().1;
    if kind == 0 && a + b == 0 {
        Ok(Basic::Join)
    } else if kind == 1 && a < rings.len() && b == 0 {
        Ok(Basic::Word(rings[a]))
    } else if kind == 2 {
        lane(plan, a, b)
    } else if kind == 3 && a < source.order.kits && b == 0 {
        Ok(Basic::Carried(Ring::Z(CIRCLE), a))
    } else {
        Err(Abort::Order)
    }
}

/// The digest before the commit of the last tally of a batch, or zeros before this round.
pub fn last(plan: &Plan, views: &[Digest]) -> Digest {
    let round = plan.last_tally().0;
    if views.len() >= round { views[round - 1] } else { [0; 64] }
}

/// The row on one value modulo 2^n, in the last ring of the tally if it lies over a power of two.
fn lowered(sheet: &mut Sheet, plan: &Plan, n: usize, x: &Data) -> Result<(), Abort> {
    let rings = plan.last_tally().1;
    match rings.last() {
        Some(&Ring::L(bits)) => sheet.plain_in(plan.held(n), bits, 1, x.wide()),
        _ => sheet.plain(Ring::Z(n), 1, x),
    }
}

/// The row on one value of a ring.
fn value_row(sheet: &mut Sheet, plan: &Plan, ring: Ring, x: Option<&Data>) -> Result<(), Abort> {
    let Some(x) = x else { return Err(Abort::Order) };
    match ring {
        Ring::Z(n) => lowered(sheet, plan, n, x),
        _ => sheet.plain(ring, 1, x),
    }
}

/// The row of a basic wire on one value, or that of a word.
fn basic_row(
    sheet: &mut Sheet,
    keys: Option<&Keys>,
    (source, plan, last): (&Source, &Plan, &Digest),
    row: Basic,
    x: Option<&Data>,
) -> Result<(), Abort> {
    let ((round, rings), all, rid) = (plan.last_tally(), source.preparers(), &source.rid);
    match row {
        Basic::Join => sheet.word(keys, (rid, 0, rid), (all, &[Ring::K], Ring::K), x),
        Basic::Word(ring) => sheet.word(keys, (rid, round, last), (all, &rings, ring), x),
        Basic::Lane(w, lane) => match plan.basic(w.number(), lane) {
            Some(found) => value_row(sheet, plan, found.1, x),
            None => Err(Abort::Order),
        },
        Basic::Carried(ring, _) => value_row(sheet, plan, ring, x),
    }
}

/// The bytes that fix the points of the wire of a lane, whatever number a build gives it. Other rows have none.
fn origin(plan: &Plan, row: Basic) -> Vec<u8> {
    match row {
        Basic::Lane(w, _) => plan.origin(w),
        _ => Vec::new(),
    }
}

/// Order unless the next bytes are the origin that this build gives the row, since one veil would else cover two wires.
fn same_origin(plan: &Plan, row: Basic, b: &[u8], r: &mut Reader) -> Result<(), Abort> {
    let own = origin(plan, row);
    let told = r.take(b, own.len())?;
    let none = own.is_empty() && matches!(row, Basic::Lane(..));
    if none || told != &own[..] { Err(Abort::Order) } else { Ok(()) }
}

/// Minus a claim modulo a power of two.
fn negated(claim: &Data) -> Data {
    let (mut wide, mut whole) = (claim.wide().to_vec(), claim.l().to_vec());
    for i in 0..wide.len() {
        wide[i] = wide[i].wrapping_neg();
    }
    for i in 0..whole.len() {
        whole[i] = Lam::ZERO.minus(&whole[i], 32);
    }
    if whole.is_empty() { Data::Wide(wide) } else { Data::L(whole) }
}

/// The case and the shadow's sheet on a claim of j in a dead batch. last is the digest before the commit of the last
/// tally, which only a word reads.
pub fn basic(
    (terms, j): (&Terms, usize),
    (source, plan, last): (&Source, &Plan, &Digest),
    row: Basic,
    claim: &Data,
) -> Result<(Vec<u8>, Sheet), Abort> {
    let (mut sheet, word) = (Sheet::new(terms, j, None), matches!(row, Basic::Word(_)));
    if word || !matches!(claim, Data::Wide(_) | Data::L(_)) {
        basic_row(&mut sheet, None, (source, plan, last), row, Some(claim))?;
    } else {
        basic_row(&mut sheet, None, (source, plan, last), row, Some(&negated(claim)))?;
    }
    let mut case = head(BASIC, source);
    case.extend_from_slice(&ask(row));
    if word {
        case.extend_from_slice(last);
    }
    case.extend_from_slice(&origin(plan, row));
    Ok((case, sheet))
}

/// The planes of the scaled mask of a kit.
fn carried(keys: &Keys, p: &Profile, source: &Source, kit: usize) -> Data {
    let (drawn, mut planes) =
        (draw::items(keys, p, (&source.rid, source.slots), &[], &[kit]).1, Vec::with_capacity(8));
    for c in 0..keys.terms.small().m {
        planes.push(drawn[0].scaled[c] as u64);
    }
    Data::Wide(planes)
}

/// A holder's part of the value under a row. A word has none.
fn part(
    keys: &Keys,
    (p, source, plan): (&Profile, &Source, &Plan),
    row: Basic,
) -> Result<Option<Data>, Abort> {
    match row {
        Basic::Lane(w, lane) => match Mirror::holder(plan.clone()).runs(keys, &[source.rid], &[(w, lane, 1)])
        {
            Some(mut drawn) => Ok(Some(drawn.remove(0))),
            None => Err(Abort::Order),
        },
        Basic::Carried(_, kit) => Ok(Some(carried(keys, p, source, kit))),
        _ => Ok(None),
    }
}

/// The row on all sheets.
fn basic_all(
    sheets: &mut [Sheet],
    keys: &Keys,
    (source, plan, last): (&Source, &Plan, &Digest),
    row: Basic,
    x: &Option<Data>,
) -> Result<(), Abort> {
    let mut result = Ok(());
    for i in 0..sheets.len() {
        if result.is_ok() {
            result = basic_row(&mut sheets[i], Some(keys), (source, plan, last), row, x.as_ref());
        }
    }
    result
}

fn dead((share, keys): (&Share, &Keys), b: &[u8], provers: &[usize]) -> Result<Vec<Sheet>, Abort> {
    let (p, mut r) = (&share.group().profile, Reader(0));
    let source = source(share.group(), b, &mut r, provers)?;
    let plan = Layout::new(p, &keys.terms, &source)?.1;
    let row = row(&source, &plan, b, &mut r)?;
    let last = if matches!(row, Basic::Word(_)) { r.digest(b)? } else { [0; 64] };
    same_origin(&plan, row, b, &mut r)?;
    r.end(b)?;
    let (x, mut out) = (part(keys, (p, &source, &plan), row)?, blank(keys, provers));
    basic_all(&mut out, keys, (&source, &plan, &last), row, &x)?;
    Ok(out)
}

/// The own account on a case.
pub fn prove(
    h: &mut Holder,
    (case, more): (&[u8], &[u8]),
    shadow: Sheet,
    memory: Option<&Ahead>,
) -> Result<Vec<u8>, Abort> {
    let own = held((&h.share, &h.keys), (case, more), &[h.keys.me], memory)?.last(h.keys.me, &h.keys)?;
    #[cfg(feature = "lab")]
    let own = own.without(h.without.1, None);
    account::prove(&mut h.signer, &h.keys, &h.share.group().kid, case, own, shadow)
}

/// A holder's sheets on some provers.
pub enum Sheets {
    Made(Vec<Sheet>),
    Due(Box<Rows>),
}

impl Sheets {
    /// The sheet on prover j, the last one that was not taken.
    pub fn last(&mut self, j: usize, keys: &Keys) -> Result<Sheet, Abort> {
        match self {
            Sheets::Made(all) => all.pop().ok_or(Abort::Order),
            Sheets::Due(rows) => rows.sheet(j, Some(keys), &Unread),
        }
    }
}

/// Whether all provers are among n holders.
fn below(provers: &[usize], n: usize) -> bool {
    let mut out = true;
    for i in 0..provers.len() {
        out &= provers[i] < n;
    }
    out
}

/// The sheets on these provers, from a case, what came beside it and the batch that the holder has in work.
pub fn held(
    (share, keys): (&Share, &Keys),
    (case, more): (&[u8], &[u8]),
    provers: &[usize],
    memory: Option<&Ahead>,
) -> Result<Sheets, Abort> {
    ct::wiped!(STACK, {
        if !below(provers, keys.terms.n) {
            return Err(Abort::Order);
        }
        if case.is_empty() {
            return Err(Abort::Malformed);
        }
        let b = &case[1..];
        match case[0] {
            DISPUTE => Ok(Sheets::Made(disputed((share, keys), b, provers)?)),
            LANES => Ok(Sheets::Made(summed((share, keys), b, provers)?)),
            AUDIT => Ok(Sheets::Made(audited((share, keys), (b, more, memory), provers)?)),
            KEYS => Ok(Sheets::Made(single((share, keys), b, provers)?)),
            CHECK => Ok(Sheets::Due(Box::new(checked((share, keys), (b, more, memory), provers)?))),
            BASIC => Ok(Sheets::Made(dead((share, keys), b, provers)?)),
            _ => Err(Abort::Malformed),
        }
    })
}
