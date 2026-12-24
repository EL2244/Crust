//! The verifier of postings, and a ledger that keeps a sketch in place of the table.

use crate::field::*;
use crate::note::*;
use crate::oracle::*;
use crate::params::*;
use crate::relation::*;
use crate::seed_tree::*;
use crate::signature;
use crate::sigma;
use crate::table::*;
use crate::transcript::*;
use crate::wire::*;
use std::collections::HashSet;
use std::time::Instant;

/// How a set of slots is posted.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Posting {
    /// clear, with F_J
    Clear,
    /// clear, with a contraction of F_J for each input
    Hinted,
    Compressed,
}

/// What a release shows.
pub struct Opened<'a> {
    pub statement: Statement,
    pub sd: Digest,
    delta: Delta,
    q: Vec<[L; LANES]>,
    signatures: Vec<(Digest, &'a [u8])>,
}

impl<'a> Opened<'a> {
    /// Rebuilds hc, l, h, X(h), q and sd.
    pub fn read(p: &Params, r: &mut Reader<'a>, delta: Delta) -> Res<Opened<'a>> {
        let flags = r.int(1)? as usize;
        let mut statement = Statement { sigma: r.words()?, exit: r.int(7)?, ..Default::default() };
        if flags >> 1 > MEMO || statement.exit >> 52 != 0 {
            return Err("out of range");
        }
        statement.memo = r.raw(flags >> 1)?.to_vec();
        let trees = (0..=flags & 1).map(|_| SeedTree::read_opening(r, &delta)).collect::<Res<Vec<_>>>()?;
        let hc: Vec<Digest> = trees.iter().map(|t| t.hc()).collect();
        let (mut q, mut signatures) = (vec![], vec![]);
        for i in 0..2 {
            let (place, tree) = (r.int(1)? as u8, i & flags);
            let (label, pos, c) = (place & 15, place >> 4, r.exts(LANES)?);
            if label as usize >= FAMILY {
                return Err("out of range");
            }
            let l = copy_digest(&hc[tree], label, &c);
            let root = root_from(Name::Note, COPIES.ilog2() as usize, &[pos as usize], &[l], r)?;
            let key = if p.seeded { Some(r.words()?) } else { None };
            if let Some(key) = key {
                signatures.push((key, r.raw(signature::SIGNATURE_BYTES)?));
            }
            let h = nullifier(root, key);
            statement.inputs[i] = (h, pos, x_of(&h));
            q.push(trees[tree].q(&delta, label, &c));
        }
        Ok(Opened { sd: statement.digest(), statement, delta, q, signatures })
    }

    /// Rebuilds ed, checks Delta and fills in Y.
    pub fn link(&self, p: &Params, ch: &Challenges, slot: usize, link: &mut Link) -> Res<Linked> {
        let mut linked = link.challenge(p, ch, slot, &self.sd)?;
        if linked.delta != self.delta {
            if p.checks(Check::Delta) {
                return Err("opened at another Delta");
            }
            linked = Linked::new(p, linked.ed, self.delta, linked.theta);
        }
        let masks = self.statement.masks();
        link.y = [0, 1].map(|i| linked.fingerprint(ch, &self.statement, i, masks.input[i], &self.q[i]));
        Ok(linked)
    }

    pub fn signed(&self, p: &Params, ed: &Digest) -> Res<()> {
        let good = self.signatures.iter().all(|(key, s)| signature::verify(key, ed, s));
        (good || !p.checks(Check::Signature)).then_some(()).ok_or("signature")
    }
}

#[derive(Default)]
pub struct Effect {
    pub nullifiers: Vec<Digest>,
    pub rows: Vec<Row>,
    pub sides: Vec<Side>,
    pub exit: i128,
    /// seconds: releases, states and leaves, signatures, the algebraic checks or Sigma
    pub seconds: [f64; 4],
}

fn read_messages(p: &Params, r: &mut Reader) -> Res<Messages> {
    let mut m = Messages::default();
    for o in 0..MESSAGES {
        m[o] = match o {
            Z => r.fps(p.widths()[o])?.into_iter().map(fp).collect(),
            _ => r.exts(p.widths()[o])?,
        };
    }
    Ok(m)
}

/// Verifies a posting after its header.
fn verify(p: &Params, form: Posting, prefix: &Prefix, sketch: &Sketch, r: &mut Reader) -> Res<Effect> {
    let mut clock = Instant::now();
    let mut lap = || std::mem::replace(&mut clock, Instant::now()).elapsed().as_secs_f64();
    let mut effect = Effect::default();
    let (payee, bits) = (r.words()?, r.raw(p.slots().div_ceil(8))?);
    let set: Vec<usize> = (0..p.slots()).filter(|i| bits[i / 8] >> (i % 8) & 1 == 1).collect();
    if set.is_empty() || bitmap(p.slots(), &set) != bits {
        return Err("set of slots");
    }
    let clear = form != Posting::Compressed;
    let (mut links, mut opened, mut columns, mut messages) = (vec![], vec![], vec![], vec![]);
    for _ in &set {
        let packed = r.raw(DELTA_BYTES)?;
        if pack_delta(&unpack_delta(packed)) != packed {
            return Err("not canonical");
        }
        links.push(Link::read(p, r)?);
        opened.push(Opened::read(p, r, unpack_delta(packed))?);
        let mut column = || Ok((r.fps(5)?.try_into().unwrap(), r.words()?));
        columns.push((0..p.shown).map(|_| column()).collect::<Res<Vec<Column>>>()?);
        if clear {
            messages.push(read_messages(p, r)?);
        }
    }
    effect.seconds[0] = lap();

    let mut linked = vec![];
    let digests = |o: usize| messages.iter().map(|m| message_digest(o, &m[o])).collect();
    let known = Known {
        set: &set,
        statements: opened.iter().map(|o| o.sd).collect(),
        messages: clear.then(|| (0..MESSAGES).map(digests).collect()),
        links: &mut |ch| {
            for (s, &slot) in set.iter().enumerate() {
                linked.push(opened[s].link(p, ch, slot, &mut links[s])?);
            }
            Ok(links.iter().zip(&linked).map(|(a, b)| a.digest(p, b)).collect())
        },
        leaves: &|ch| {
            let of_slot = |s: usize| leaves(&opened[s].sd, p.shown, |i| (ch.positions[i], columns[s][i]));
            let all: Vec<Vec<Digest>> = (0..set.len()).map(of_slot).collect();
            (0..p.shown).map(|i| all.iter().map(|l| l[i]).collect()).collect()
        },
    };
    let session = replay(p, prefix, &payee, known, r)?;
    effect.seconds[1] = lap();

    opened.iter().zip(&linked).try_for_each(|(o, l)| o.signed(p, &l.ed))?;
    effect.seconds[2] = lap();

    let ch = &session.ch;
    let folded_sketch = sketch.fold(p, ch, prefix.rows);
    let true_table = |at: &[L], claim: &[L]| sketch.accepts(&folded_sketch, at, claim) || !p.checks(Check::Sketch);
    let relation = Relation::new(p, ch);
    match form {
        Posting::Clear => {
            let folded = r.exts(1 << p.top_bits)?;
            if !true_table(&[], &folded) {
                return Err("false table");
            }
            for s in 0..set.len() {
                relation.check(&messages[s], &links[s], &linked[s], &columns[s], |_, e| Ok(mle(&folded, e)))?;
            }
        }
        Posting::Hinted => {
            for s in 0..set.len() {
                relation.check(&messages[s], &links[s], &linked[s], &columns[s], |_, e| {
                    let (hint, (low, high)) = (r.exts(1 << (p.top_bits - p.contracted))?, e.split_at(p.contracted));
                    true_table(low, &hint).then(|| mle(&hint, high)).ok_or("false table")
                })?;
            }
        }
        Posting::Compressed => {
            let data =
                |s: usize| sigma::Clear { slot: set[s], link: &links[s], linked: &linked[s], columns: &columns[s] };
            sigma::verify(p, &session, &(0..set.len()).map(data).collect::<Vec<_>>(), r, true_table)?;
        }
    }
    r.finish()?;
    effect.seconds[3] = lap();

    for (o, link) in opened.iter().zip(&links) {
        let masks = o.statement.masks();
        effect.nullifiers.extend(o.statement.inputs.map(|i| i.0));
        effect.exit += o.statement.exit as i128;
        for out in 0..2 {
            let z = |c: usize| link.z[out][c] - masks.output[out][c];
            effect.rows.push([ch.chi[0], ch.chi[1], ch.chi[2], z(0), z(1), z(2)]);
            effect.sides.push(xor_side(p, &link.side[out], &masks.side[out]));
        }
    }
    Ok(effect)
}

/// One operation makes one block.
#[derive(Clone)]
pub struct Ledger {
    /// the allowed parameter sets: of one shape, and all seeded or all unsigned
    pub allowed: Vec<Params>,
    pub sketch: Sketch,
    pub frontier: Frontier,
    pub prefixes: Vec<Prefix>,
    pub nullifiers: HashSet<Digest>,
    pub pool: i128,
}

impl Ledger {
    pub fn new(allowed: Vec<Params>, sketch: Sketch, table: &Table) -> Ledger {
        let alike = |p: &Params| (p.folds, p.top_bits, p.contracted, p.seeded);
        assert!(allowed.iter().all(|p| alike(p) == alike(&allowed[0])));
        let frontier = Frontier::new(table);
        let prefixes = vec![Prefix { height: 0, rows: table.len(), root: frontier.root() }];
        Ledger { allowed, sketch, frontier, prefixes, nullifiers: HashSet::new(), pool: 0 }
    }
    pub fn tip(&self) -> Prefix {
        *self.prefixes.last().unwrap()
    }
    /// The length of the oldest prefix that the next block may name.
    pub fn oldest(&self) -> usize {
        self.prefixes[self.prefixes.len().saturating_sub(WINDOW)].rows
    }
    pub fn block(&mut self, rows: &[Row]) {
        let tip = self.tip();
        self.frontier.append(rows);
        self.prefixes.push(Prefix { height: tip.height + 1, rows: tip.rows + rows.len(), root: self.frontier.root() });
        self.sketch.append(rows, self.oldest());
    }
    pub fn mint(&mut self, mints: &[([L; 3], u64)]) -> Res<Vec<Row>> {
        if mints.iter().any(|m| m.1 >> 52 != 0) || mints.len() > self.sketch.room() {
            return Err("out of range");
        }
        let row = |(a, v): &([L; 3], u64)| {
            let (key, rest) = ([a[0].0, a[0].1, a[1].0, a[1].1], [a[2].0, a[2].1, *v, 0, 0, 0]);
            row_on(a, *v, &challenge_with(Type::Mint, 0, &key, 0, rest, 0).unwrap().triple())
        };
        let rows: Vec<Row> = mints.iter().map(row).collect();
        self.block(&rows);
        self.pool += mints.iter().map(|m| m.1 as i128).sum::<i128>();
        Ok(rows)
    }
    pub fn verify(&self, posting: &[u8]) -> Res<Effect> {
        let mut r = Reader::new(posting);
        let p = self.allowed.get(r.int(1)? as usize).ok_or("parameters")?;
        let forms = [Posting::Clear, Posting::Hinted, Posting::Compressed];
        let form = *forms.get(r.int(1)? as usize).ok_or("form")?;
        if !(if form == Posting::Compressed { p.has_sigma() } else { p.has_clear() }) {
            return Err("form");
        }
        let prefix = self.prefixes.get(r.int(4)? as usize).ok_or("prefix")?;
        if prefix.height + WINDOW <= self.tip().height {
            return Err("expired");
        }
        let effect = verify(p, form, prefix, &self.sketch, &mut r)?;
        let mut seen = HashSet::new();
        if p.checks(Check::Nullifiers)
            && effect.nullifiers.iter().any(|h| self.nullifiers.contains(h) || !seen.insert(h))
        {
            return Err("nullifier used");
        }
        if effect.rows.len() > self.sketch.room() {
            return Err("table full");
        }
        Ok(effect)
    }
    pub fn post(&mut self, posting: &[u8]) -> Res<Effect> {
        let effect = self.verify(posting)?;
        self.block(&effect.rows);
        self.pool -= effect.exit;
        self.nullifiers.extend(&effect.nullifiers);
        Ok(effect)
    }
}
