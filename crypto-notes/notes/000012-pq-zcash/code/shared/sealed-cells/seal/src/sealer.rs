//! The sealer.
use crate::{
    accumulate::{self, Lie},
    batch,
    field::K,
    glue,
    kernels::*,
    layout::*,
    oracle::*,
    program::*,
    seal::*,
    tower::*,
};
use base::Dg;
use prover::field::F;
use rayon::prelude::*;
use std::time::Instant;

/// A wallet proof made ready when it arrives.
pub struct Ready {
    pub fact: Dg,
    pub slot: Slot,
}
/// Runs the lane's program on the proof, which starts with its accumulator if it has one. slot.ok tells whether the verifier accepts.
pub fn ready(r: &Rules, lane: usize, fact: &Dg, proof: &[u64]) -> Ready {
    ready_with(r, lane, fact, proof, [F::ZERO; 4])
}
pub fn ready_with(r: &Rules, lane: usize, fact: &Dg, proof: &[u64], shift: [F; 4]) -> Ready {
    let (l, m) = (&r.lanes[lane], &r.lanes[lane].matrices);
    let mut slot = witness(&l.program, &m.wallet, &r.reg, r.public(lane, fact)[..4].try_into().unwrap(), proof, shift);
    slot.tables = std::mem::take(&mut slot.tables)
        .into_iter()
        .enumerate()
        .map(|(i, t)| if i == 1 { t.id(m.id) } else { t })
        .collect();
    if m.wallet.acc > 0 {
        let acc = step::fold::elems(&proof[..3 * m.wallet.acc]);
        slot.tables.push(m.tables(&acc));
        slot.ok &= slot.tables[2].val() == acc[m.vars()];
    }
    Ready { fact: *fact, slot }
}

/// A dishonest sealer's choices (tests).
#[derive(Clone, Copy, Default)]
pub struct Cheat {
    pub lie: Lie,
    pub lazy: bool,
    pub mend: bool,
    /// flip this bit of the final state of the last call of the first tile row, in slot 0 of lane 0
    pub call: Option<usize>,
    /// commit to a table with one auxiliary bit flipped, and return to it before (true) or after the sums of the switch
    pub other: Option<bool>,
}

/// Holds the table of one format. The kernels serve one sealer at a time, in the thread that made it.
pub struct Sealer<'a> {
    r: &'a Rules,
    f: &'a Listed,
    table: Table,
    thread: std::thread::ThreadId,
    /// milliseconds and bytes by stage, for the last seal
    pub log: Vec<(&'static str, f64, usize)>,
}

impl<'a> Sealer<'a> {
    pub fn new(r: &'a Rules, format: usize) -> Sealer<'a> {
        let f = &r.formats[format];
        Sealer {
            r,
            f,
            table: Table::new(&f.format, f.layout, &f.levels, r.constants.all.clone()),
            thread: std::thread::current().id(),
            log: vec![],
        }
    }
    /// The words of a group side by side; also writes them into the table.
    fn group(&self, lane: usize, i: usize, s: &[&Slot]) -> Vec<V> {
        let (p, lay) = (&self.r.lanes[lane].program, &self.f.layout);
        let (ah, al, n) = (i >> lay.g, i & (1 << lay.g) - 1, p.words());
        let mut w = Vec::with_capacity(n + 8);
        for j in (0..n / 8 * 8).step_by(8) {
            w.extend(transpose(std::array::from_fn(|k| unsafe {
                std::arch::x86_64::_mm512_loadu_si512(s[k].words[j..].as_ptr() as *const _)
            })));
        }
        for j in n / 8 * 8..n {
            w.push(unsafe { std::mem::transmute::<[u64; 8], V>(std::array::from_fn(|k| s[k].words[j])) });
        }
        let lanes = |v: V| unsafe { std::mem::transmute::<V, [u64; 8]>(v) };
        for t in 0..p.tiles() {
            let ct = &self.r.constants.all[CALLS * (lane * lay.c[0] + t)..];
            for (h, row) in self.table.inputs(lay.tile(lane, ah, t), al).chunks_mut(32).enumerate() {
                let x = &w[PER_CALL * (CALLS * t + 2 * h)..];
                for k in 0..12 {
                    let (a, b, o) = (lanes(x[k]), lanes(x[PER_CALL + k]), if k < 4 { 2 * k } else { 2 * k + 8 });
                    row[o] = std::array::from_fn(|j| [a, b][j % 2][j / 2] as u32);
                    row[o + 1] = std::array::from_fn(|j| ([a, b][j % 2][j / 2] >> 32) as u32);
                }
                for k in 0..8 {
                    row[8 + k] = std::array::from_fn(|j| ct[2 * h + j % 2][k]);
                }
            }
        }
        for q in 0..p.quarters() {
            for (o, x) in
                self.table.block(lay.auxiliary(lane, ah, q), al).iter_mut().zip(&w[p.first_aux() + WORDS * q..])
            {
                *o = lanes(*x);
            }
        }
        w
    }
    pub fn seal(&mut self, lists: [&[&Ready]; 2], salt: &Hash) -> Vec<u8> {
        self.seal_with(lists, salt, Cheat::default())
    }
    pub fn seal_with(&mut self, lists: [&[&Ready]; 2], salt: &Hash, ch: Cheat) -> Vec<u8> {
        assert!(self.thread == std::thread::current().id());
        let (f, lay, mut log) = (self.f, &self.f.layout, vec![]);
        let g = Oracle::new(&f.head, salt);
        let mut w = Writer::new(&g);
        let (t, tb) = (&mut w, &self.table);
        let (mut clock, mut at) = (Instant::now(), 0);
        let mut lap = |name, t: &Writer| {
            log.push((name, clock.elapsed().as_secs_f64() * 1e3, t.len() - at));
            (clock, at) = (Instant::now(), t.len());
        };
        let slots = [0, 1].map(|l| padded(&lists[l].iter().map(|x| &x.slot).collect::<Vec<_>>(), f.format.slots(l)));
        let mut groups =
            [0, 1].map(|l| slots[l].par_chunks(8).enumerate().map(|(i, s)| self.group(l, i, s)).collect::<Vec<_>>());
        tb.trace();
        lap("table", t);
        cheat(ch.lazy, ch.mend);
        if let Some(b) = ch.call {
            let (q, (s, z)) = (CALLS * lay.c[0] - 1, call_bit(1, 24, b));
            tb.block(lay.quarter(0, 0, lay.c[0] - 1, s), 0)[32 * 63 + z / 64][0] ^= 1 << (z % 64);
            groups[0][0][PER_CALL * q + 12] =
                xor(groups[0][0][PER_CALL * q + 12], unsafe { std::mem::transmute([1u64 << b, 0, 0, 0, 0, 0, 0, 0]) });
        }
        let flip = || tb.block(lay.auxiliary(0, 0, 0), 0)[0][0] ^= 1;
        if ch.other.is_some() {
            flip();
        }
        tb.commit(t);
        if ch.other.is_some() {
            flip();
        }
        lap("commit", t);
        let layers = tb.layers(t);
        lap("layers", t);
        let facts = lists.map(|l| l.iter().map(|x| x.fact).collect::<Vec<_>>());
        statement(t, f, [&facts[0], &facts[1]]);
        let (mut dense, mut claims) = (vec![], vec![]);
        for (l, lane) in self.r.lanes.iter().enumerate().filter(|l| f.format.a[l.0] > 0) {
            let (added, gs) =
                accumulate::prove(t, &lane.program, &lane.matrices, f.format.slot_bits(l), &slots[l], ch.lie);
            lap("accumulate", t);
            let terms = glue::prove(t, &lane.program, &lane.plan, lay, l, &added, &gs, &groups[l], |w| {
                tb.fold(&Dense::of(lay, w))
            });
            claims.push(
                terms
                    .into_iter()
                    .map(|(w, u, s)| {
                        dense.push(Dense::of(lay, &w));
                        (u, s)
                    })
                    .collect(),
            );
            lap("glue", t);
        }
        drop(groups);
        for (d, u, s) in layers {
            dense.push(d);
            claims.push(vec![(u, s)]);
        }
        let (nu, xi, s) = batch::prove(t, claims, |nu| {
            (ch.other == Some(true)).then(|| {
                flip();
                dense
                    .iter()
                    .rev()
                    .fold(vec![K::ZERO; CUBE], |s, d| s.iter().zip(tb.fold(d)).map(|(a, b)| *a * nu + b).collect())
            })
        });
        if ch.other == Some(false) {
            flip();
        }
        lap("batch", t);
        tb.open(t, dense, nu, xi, &s);
        lap("open", t);
        self.log = log;
        [&salt[..], &w.finish()].concat()
    }
}
