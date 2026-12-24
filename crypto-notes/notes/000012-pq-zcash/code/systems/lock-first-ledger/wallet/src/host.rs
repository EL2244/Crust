//! The host relation: all of R1 to R6 that does not use sk or tk.
use crate::hash::{h_in, path_in, Dom, Path};
use crate::statement::{Aux, Statement};
use crate::{LOOKUPS, OUTPUTS, SLOTS};
use base::{andc, bit, chk, eq_if, hint, leq, not, sel, seld, Dg};
use prover::circuit::{Cx, Dv, Fv, Kv};

/// A position is (epoch of the inclusion height, height and index within that epoch).
pub type Position = [u64; 2];

#[derive(Clone, Default)]
pub struct Opening {
    pub nk: Dg,
    pub ak: Dg,
    pub rcm: Dg,
    pub value: u64,
    pub cap: u64,
    pub pos: Position,
}

/// A gap leaf with its path. Values are integers of four words, lowest first.
/// Bit 0 of ends stands for lo = -1 and bit 1 for hi = 2^256, and consensus then writes zeros in that field.
#[derive(Clone, Default)]
pub struct Lookup {
    pub used: u64,
    pub lo: Dg,
    pub hi: Dg,
    pub ends: u64,
    pub path: Path,
}

#[derive(Clone, Default)]
pub struct Slot {
    pub spend: u64,
    pub checkpoint: u64,
    pub note: Opening,
    pub start: u64,
    pub from_checkpoint: u64,
    pub from_previous: u64,
    pub exact: u64,
    pub source_salt: Dg,
    pub source_cap: u64,
    pub source_pos: Position,
    pub path: Path,
    pub lookups: Vec<Lookup>,
    pub dummy_seed: Dg,
    pub emit: u64,
    pub emit_salt: Dg,
    pub jump: u64,
    pub r: Dg,
}

/// A commitment with its opening, or the string emitted by slot number `slot`.
#[derive(Clone, Default)]
pub struct Output {
    pub emitted: u64,
    pub slot: u64,
    pub rcm: Dg,
    pub pk: Dg,
    pub value: u64,
}

#[derive(Clone, Default)]
pub struct HostWitness {
    pub statement: Statement,
    pub aux: Aux,
    pub slots: [Slot; SLOTS],
    pub outputs: [Output; OUTPUTS],
    pub denial_note: Opening,
    pub denial_epoch: u64,
    pub denial_r: Dg,
}

struct NoteWires { ak: Dv, value: Kv, cap: Kv, birth: Kv, leaf: Dv, key: Dv }
struct SlotWires { checkpoint: Kv, key: Dv, emit: Kv, string: Dv, spent: Kv }

fn note(c: &mut Cx, n: &Opening) -> NoteWires {
    let (nk, ak, rcm) = (c.digest(&n.nk), c.digest(&n.ak), c.digest(&n.rcm));
    let (value, cap, pos) = (c.word(n.value), c.word(n.cap), n.pos.map(|x| c.word(x)));
    let pk = h_in(c, Dom::Pk, &[&nk, &ak]);
    let cm = h_in(c, Dom::Cm, &[&rcm, &pk, &[value.clone()]]);
    let leaf = h_in(c, Dom::Leaf, &[&cm, &[cap.clone()], &pos]);
    let key = h_in(c, Dom::NoteKey, &[&nk, &rcm, &leaf]);
    NoteWires { ak, value, cap, birth: pos[0].clone(), leaf, key }
}

fn nullifier(c: &mut Cx, key: &Dv, epoch: &Kv) -> Dv {
    h_in(c, Dom::Nullifier, &[key, &[epoch.clone()]])
}

/// gate = 1 implies b = 1, for bits.
fn implies(c: &mut Cx, name: &'static str, gate: &Kv, b: &Kv) {
    let missing = not(c, b);
    chk(c, name, |c| c.enforce(gate.f(), missing.f(), &Fv::default()));
}

/// An epoch is below 2^32, so adding to it cannot overflow.
fn epoch(c: &mut Cx, v: u64) -> Kv {
    let w = c.word(v);
    let high = andc(c, &w, !0 << 32);
    chk(c, "epoch.range", |c| c.eqk(&high, &Kv::default()));
    w
}

fn plus_bit(c: &mut Cx, x: &Kv, b: &Kv) -> Kv {
    c.alu(x, &Kv::default(), b).0
}

/// The sum of three words over the integers, as (low word, high word).
fn sum3(c: &mut Cx, x: [&Kv; 3]) -> [Kv; 2] {
    let zero = Kv::default();
    let (s, c1, _) = c.alu(x[0], x[1], &zero);
    let (s, c2, _) = c.alu(&s, x[2], &zero);
    [s, c.alu(&c1, &c2, &zero).0]
}

fn link(c: &mut Cx, real: &Kv, n: &NoteWires, r: &Dg, want: &Dv) {
    let r = c.digest(r);
    let with_note = h_in(c, Dom::Link, &[&n.ak, &r, &n.leaf]);
    let without = h_in(c, Dom::NoLink, &[&r]);
    let got = seld(c, real, &without, &with_note);
    chk(c, "host.link", |c| c.eqd(&got, want));
}

pub fn host(c: &mut Cx, public: &Dg, w: &HostWitness) {
    let (x, den) = (&w.statement, &w.statement.denial);
    let one = c.ck(1);
    let (sd, anchor) = (c.digest(&x.sd), c.digest(&x.anchor));
    let (mode, height, y) = (c.word(x.mode), c.word(x.anchor_height), epoch(c, x.epoch));
    let entries = x.entries.map(|e| e.map(|v| c.digest(&v)));
    let tags = x.tags.map(|t| t.map(|v| c.word(v)));
    let strings = x.outputs.map(|o| c.digest(&o));
    let (flow_out, flow_in) = (c.word(x.flow_out), c.word(x.flow_in));
    let (denies, den_epoch) = (bit(c, "bit", den.present), epoch(c, den.epoch));
    let den_entry = den.entry.map(|v| c.digest(&v));
    let (den_sd, den_slot, den_tag) = (c.digest(&den.sd), c.word(den.slot), den.tag.map(|v| c.word(v)));
    let (second, late) = (bit(c, "bit", den.second), bit(c, "bit", den.late));
    let links = w.aux.links.map(|l| c.digest(&l));
    let y_next = plus_bit(c, &y, &one);
    let den_next = plus_bit(c, &den_epoch, &one);

    let mut done: Vec<SlotWires> = vec![];
    for (j, s) in w.slots.iter().enumerate() {
        let (spend, checkpoint) = (bit(c, "kind.bit", s.spend), bit(c, "kind.bit", s.checkpoint));
        chk(c, "kind", |c| c.enforce(spend.f(), checkpoint.f(), &Fv::default()));
        let real = spend.xor(&checkpoint);

        // R1
        let n = note(c, &s.note);
        let start = epoch(c, s.start);

        // R2
        let (from_ck, from_prev) = (bit(c, "bit", s.from_checkpoint), bit(c, "bit", s.from_previous));
        chk(c, "source", |c| c.enforce(from_ck.f(), from_prev.f(), &Fv::default()));
        let exact = bit(c, "bit", s.exact);
        let salt = c.digest(&s.source_salt);
        let (ck_cap, ck_pos) = (c.word(s.source_cap), s.source_pos.map(|v| c.word(v)));
        let ck = h_in(c, Dom::Checkpoint, &[&n.key, &[start.clone()], &salt]);
        let ck_leaf = h_in(c, Dom::Leaf, &[&ck, &[ck_cap.clone()], &ck_pos]);
        let source = seld(c, &from_ck, &n.leaf, &ck_leaf);
        let inside = sel(c, &from_ck, &[n.cap.clone(), n.birth.clone()], &[ck_cap, ck_pos[0].clone()]);
        let exact_leaf = h_in(c, Dom::ExactLeaf, &[&source]);
        let bottom = seld(c, &exact, &source, &exact_leaf);
        let previous = c.mulk(&real, &from_prev);
        let in_tree = real.xor(&previous);
        path_in(c, "R2.path", &in_tree, &bottom, &s.path, &anchor);
        let from_note = { let t = c.mulk(&in_tree, &from_ck); in_tree.xor(&t) };
        chk(c, "R2.birth", |c| eq_if(c, &from_note, &[start.clone()], &[n.birth.clone()]));
        let capped = { let t = c.mulk(&in_tree, &exact); in_tree.xor(&t) };
        let under_cap = leq(c, &n.value, &inside[0]);
        implies(c, "R2.cap", &capped, &under_cap);
        let not_future = leq(c, &start, &inside[1]);
        implies(c, "R2.start", &capped, &not_future);
        match done.last() {
            None => chk(c, "R2.previous", |c| c.eqk(&previous, &Kv::default())),
            Some(p) => {
                implies(c, "R2.previous", &previous, &p.checkpoint);
                chk(c, "R2.previous", |c| {
                    eq_if(c, &previous, &n.key, &p.key);
                    eq_if(c, &previous, &[start.clone()], &[p.emit.clone()]);
                });
            }
        }

        // R3: each used lookup covers the current epoch and moves on by one.
        assert_eq!(s.lookups.len(), LOOKUPS);
        let mut reach = start.clone();
        for l in &s.lookups {
            let used = bit(c, "bit", l.used);
            let (lo, hi) = (c.digest(&l.lo), c.digest(&l.hi));
            let ends = hint("ends", &[l.ends & 1, l.ends >> 1]);
            let (no_lo, no_hi) = (bit(c, "ends.bit", ends[0]), bit(c, "ends.bit", ends[1]));
            let gap = h_in(c, Dom::Gap, &[&[reach.clone()], &lo, &hi, &[no_lo.xor(&no_hi.scale(2))]]);
            path_in(c, "R3.path", &used, &gap, &l.path, &anchor);
            let nf = nullifier(c, &n.key, &reach);
            let (above, below) = (c.less(&lo, &nf), c.less(&nf, &hi));
            for (open, holds) in [(&no_lo, &above), (&no_hi, &below)] {
                let bounded = { let t = c.mulk(&used, open); used.xor(&t) };
                implies(c, "R3.gap", &bounded, holds);
            }
            reach = plus_bit(c, &reach, &used);
        }

        // R4
        let seed = c.digest(&s.dummy_seed);
        let dummy = h_in(c, Dom::Dummy, &[&seed]);
        let shown = seld(c, &spend, &dummy, &n.key);
        for (e, want) in [&y, &y_next].into_iter().zip(&entries[j]) {
            let nf = nullifier(c, &shown, e);
            chk(c, "R4.entry", |c| c.eqd(&nf, want));
        }
        let reach_next = plus_bit(c, &reach, &one);
        let recent = leq(c, &y, &reach_next);
        implies(c, "R4.reach", &spend, &recent);
        link(c, &spend, &n, &s.r, &links[j]);
        let emit = epoch(c, s.emit);
        let emit_salt = c.digest(&s.emit_salt);
        let string = h_in(c, Dom::Checkpoint, &[&n.key, &[emit.clone()], &emit_salt]);
        let jump = bit(c, "bit", s.jump);
        let within = leq(c, &emit, &reach);
        let plain = { let t = c.mulk(&checkpoint, &jump); checkpoint.xor(&t) };
        implies(c, "R4.emit", &plain, &within);

        // R6, the jump
        let reached = leq(c, &den_epoch, &reach);
        let skipped = nullifier(c, &n.key, &den_epoch);
        for b in [&denies, &late, &reached] {
            implies(c, "R6.jump", &jump, b);
        }
        chk(c, "R6.jump", |c| {
            eq_if(c, &jump, &skipped, &den_entry[0]);
            eq_if(c, &jump, &[emit.clone()], &[den_next.clone()]);
        });

        let spent = c.mulk(&spend, &n.value);
        done.push(SlotWires { checkpoint, key: n.key, emit, string, spent });
    }

    // R5
    let mut values = vec![];
    for (o, want) in w.outputs.iter().zip(&strings) {
        let (emitted, slot) = (bit(c, "output.bit", o.emitted), bit(c, "output.bit", o.slot));
        let (rcm, pk, value) = (c.digest(&o.rcm), c.digest(&o.pk), c.word(o.value));
        let cm = h_in(c, Dom::Cm, &[&rcm, &pk, &[value.clone()]]);
        let string = seld(c, &slot, &done[0].string, &done[1].string);
        let is_checkpoint = c.selk(&slot, &done[0].checkpoint, &done[1].checkpoint);
        implies(c, "R5.emitted", &emitted, &is_checkpoint);
        let got = seld(c, &emitted, &cm, &string);
        chk(c, "R5.output", |c| c.eqd(&got, want));
        let dropped = c.mulk(&emitted, &value);
        values.push(value.xor(&dropped));
    }
    let left = sum3(c, [&done[0].spent, &done[1].spent, &flow_in]);
    let right = sum3(c, [&values[0], &values[1], &flow_out]);
    chk(c, "R5.balance", |c| (0..2).for_each(|i| c.eqk(&left[i], &right[i])));

    // R6, the denied value belongs to a note that the prover opens
    let n = note(c, &w.denial_note);
    let at = c.word(w.denial_epoch);
    let nf = nullifier(c, &n.key, &at);
    let named = seld(c, &second, &den_entry[0], &den_entry[1]);
    chk(c, "R6.value", |c| eq_if(c, &denies, &nf, &named));
    link(c, &denies, &n, &w.denial_r, &links[SLOTS]);

    // The statement and aux share their wires, so they agree on the common fields.
    let d = h_in(c, Dom::Statement, &[
        &sd, &anchor, &[mode.clone(), height, y], &entries.concat().concat(), &tags.concat(), &strings.concat(),
        &[flow_out, flow_in, denies, den_epoch], &den_entry.concat(), &den_sd, &[den_slot.clone()], &den_tag, &[second, late],
    ]);
    let aux = h_in(c, Dom::Aux, &[&links.concat(), &[mode], &sd, &tags.concat(), &den_sd, &[den_slot], &den_tag]);
    let digest = h_in(c, Dom::Public, &[&d, &aux]);
    chk(c, "public", |c| c.publish_or_preimage(public, &digest, [0; 12], &[0; 4]));
}
