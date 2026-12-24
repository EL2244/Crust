//! A small commitment tree and honest transactions, for tests and measurements. Keys and salts come from fixed seeds.
use crate::device::{DeviceWitness, Link};
use crate::hash::{h, node, tag, Dom, Path};
use crate::host::*;
use crate::statement::*;
use crate::{DEPTH, LOOKUPS, SLOTS};
use base::{Dg, Rng};

/// The append-only tree. Unused places hold h_empty().
#[derive(Default, Clone)]
pub struct Tree {
    pub leaves: Vec<Dg>,
}

impl Tree {
    fn levels(&self) -> Vec<(Vec<Dg>, Dg)> {
        let mut out = vec![(self.leaves.clone(), h(Dom::Empty, &[]))];
        for level in 0..DEPTH {
            let (nodes, empty) = &out[level];
            let get = |i: usize| nodes.get(i).unwrap_or(empty);
            let up = (0..nodes.len().div_ceil(3)).map(|i| node(level, [get(3 * i), get(3 * i + 1), get(3 * i + 2)])).collect();
            let next = (up, node(level, [empty, empty, empty]));
            out.push(next);
        }
        out
    }
    pub fn root(&self) -> Dg {
        self.levels()[DEPTH].0[0]
    }
    /// The path of a leaf, or a path of zeros if it is not in the tree.
    pub fn path(&self, leaf: &Dg) -> Path {
        let Some(mut i) = self.leaves.iter().position(|x| x == leaf) else { return vec![(0, [[0; 4]; 2]); DEPTH] };
        self.levels()[..DEPTH].iter().map(|(nodes, empty)| {
            let others: Vec<Dg> = (0..3).filter(|k| *k != i % 3).map(|k| *nodes.get(i / 3 * 3 + k).unwrap_or(empty)).collect();
            let step = ((i % 3) as u8, [others[0], others[1]]);
            i /= 3;
            step
        }).collect()
    }
}

pub fn leaf(string: &Dg, cap: u64, pos: Position) -> Dg {
    h(Dom::Leaf, &[&string[..], &[cap], &pos].concat())
}
pub fn nullifier(key: &Dg, epoch: u64) -> Dg {
    h(Dom::Nullifier, &[&key[..], &[epoch]].concat())
}
pub fn checkpoint(key: &Dg, epoch: u64, salt: &Dg) -> Dg {
    h(Dom::Checkpoint, &[&key[..], &[epoch], salt].concat())
}
pub fn commitment(rcm: &Dg, pk: &Dg, value: u64) -> Dg {
    h(Dom::Cm, &[&rcm[..], pk, &[value]].concat())
}
fn gap_leaf(epoch: u64, l: &Lookup) -> Dg {
    h(Dom::Gap, &[&[epoch][..], &l.lo, &l.hi, &[l.ends]].concat())
}
fn order(x: &Dg) -> [u64; 4] {
    [x[3], x[2], x[1], x[0]]
}

impl Opening {
    pub fn leaf(&self) -> Dg {
        let pk = h(Dom::Pk, &[self.nk, self.ak].concat());
        leaf(&commitment(&self.rcm, &pk, self.value), self.cap, self.pos)
    }
    pub fn key(&self) -> Dg {
        h(Dom::NoteKey, &[self.nk, self.rcm, self.leaf()].concat())
    }
}

#[derive(Clone)]
pub struct Account {
    pub sk: Dg,
    pub tk: Dg,
    pub nk: Dg,
}

/// What a slot does, and where its start comes from.
#[derive(Clone)]
pub enum Use {
    Dummy,
    Spend(Opening, Source),
    /// The last field is the emitted epoch.
    Checkpoint(Opening, Source, u64),
}
#[derive(Clone)]
pub enum Source {
    Note { exact: bool },
    Leaf { start: u64, salt: Dg, cap: u64, pos: Position, exact: bool },
    Previous { start: u64 },
}

pub struct Ledger {
    pub tree: Tree,
    /// The gaps of each final epoch.
    pub gaps: Vec<Vec<Lookup>>,
    pub rng: Rng,
    pub account: Account,
    count: u64,
}

impl Ledger {
    pub fn new(seed: u64) -> Ledger {
        let mut rng = Rng::new(seed);
        let account = Account { sk: rng.dg(), tk: rng.dg(), nk: rng.dg() };
        Ledger { tree: Tree::default(), gaps: vec![], rng, account, count: 0 }
    }
    /// Appends the capped or the exact leaf of an output included in the given epoch.
    pub fn append(&mut self, string: &Dg, cap: u64, epoch: u64, exact: bool) -> Position {
        self.count += 1;
        let pos = [epoch, self.count];
        let l = leaf(string, cap, pos);
        self.tree.leaves.push(if exact { h(Dom::ExactLeaf, &l) } else { l });
        pos
    }
    pub fn new_note(&mut self, value: u64, cap: u64, epoch: u64, exact: bool) -> Opening {
        let a = &self.account;
        let (nk, ak, rcm) = (a.nk, h(Dom::Ak, &[a.sk, a.tk].concat()), self.rng.dg());
        let cm = commitment(&rcm, &h(Dom::Pk, &[nk, ak].concat()), value);
        Opening { nk, ak, rcm, value, cap, pos: self.append(&cm, cap, epoch, exact) }
    }
    /// Records the next epoch, with these first values and a few random ones.
    pub fn close_epoch(&mut self, values: &[Dg]) {
        let mut v = values.to_vec();
        v.extend((0..3).map(|_| self.rng.dg()));
        v.sort_by_key(order);
        let epoch = self.gaps.len() as u64;
        let gaps: Vec<Lookup> = (0..=v.len()).map(|i| Lookup {
            used: 1,
            lo: if i > 0 { v[i - 1] } else { [0; 4] },
            hi: *v.get(i).unwrap_or(&[0; 4]),
            ends: (i == 0) as u64 | ((i == v.len()) as u64) << 1,
            path: vec![],
        }).collect();
        self.tree.leaves.extend(gaps.iter().map(|g| gap_leaf(epoch, g)));
        self.gaps.push(gaps);
    }
    /// Lookups for the epochs start..reach. A listed nullifier gets the gap just below it, which does not hold it.
    fn lookups(&self, key: &Dg, start: u64, reach: u64) -> Vec<Lookup> {
        (start..start + LOOKUPS as u64).map(|e| {
            if e >= reach {
                return Lookup { path: self.tree.path(&[1; 4]), ..Default::default() };
            }
            let nf = order(&nullifier(key, e));
            let g = self.gaps[e as usize].iter().find(|g| g.ends & 2 != 0 || nf <= order(&g.hi)).unwrap();
            Lookup { path: self.tree.path(&gap_leaf(e, g)), ..g.clone() }
        }).collect()
    }
    /// Witnesses of a transaction filed at epoch y. outputs holds a value, or None for the string that slot 0 emits.
    /// denial holds the data and the opening; its epoch is the one whose nullifier explains the named value.
    pub fn transaction(&mut self, mode: u64, y: u64, uses: [Use; SLOTS], outputs: [Option<u64>; 2], flow: i64,
                       denial: Option<(Denial, Opening, u64)>) -> (HostWitness, DeviceWitness) {
        let (mut w, mut dev) = (HostWitness::default(), DeviceWitness::default());
        let final_epochs = self.gaps.len() as u64;
        let sd = self.rng.dg();
        let x = &mut w.statement;
        (x.sd, x.anchor, x.mode, x.anchor_height, x.epoch) = (sd, self.tree.root(), mode, y << 12, y);
        (x.flow_out, x.flow_in) = (flow.max(0) as u64, (-flow).max(0) as u64);
        for (j, u) in uses.iter().enumerate() {
            let mut s = Slot { dummy_seed: self.rng.dg(), emit_salt: self.rng.dg(), r: self.rng.dg(), ..Default::default() };
            let mut bottom = [1; 4];
            if let Use::Spend(n, source) | Use::Checkpoint(n, source, _) = u {
                s.note = n.clone();
                match source {
                    Source::Note { exact } => (s.start, s.exact, bottom) = (n.pos[0], *exact as u64, n.leaf()),
                    Source::Leaf { start, salt, cap, pos, exact } => {
                        (s.from_checkpoint, s.start, s.exact) = (1, *start, *exact as u64);
                        (s.source_salt, s.source_cap, s.source_pos) = (*salt, *cap, *pos);
                        bottom = leaf(&checkpoint(&n.key(), *start, salt), *cap, *pos);
                    }
                    Source::Previous { start } => (s.from_previous, s.start) = (1, *start),
                }
                if s.exact == 1 {
                    bottom = h(Dom::ExactLeaf, &bottom);
                }
            }
            let mut reach = s.start;
            match u {
                Use::Dummy => {}
                Use::Spend(..) => (s.spend, reach) = (1, (y - 1).max(s.start)),
                Use::Checkpoint(_, _, emit) => {
                    (s.checkpoint, s.emit) = (1, *emit);
                    s.jump = denial.as_ref().is_some_and(|d| d.0.late == 1 && *emit == d.0.epoch + 1) as u64;
                    reach = *emit - s.jump;
                }
            }
            s.path = self.tree.path(&bottom);
            s.lookups = self.lookups(&s.note.key(), s.start, reach.min(final_epochs));
            let shown = if s.spend == 1 { s.note.key() } else { h(Dom::Dummy, &s.dummy_seed) };
            w.statement.entries[j] = [nullifier(&shown, y), nullifier(&shown, y + 1)];
            if mode == AUDIT {
                let t = if s.spend == 1 { tag(&self.account.tk, &sd, j as u64, &s.note.leaf()) } else { let r = self.rng.dg(); [r[0], r[1]] };
                w.statement.tags[j] = t;
            }
            dev.links[j] = self.link(s.spend, &s.note, &s.r);
            w.slots[j] = s;
        }
        for (k, o) in outputs.iter().enumerate() {
            let out = Output { emitted: o.is_none() as u64, slot: 0, rcm: self.rng.dg(), pk: self.rng.dg(), value: o.unwrap_or(0) };
            let s = &w.slots[0];
            w.statement.outputs[k] = match o {
                Some(v) => commitment(&out.rcm, &out.pk, *v),
                None => checkpoint(&s.note.key(), s.emit, &s.emit_salt),
            };
            w.outputs[k] = out;
        }
        w.denial_r = self.rng.dg();
        if let Some((d, n, at)) = denial {
            (w.statement.denial, w.denial_note, w.denial_epoch) = (d, n, at);
        }
        dev.links[SLOTS] = self.link(w.statement.denial.present, &w.denial_note, &w.denial_r);
        fill_aux(&mut w, &mut dev);
        (w, dev)
    }
    fn link(&self, real: u64, n: &Opening, r: &Dg) -> Link {
        Link { real, r: *r, sk: self.account.sk, tk: self.account.tk, leaf: n.leaf() }
    }
}

/// Computes aux from the statement and the device's openings.
pub fn fill_aux(w: &mut HostWitness, dev: &mut DeviceWitness) {
    let x = &w.statement;
    let links = dev.links.clone().map(|l| match l.real {
        1 => h(Dom::Link, &[h(Dom::Ak, &[l.sk, l.tk].concat()), l.r, l.leaf].concat()),
        _ => h(Dom::NoLink, &l.r),
    });
    let d = &x.denial;
    w.aux = Aux { links, mode: x.mode, sd: x.sd, tags: x.tags, denied_sd: d.sd, denied_slot: d.slot, denied_tag: d.tag };
    dev.aux = w.aux.clone();
}

/// An audit-mode payment at epoch 15 that spends two notes of epoch 0 and uses every lookup.
pub fn payment(seed: u64) -> (HostWitness, DeviceWitness) {
    let mut l = Ledger::new(seed);
    let (a, b) = (l.new_note(70, 100, 0, false), l.new_note(50, 0, 0, true));
    (0..LOOKUPS).for_each(|_| l.close_epoch(&[]));
    let uses = [Use::Spend(a, Source::Note { exact: false }), Use::Spend(b, Source::Note { exact: true })];
    l.transaction(AUDIT, LOOKUPS as u64 + 1, uses, [Some(90), Some(25)], 5, None)
}
