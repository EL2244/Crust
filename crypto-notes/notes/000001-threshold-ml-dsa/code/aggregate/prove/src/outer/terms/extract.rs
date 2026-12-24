//! Extraction: a term list from the explicit matrices of any placement. The system checks the list against
//! the matrices (Terms::check_r_refs), so nothing rests on how it was found.
#![allow(
    clippy::type_complexity,
    reason = "short-lived tuples of indices and values, each used in one place"
)]
use super::*;
use crate::det::HashMap;
use crate::outer::context::Circuit;
use crate::outer::field::*;
use crate::outer::layout::Stack;

/// The array of each row and column, from the placement's tags (0 for items outside every array). Entries
/// whose row or column lies in different arrays go to different templates, so that each array's blocks
/// repeat.
pub struct TagMaps {
    rows: HashMap<u32, u32>,
    lins: HashMap<u32, u32>,
    cols: Vec<u32>,
}
impl TagMaps {
    /// The maps from the array of each word, call, AND slot, plain row, group and linear row, in the
    /// placement's order.
    pub fn new(c: &Circuit, tags: &[Vec<u32>; 6]) -> TagMaps {
        use crate::outer::layout::ANDS;
        use crate::outer::layout::COLS;
        let p = &c.place;
        let mut cols = vec![0u32; (c.lay.top() + COLS).next_power_of_two()];
        for (k, &n) in p.call.iter().enumerate() {
            for col in 0..COLS {
                cols[COLS * n as usize + col] = tags[1][k]
            }
        }
        for (s, &a) in p.and.iter().enumerate() {
            let (n, y) = (a as usize / ANDS, a as usize % ANDS);
            for k in 0..3 {
                cols[COLS * n + y + ANDS * k] = tags[2][s]
            }
        }
        for (k, &a) in p.wire.iter().enumerate() {
            cols[a as usize] = tags[0][k]
        }
        let mut rows = HashMap::default();
        for (k, &x) in p.row.iter().enumerate() {
            rows.insert(x, tags[3][k]);
        }
        for (g, &n) in p.group.iter().enumerate() {
            for r in 0..16 {
                rows.insert(16 + r + 32 * n, tags[4][g]);
            }
        }
        let lins = p.lin.iter().enumerate().map(|(k, &x)| (x, tags[5][k])).collect();
        TagMaps { rows, lins, cols }
    }
    /// The maps of a circuit whose placement tags every item; None if it does not.
    pub fn of(c: &Circuit) -> Option<TagMaps> {
        let (p, g) = (&c.place, &c.place.tags);
        let lens = [p.wire.len(), p.call.len(), p.and.len(), p.row.len(), p.group.len(), p.lin.len()];
        if g.iter().all(|v| v.is_empty()) || (0..6).any(|i| g[i].len() != lens[i]) {
            return None;
        }
        Some(TagMaps::new(c, g))
    }
    /// The arrays of an entry's row and column.
    fn key(&self, sel: u8, x: u32, y: u32) -> (u32, u32) {
        let r = if sel == 3 { self.lins.get(&x) } else { self.rows.get(&x) };
        (r.copied().unwrap_or(0), self.cols.get(y as usize).copied().unwrap_or(0))
    }
}

/// The cost of a run against a template entry, in the choice between ways of cutting a table.
pub const RUN_COST: usize = 10;

/// The list of a stack of circuits, one for each table. Each table is cut on its own, in parallel, and the
/// cuts are then added in the order of the tables, so the list does not depend on the number of threads.
pub fn extract_refs(
    st: &Stack,
    circs: &[&Circuit],
    tags: &(dyn Fn(usize) -> Option<TagMaps> + Sync),
) -> Terms {
    use rayon::prelude::*;
    assert_eq!(circs.len(), 1 << st.lty, "one circuit a type code");
    let mut tpls: Vec<Template> = Vec::new();
    let mut ids: HashMap<Template, u32> = HashMap::default();
    // Templates by their form scaled to a first coefficient 1: (id, s) with tpls[id] = s times that form.
    let mut norm: HashMap<Template, (u32, E)> = HashMap::default();
    let (mut terms, mut dims) = (Vec::new(), Vec::new());
    // The largest tables first, so that the longest cuts start early.
    let mut order: Vec<usize> = (0..circs.len()).collect();
    order.sort_by_key(|&ty| core::cmp::Reverse(circs[ty].mats.iter().map(|m| m.ent.len()).sum::<usize>()));
    let mut cuts: Vec<(usize, Dim, Vec<(Template, Vec<Run>)>)> = order
        .into_par_iter()
        .map(|ty| {
            let (d, cut) = cut_of(st, ty, circs[ty], tags);
            (ty, d, cut)
        })
        .collect();
    cuts.sort_by_key(|x| x.0);
    for (ty, d, cut) in cuts {
        dims.push(d);
        add_cut(ty, cut, &mut tpls, &mut ids, &mut norm, &mut terms);
    }
    terms.sort();
    Terms { st: *st, dims, tpls, terms }
}
/// The cut of one table: its dimensions with the chosen row bits, and its templates with their runs.
fn cut_of(
    st: &Stack,
    ty: usize,
    c: &Circuit,
    tags: &(dyn Fn(usize) -> Option<TagMaps> + Sync),
) -> (Dim, Vec<(Template, Vec<Run>)>) {
    let (mu, m) = (c.lay.mu, c.lay.m());
    assert!(mu <= st.mu && m <= st.m, "type {ty} exceeds the stack");
    let ents = entries(c);
    let tm = tags(ty);
    // A placed circuit has rb = 5; matrices given as data may take blocks of 64 rows where that is cheaper.
    let placed = !c.place.wire.is_empty() || !c.place.row.is_empty() || !c.place.call.is_empty();
    let rbs: Vec<usize> = if placed || m < RB_DATA { vec![RB] } else { vec![RB, RB_DATA] };
    let (rb, cut) = if placed {
        let mut best: Option<(usize, usize, Vec<(Template, Vec<Run>)>)> = None;
        for &rb in &rbs {
            for atoms in [false, true] {
                let cut = cut_type(&ents, rb, atoms, tm.as_ref(), false);
                let cost: usize = cut.iter().map(|(t, r)| t.ents.len() + RUN_COST * r.len()).sum();
                if best.as_ref().is_none_or(|b| cost < b.0) {
                    best = Some((cost, rb, cut))
                }
            }
        }
        let (_, rb, cut) = best.unwrap();
        (rb, cut)
    } else {
        let bytes = |rb: usize, cut: &[(Template, Vec<Run>)]| one_type_bytes(st, ty, Dim { mu, m, rb }, cut);
        let mut best: Option<(usize, usize, Vec<(Template, Vec<Run>)>)> = None;
        let take = |b: usize,
                    rb: usize,
                    cut: Vec<(Template, Vec<Run>)>,
                    best: &mut Option<(usize, usize, Vec<(Template, Vec<Run>)>)>| {
            if best.as_ref().is_none_or(|x| b < x.0) {
                *best = Some((b, rb, cut))
            }
        };
        for &rb in &rbs {
            let cut = cut_type(&ents, rb, false, tm.as_ref(), false);
            let b = bytes(rb, &cut);
            take(b, rb, cut, &mut best)
        }
        let rb = best.as_ref().unwrap().1;
        let cut = cut_type(&ents, rb, false, tm.as_ref(), true);
        let b = bytes(rb, &cut);
        take(b, rb, cut, &mut best);
        if ents.len() <= ATOMS_MAX {
            for &rb in &rbs {
                let cut = cut_type(&ents, rb, true, tm.as_ref(), false);
                let b = bytes(rb, &cut);
                take(b, rb, cut, &mut best)
            }
        }
        let (_, rb, cut) = best.unwrap();
        (rb, cut)
    };
    (Dim { mu, m, rb }, cut)
}
/// Fixed tables with more entries than this are not cut into rows, whose templates would cost far more bytes
/// and time.
pub const ATOMS_MAX: usize = 50_000;
/// Adds a table's cut to the templates and terms: a template equal to a known one, or to a multiple of one,
/// is that one.
fn add_cut(
    ty: usize,
    cut: Vec<(Template, Vec<Run>)>,
    tpls: &mut Vec<Template>,
    ids: &mut HashMap<Template, u32>,
    norm: &mut HashMap<Template, (u32, E)>,
    terms: &mut Vec<Term>,
) {
    for (t, runs) in cut {
        let e0 = t.ents[0].e();
        let inv = e0.inv();
        let n =
            Template { rb: t.rb, ents: t.ents.iter().map(|e| Ent { e: (e.e() * inv).0, ..*e }).collect() };
        let (id, coef) = if let Some(&id) = ids.get(&t) {
            (id, E::ONE)
        } else if let Some(&(id, s)) = norm.get(&n) {
            (id, e0 * s.inv())
        } else {
            tpls.push(t.clone());
            let id = tpls.len() as u32 - 1;
            ids.insert(t, id);
            norm.insert(n, (id, e0));
            (id, E::ONE)
        };
        terms.extend(runs.into_iter().map(|run| Term { ty: ty as u32, tpl: id, run, coef: coef.0 }));
    }
}
/// The bytes of one table's cut in the packed form, as the only table of the stack.
fn one_type_bytes(st: &Stack, ty: usize, d: Dim, cut: &[(Template, Vec<Run>)]) -> usize {
    let (mut tpls, mut ids, mut norm, mut terms) =
        (Vec::new(), HashMap::default(), HashMap::default(), Vec::new());
    add_cut(ty, cut.to_vec(), &mut tpls, &mut ids, &mut norm, &mut terms);
    terms.sort();
    let dims =
        (0..1usize << st.lty).map(|k| if k == ty { d } else { Dim { mu: CB, m: RB, rb: RB } }).collect();
    Terms { st: *st, dims, tpls, terms }.encode().len()
}

/// A table cut into templates with their runs: blocks of 2^rb rows by 64 columns, apart by the arrays of rows
/// and columns and with matrix 3 apart. With atoms, each row of a block is cut off, and rows that occur at
/// the same pairs are joined into one template.
fn cut_type(
    ents: &[(u8, u32, u32, E)],
    rb: usize,
    atoms: bool,
    tm: Option<&TagMaps>,
    any: bool,
) -> Vec<(Template, Vec<Run>)> {
    let cover = |p: &[(u32, u32)]| if any { cover_any(p) } else { cover(p) };
    let lo = (1u32 << rb) - 1;
    // (row instance, column instance, row array, column array, piece) to entries; the piece is the flag of
    // matrix 3, or the row within the block.
    let mut keyed: Vec<((u32, u32, u32, u32, u32), Ent)> = ents
        .iter()
        .map(|&(sel, x, y, e)| {
            let (a, b) = tm.map_or((0, 0), |t| t.key(sel, x, y));
            let piece = if atoms { (1 + (sel as u32)) << 8 | (x & lo) } else { (sel == 3) as u32 };
            ((x >> rb, y >> CB, a, b, piece), Ent { sel, r: (x & lo) as u8, c: (y & 63) as u8, e: e.0 })
        })
        .collect();
    keyed.sort_unstable_by_key(|t| (t.0, t.1.sel, t.1.r, t.1.c));
    // Pieces and their pairs, in the order in which they are first seen.
    let mut pid: HashMap<Template, usize> = HashMap::default();
    let mut pieces: Vec<(Template, Vec<(u32, u32)>)> = Vec::new();
    let mut i = 0;
    while i < keyed.len() {
        let k = keyed[i].0;
        let mut j = i;
        while j < keyed.len() && keyed[j].0 == k {
            j += 1
        }
        let t = Template { rb: rb as u8, ents: keyed[i..j].iter().map(|e| e.1).collect() };
        let id = *pid.entry(t.clone()).or_insert_with(|| {
            pieces.push((t, Vec::new()));
            pieces.len() - 1
        });
        pieces[id].1.push((k.0, k.1));
        i = j;
    }
    // A piece meets a pair once, since equal contents at one pair would be equal entries twice.
    let mut out: Vec<(Template, Vec<Run>)> = Vec::new();
    if atoms {
        let mut by_occ: HashMap<Vec<(u32, u32)>, usize> = HashMap::default();
        let mut joined: Vec<(Template, Vec<(u32, u32)>)> = Vec::new();
        for (t, mut occ) in pieces {
            occ.sort_unstable();
            match by_occ.get(&occ) {
                Some(&k) => joined[k].0.ents.extend(t.ents),
                None => {
                    by_occ.insert(occ.clone(), joined.len());
                    joined.push((t, occ))
                }
            }
        }
        for (mut t, occ) in joined {
            t.ents.sort_unstable_by_key(|e| (e.sel, e.r, e.c));
            out.push((t, cover(&occ)))
        }
    } else {
        for (t, mut occ) in pieces {
            occ.sort_unstable();
            out.push((t, cover(&occ)))
        }
    }
    out
}

/// The steps of the diagonal runs that cover looks for, best first at equal length. Broadcasts and gathers
/// take any step.
pub const DIRS: [(u32, u32); 2] = [(1, 1), (2, 2)];
/// Covers a set of distinct pairs exactly by disjoint runs: the longest diagonal, broadcast and gather
/// stretches first, and single pairs for what is left.
pub fn cover(pairs: &[(u32, u32)]) -> Vec<Run> {
    if pairs.len() == 1 {
        return vec![Run::point(pairs[0].0, pairs[0].1)];
    }
    // Stretches (len, kind, step, r, c), maximal in each direction: kinds 0 and 1 are the diagonals of DIRS,
    // 2 a broadcast and 3 a gather of the given step. Diagonals of step two serve interleaved children.
    let mut st: Vec<(u32, u8, u32, u32, u32)> = Vec::new();
    for (dir, &(sr, sc)) in DIRS.iter().enumerate() {
        // (phase, invariant, index): consecutive indices with equal phase and invariant form one stretch.
        let key = |&(r, c): &(u32, u32)| -> (u32, i64, u32) {
            if let Some(i) = r.checked_div(sr) {
                (r % sr, c as i64 - (sc * i) as i64, i)
            } else {
                let i = c / sc;
                (c % sc, r as i64, i)
            }
        };
        let mut v: Vec<((u32, i64, u32), (u32, u32))> = pairs.iter().map(|p| (key(p), *p)).collect();
        v.sort_unstable();
        let mut i = 0;
        while i < v.len() {
            let mut j = i + 1;
            while j < v.len()
                && (v[j].0).0 == (v[i].0).0
                && (v[j].0).1 == (v[i].0).1
                && (v[j].0).2 == (v[j - 1].0).2 + 1
            {
                j += 1
            }
            if j - i >= 2 {
                st.push(((j - i) as u32, dir as u8, 1, v[i].1.0, v[i].1.1))
            }
            i = j;
        }
    }
    // Broadcasts (one column instance) and gathers (one row instance) of any step: maximal segments of
    // constant difference in the sorted list of the other side.
    for side in 0..2 {
        let mut v: Vec<(u32, u32)> =
            pairs.iter().map(|&(r, c)| if side == 0 { (c, r) } else { (r, c) }).collect();
        v.sort_unstable();
        let mut i = 0;
        while i + 1 < v.len() {
            if v[i + 1].0 != v[i].0 {
                i += 1;
                continue;
            }
            let d = v[i + 1].1 - v[i].1;
            let mut j = i + 2;
            while j < v.len() && v[j].0 == v[i].0 && v[j].1 - v[j - 1].1 == d {
                j += 1
            }
            let (r, c) = if side == 0 { (v[i].1, v[i].0) } else { (v[i].0, v[i].1) };
            st.push(((j - i) as u32, 2 + side as u8, d, r, c));
            i = j - 1;
        }
    }
    st.sort_unstable_by(|a, b| {
        b.0.cmp(&a.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)).then(a.3.cmp(&b.3)).then(a.4.cmp(&b.4))
    });
    let mut used: crate::det::HashSet<(u32, u32)> = Default::default();
    let mut out = Vec::new();
    for (len, kind, d, r, c) in st {
        let (sr, sc) = match kind {
            0 | 1 => DIRS[kind as usize],
            2 => (d, 0),
            _ => (0, d),
        };
        let mut i = 0;
        while i < len {
            while i < len && used.contains(&(r + sr * i, c + sc * i)) {
                i += 1
            }
            let s = i;
            while i < len && !used.contains(&(r + sr * i, c + sc * i)) {
                i += 1
            }
            if i - s >= 2 {
                for k in s..i {
                    used.insert((r + sr * k, c + sc * k));
                }
                out.push(Run { r0: r + sr * s, sr, c0: c + sc * s, sc, len: i - s });
            }
        }
    }
    for &(r, c) in pairs {
        if !used.contains(&(r, c)) {
            out.push(Run::point(r, c))
        }
    }
    out.sort_unstable();
    out
}

/// Covers a set of distinct pairs exactly by disjoint runs of any steps (sr, sc), not both zero: the longest
/// maximal progression first (smaller steps first at equal length), then what is left, then single pairs.
/// Fixed tables repeat at steps that cover's directions miss. Only steps that link two pairs are searched,
/// from the pairs that start a chain; a set of more than MAX_ANY pairs is left to cover.
pub fn cover_any(pairs: &[(u32, u32)]) -> Vec<Run> {
    if pairs.len() == 1 {
        return vec![Run::point(pairs[0].0, pairs[0].1)];
    }
    if pairs.len() > MAX_ANY {
        return cover(pairs);
    }
    let mut v: Vec<(u32, u32)> = pairs.to_vec();
    v.sort_unstable();
    let set: crate::det::HashSet<(u32, u32)> = v.iter().copied().collect();
    // The sources of the links of each step.
    let mut links: HashMap<(u32, u32), Vec<u32>> = HashMap::default();
    for i in 0..v.len() {
        for j in i + 1..v.len() {
            let (a, b) = (v[i], v[j]);
            if b.1 >= a.1 {
                links.entry((b.0 - a.0, b.1 - a.1)).or_default().push(i as u32)
            }
        }
    }
    // Maximal stretches (len, sr, sc, r, c), from the sources that no link of the same step reaches.
    let mut st: Vec<(u32, u32, u32, u32, u32)> = Vec::new();
    for (&(sr, sc), src) in &links {
        for &i in src {
            let (r, c) = v[i as usize];
            if r >= sr && c >= sc && set.contains(&(r - sr, c - sc)) {
                continue;
            }
            let mut len = 2;
            while set.contains(&(r + sr * len, c + sc * len)) {
                len += 1
            }
            st.push((len, sr, sc, r, c))
        }
    }
    st.sort_unstable_by(|a, b| {
        b.0.cmp(&a.0)
            .then((a.1 as u64 + a.2 as u64).cmp(&(b.1 as u64 + b.2 as u64)))
            .then(a.1.cmp(&b.1))
            .then(a.3.cmp(&b.3))
            .then(a.4.cmp(&b.4))
    });
    let mut used: crate::det::HashSet<(u32, u32)> = Default::default();
    let mut out = Vec::new();
    for (len, sr, sc, r, c) in st {
        let mut i = 0;
        while i < len {
            while i < len && used.contains(&(r + sr * i, c + sc * i)) {
                i += 1
            }
            let s = i;
            while i < len && !used.contains(&(r + sr * i, c + sc * i)) {
                i += 1
            }
            if i - s >= 2 {
                for k in s..i {
                    used.insert((r + sr * k, c + sc * k));
                }
                out.push(Run { r0: r + sr * s, sr, c0: c + sc * s, sc, len: i - s })
            }
        }
    }
    for &(r, c) in pairs {
        if !used.contains(&(r, c)) {
            out.push(Run::point(r, c))
        }
    }
    out.sort_unstable();
    out
}
/// The largest set that cover_any searches at every step.
pub const MAX_ANY: usize = 2048;

/// The list of a stack as a system's builder asks for it: extracted, apart by the placement's arrays.
pub fn extracted(st: &Stack, circs: &[&Circuit]) -> Terms {
    extract_refs(st, circs, &|ty| TagMaps::of(circs[ty]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runs_cover_each_pair_once() {
        let mut pairs: Vec<(u32, u32)> = (0..40).map(|i| (i, i + 3)).collect();
        pairs.extend((0..9).map(|i| (50, 2 * i)));
        pairs.extend((0..7).map(|i| (60 + 3 * i, 70)));
        pairs.extend([(90, 1), (91, 5)]);
        for cut in [cover(&pairs), cover_any(&pairs)] {
            let mut got: Vec<(u32, u32)> = cut.iter().flat_map(|r| r.pairs()).collect();
            got.sort();
            let mut want = pairs.clone();
            want.sort();
            assert_eq!(got, want);
            assert!(cut.len() <= 6, "{} runs", cut.len());
        }
    }
}
