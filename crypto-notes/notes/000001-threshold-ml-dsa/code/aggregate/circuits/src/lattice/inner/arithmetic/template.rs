//! The structure that the closed forms of R1, R2 and R5 assume of a class's arithmetic table
//! (aggregate-inner-proof.md, section 6). Each class build runs the check, and a table that fails it is
//! refused.

use super::*;

/// Refuses the table unless:
/// - the blocks lie aligned inside the rows, MC has at least eight rows, and the link block has the form's
///   size; WA, if any, lies apart from the link block, MC, WE, WK and ONE;
/// - CK and MULT lie in MC, and WE, and WK outside MC, lie apart from MC and from each other;
/// - ONE has no cell and lies outside WE, WK and CK; the link rows are exactly the rows of section 5's table
///   that have factors, and have no cells; CK holds every check row and no other row with cells;
/// - each row of WE, WK outside MC and WA has the one cell wec + x, wkc + x or wac + x, in an aligned block
///   of cells; every other row with cells lies in MC, and a row's cells are packed from slot 0;
/// - alpha and beta are empty together; alpha reads lanes below nine of a row's TAU entry or of an EH
///   entry below the key count, or half-words of CLEAR that hold a limb of an item or of a constant (limbs),
///   and only in the columns that O3 holds (kept); beta reads neither an Rk base nor padding;
/// - a cell is read once if it has a slot, and never otherwise;
/// - the rows form a straight-line program, and four of them are checks with cells.
///
/// Under these conditions a value that the prover sends either has a weight in some row or is pinned by R7 or
/// R8. That the program makes the checks of section 5 is not tested here: a test runs it against them.
pub(crate) fn template_check(
    t: &XTab,
    lay: &TableLayout,
    kept: &[usize],
    limbs: &[bool],
) -> Result<(), String> {
    macro_rules! clause {
        ($bad:expr, $($msg:tt)*) => {
            if $bad {
                return Err(format!($($msg)*));
            }
        };
    }
    let rows = t.rows();
    // The number of cells of row r: its slots are filled from 0.
    let ncell = |r: usize| t.gamma[r << LG..(r + 1) << LG].iter().filter(|x| **x != NONE).count();
    let inb = |r: usize, b: (usize, usize)| r >= b.0 && r < b.0 + (1 << b.1);
    let aligned = |b: (usize, usize)| b.0.is_multiple_of(1 << b.1) && b.0 + (1 << b.1) <= rows;
    let sh = t;
    let wk_out = wk_closed(sh);
    for (k, b) in [("WE", t.we), ("CK", t.ck), ("MULT", (t.mult, t.lm)), ("MC", t.mc)] {
        clause!(!aligned(b), "{k} block not aligned")
    }
    clause!(!aligned(t.wk), "WK block not aligned");
    let (form, wa) = (link::Form::of(t), t.wa != (0, 0));
    clause!(wa && !aligned(t.wa), "WA block not aligned");
    clause!(t.mc.1 < 3 || t.lk != form.lk(), "MC or link block size");
    clause!(
        !inb(t.ck.0, t.mc)
            || !inb(t.ck.0 + (1 << t.ck.1) - 1, t.mc)
            || !inb(t.mult, t.mc)
            || !inb(t.mult + (1 << t.lm) - 1, t.mc),
        "CK and MULT lie inside MC"
    );
    let apart = |a: (usize, usize), b: (usize, usize)| !inb(a.0, b) && !inb(b.0, a);
    clause!(
        t.we.1 > 0
            && (!apart(t.we, t.mc) || wk_out && t.wk.1 > 0 && !(apart(t.we, t.wk) && apart(t.wk, t.mc))),
        "the closed blocks overlap MC or each other"
    );
    clause!(
        wa && ![t.we, t.wk, t.mc, (0, t.lk), (t.one, 0)].into_iter().all(|b| apart(t.wa, b)),
        "WA overlaps another block"
    );
    clause!(t.class[t.one] != Class::One || ncell(t.one) != 0, "ONE has cells or is not ONE");
    for b in [t.we, t.ck] {
        clause!(inb(t.one, b), "ONE inside a block")
    }
    clause!(inb(t.one, t.wk), "ONE inside WK");
    // A row of the link block is a link row exactly where section 5's table gives it factors.
    for r in 0..rows {
        let in_link = r < 1 << t.lk;
        let fac = in_link && {
            let m = r >> 6;
            !link::factors_of(form, 0, m).is_empty() || !link::factors_of(form, 1, m).is_empty()
        };
        clause!(
            fac != (t.class[r] == Class::Link),
            "row {r}: link class {:?} against the link's factors {fac}",
            t.class[r]
        );
        clause!(fac && ncell(r) != 0, "link row {r} has cells");
        clause!(t.class[r] == Class::Check && !inb(r, t.ck), "check row {r} outside CK");
        clause!(
            inb(r, t.ck) && t.class[r] != Class::Check && ncell(r) != 0,
            "row {r} in CK with cells is not a check row"
        );
        let n = ncell(r);
        if n == 0 {
            continue;
        }
        if inb(r, t.we) || wk_out && inb(r, t.wk) || wa && inb(r, t.wa) {
            let (b, c0) = if inb(r, t.we) {
                (t.we, t.wec)
            } else if wa && inb(r, t.wa) {
                (t.wa, t.wac)
            } else {
                (t.wk, t.wkc)
            };
            clause!(
                n != 1 || t.gamma[r << LG] as usize != c0 + (r - b.0),
                "row {r} of WE/WK: one cell at slot 0 in row order"
            );
        } else {
            clause!(!inb(r, t.mc), "row {r} has cells outside MC, WE, WK")
        }
        clause!(t.gamma[r << LG..(r << LG) + n].contains(&NONE), "row {r}: cells not packed from slot 0");
    }
    // The closed blocks: every row has its one cell, and the cells' block is aligned.
    for (b, c0, on) in [(t.we, t.wec, true), (t.wk, t.wkc, wk_out), (t.wa, t.wac, wa)] {
        if !on {
            continue;
        }
        clause!((b.0..b.0 + (1 << b.1)).any(|r| ncell(r) == 0), "WE/WK not full (a row without its cell)");
        clause!(c0 % (1 << b.1) != 0, "a WE/WK cell block not aligned");
    }
    let hb = t.lr - t.lm;
    for i in 0..t.alpha.len() {
        let (h, b) = (t.alpha[i], t.beta[i]);
        clause!((h == NONE) != (b == NONE), "slot {i}: alpha and beta not empty together");
        if h == NONE || b == NONE {
            continue;
        }
        let w = h as usize / 2;
        let (r, o) = (w / (TW << t.le), w % (TW << t.le));
        let (e, ww) = (o / TW, o % TW);
        let lane = 2 * ww + h as usize % 2;
        let ok = match r {
            R_TAU => e < rows && lane < DF,
            R_EHAT => e < t.nkeys && lane < DF,
            R_CLEAR => limbs.get(2 * o + h as usize % 2) == Some(&true),
            _ => false,
        };
        clause!(!ok, "slot {i}: alpha into region {r} entry {e} word {ww}");
        let j = lay.cols.iter().position(|c| *c == (r, ww, e >> lay.hc));
        clause!(!j.is_some_and(|j| kept.contains(&j)), "slot {i}: alpha into a column that O3 does not hold");
        let g = b as usize >> t.lm;
        clause!(g >= (2 << hb) + DF - 1, "slot {i}: beta into V1's padding");
        clause!(g >> hb == 1, "slot {i}: beta into Rk");
    }
    // Each cell is read by one row at most, and exactly when it has a slot.
    let mut seen = vec![0u32; 1 << t.lc];
    for &c in t.gamma.iter().filter(|x| **x != NONE) {
        clause!(c as usize >= seen.len(), "gamma beyond the cells");
        if (c as usize) < seen.len() {
            seen[c as usize] += 1
        }
    }
    for c in 0..1usize << t.lc {
        let live = (0..DFP).any(|s| t.beta[c * DFP + s] != NONE);
        clause!(seen[c] > 1 || (seen[c] == 1) != live, "cell {c} used {} times, live {live}", seen[c])
    }
    let checks = (0..rows).filter(|r| t.class[*r] == Class::Check && ncell(*r) > 0).count();
    clause!(checks != 4, "{checks} check rows have cells");
    clause!(program_order(t).is_none(), "a row reads itself");
    Ok(())
}
/// The slots of row r, each as its base and its half-word.
pub(crate) fn slots(t: &XTab, r: usize) -> impl Iterator<Item = (usize, usize)> {
    let cells = t.gamma[r << LG..(r + 1) << LG].iter().take_while(|c| **c != NONE);
    let all = cells.flat_map(|c| DFP * *c as usize..DFP * (*c as usize + 1));
    all.filter(|s| t.beta[*s] != NONE).map(|s| (t.beta[s] as usize, t.alpha[s] as usize))
}
/// The row whose value a base takes, and the power of X that multiplies it.
pub(crate) fn base_row(t: &XTab, b: usize) -> (usize, usize) {
    if b < t.rows() { (b, 0) } else { (t.mult + b % (1 << t.lm), ((b - 2 * t.rows()) >> t.lm) + 1) }
}
/// An order of the rows in which each reads earlier rows alone, if there is one.
pub(crate) fn program_order(t: &XTab) -> Option<Vec<usize>> {
    let reads = |r: usize| {
        let limb = |a: usize| (a / (2 * TW) < 1 << t.le).then_some(a / (2 * TW));
        slots(t, r).flat_map(move |(b, a)| [Some(base_row(t, b).0), limb(a)]).flatten()
    };
    let (mut waits, mut readers) = (vec![0; t.rows()], vec![vec![]; t.rows()]);
    for (r, x) in (0..t.rows()).flat_map(|r| reads(r).map(move |x| (r, x))) {
        waits[r] += 1;
        readers[x].push(r)
    }
    let mut order: Vec<usize> = (0..t.rows()).filter(|r| waits[*r] == 0).collect();
    let mut at = 0;
    while let Some(&x) = order.get(at) {
        at += 1;
        for &r in &readers[x] {
            waits[r] -= 1;
            if waits[r] == 0 {
                order.push(r)
            }
        }
    }
    (order.len() == t.rows()).then_some(order)
}
