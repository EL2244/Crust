//! The layout of CLEAR, and the checks that a class build makes of a recorded table.

use super::*;

impl Rec {
    /// Whether the link rows are exactly those of section 5's table: LS at every index l + 64 m, LK at every
    /// index l + 64 v, and, where the slots hold their own keys, the rows of their keys and no row for tr.
    pub(crate) fn check_link_classes(&self) -> Result<(), String> {
        use super::ring_check::CLASS_LK;
        use super::ring_check::CLASS_LS;
        use super::ring_check::LO;
        let got: HashSet<(u8, u32)> = self.rows.iter().filter_map(|r| r.link).collect();
        let any = self.form() == super::super::link::Form::Any;
        let want: HashSet<(u8, u32)> = (0..ring_check::SEGMENTS * LO)
            .filter(|x| !any || x / LO != ring_check::SEG_TR)
            .map(|x| (CLASS_LS, x as u32))
            .chain((0..LO * DF).map(|x| (CLASS_LK, x as u32)))
            .chain(
                (0..any as usize * LO * super::super::link::NSEG_A).map(|x| (ring_check::CLASS_LA, x as u32)),
            )
            .collect();
        if got == want {
            Ok(())
        } else {
            Err(format!(
                "link rows: {} outside the link's classes, {} of them missing",
                got.difference(&want).count(),
                want.difference(&got).count()
            ))
        }
    }
}
/// What plan promises of a table: aligned blocks; MULT and CK's first row in MC; ONE as MULT's first row,
/// outside the link block; rows with cells only in MC, WE, WK and WA; one cell each, in order from wec, wkc
/// and wac, in WE, WA and WK outside MC; check rows in CK.
pub(crate) fn check_layout(t: &XTab) -> Result<(), String> {
    let inb = |p: usize, b: (usize, usize)| p >> b.1 == b.0 >> b.1;
    let ncell = |p: usize| (0..1 << LG).filter(|&s| t.gamma[(p << LG) + s] != NONE).count();
    if !t.mc.0.is_multiple_of(1 << t.mc.1)
        || !t.we.0.is_multiple_of(1 << t.we.1)
        || !t.wk.0.is_multiple_of(1 << t.wk.1)
        || !t.wa.0.is_multiple_of(1 << t.wa.1)
        || !t.mult.is_multiple_of(1 << t.lm)
        || !t.ck.0.is_multiple_of(1 << t.ck.1)
    {
        return Err("a block is not aligned".into());
    }
    if !(inb(t.mult, t.mc)
        && inb(t.mult + (1 << t.lm) - 1, t.mc)
        && inb(t.ck.0, t.mc)
        && t.one == t.mult
        && t.one >> t.lk != 0)
    {
        return Err("MULT, CK or ONE misplaced".into());
    }
    let wk_closed = !inb(t.wk.0, t.mc);
    for p in 0..t.rows() {
        let (c, w, k) = (inb(p, t.mc), t.we.1 > 0 && inb(p, t.we), t.wk.1 > 0 && inb(p, t.wk));
        let a = t.wa.1 > 0 && inb(p, t.wa);
        if a && (ncell(p) != 1 || t.gamma[p << LG] as usize != t.wac + (p - t.wa.0)) {
            return Err(format!("WA cell order at row {p}"));
        }
        if ncell(p) > 0 && !(c || w || k || a) {
            return Err(format!("row {p} has cells outside MC, WE, WK"));
        }
        if w || (k && wk_closed) {
            let (b, c0) = if w { (t.we, t.wec) } else { (t.wk, t.wkc) };
            if ncell(p) != 1 || t.gamma[p << LG] as usize != c0 + (p - b.0) {
                return Err(format!("WE/WK cell order at row {p}"));
            }
        }
        if t.class[p] == Class::Check && !inb(p, t.ck) {
            return Err(format!("check row {p} outside CK"));
        }
    }
    Ok(())
}
/// The words that a challenge takes in CLEAR.
pub(crate) const CHS: usize = DF.next_power_of_two();
/// The clear items' words as CLEAR holds them, and the offset of each item. In transcript order, a challenge
/// takes CHS words, an opened row of the key table a power of two of at least 128 and any other item its
/// length, in blocks that start at a multiple of 16 (of the row's length for an opened row), so that the
/// reads lie in CLEAR as in the transcript's calls.
pub fn clear_layout(items: &[(ring_check::Kind, Vec<u64>)]) -> (Vec<u64>, Vec<usize>) {
    use super::ring_check::Kind;
    let leaf = |n: usize| n.next_power_of_two().max(128);
    let mut offs = vec![0usize; items.len()];
    let (mut off, mut prev) = (0usize, None);
    for (i, it) in items.iter().enumerate() {
        let s = if it.0 == Kind::Chal {
            CHS
        } else if it.0 == Kind::Opened {
            leaf(it.1.len())
        } else {
            it.1.len()
        };
        let fits = off % 16 + it.1.len() <= 16 && off % 16 != 0;
        // An item continues the block after one of its own kind, and a challenge after a read if it fits the
        // 16 words begun.
        let cont = match (prev, it.0) {
            (Some(Kind::Read), Kind::Read) => true,
            (Some(Kind::Read), Kind::Chal) => fits,
            (Some(Kind::Chal), Kind::Chal) => true,
            (Some(a), b) => a == b && (b == Kind::Opened || b == Kind::Stmt),
            _ => false,
        };
        if !cont {
            off = off.next_multiple_of(if it.0 == Kind::Opened { s } else { 16 })
        }
        assert!(it.1.len() <= s, "a clear item longer than its stride");
        offs[i] = off;
        off += s;
        prev = Some(it.0);
    }
    let mut words = vec![0u64; off.next_multiple_of(16)];
    for (it, &o) in items.iter().zip(&offs) {
        words[o..o + it.1.len()].copy_from_slice(&it.1)
    }
    (words, offs)
}
