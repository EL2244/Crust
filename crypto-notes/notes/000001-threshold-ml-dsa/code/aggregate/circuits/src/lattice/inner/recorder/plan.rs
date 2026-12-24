//! The plan: where the rows and cells of a recording go, which fixes the table's blocks, and the wirings
//! gamma, beta and alpha (aggregate-inner-proof.md, section 6). The verifier reads only its result, the table
//! without words.

use super::super::link;
use super::pack::*;
use super::*;

impl Rec {
    /// The table of this recording, without words, and each row's place by the order of its making.
    pub fn plan(&self) -> (XTab, Vec<usize>) {
        let n = self.rows.len();
        let lg = |k: usize| k.max(1).next_power_of_two().trailing_zeros() as usize;
        let site = |r: usize, s: &str| self.rows[r].site == Some(s);
        let ncell = |r: usize| self.rows[r].cells.len();
        // The rows of the closed blocks WE, WK and WA are those made by the loops of those names.
        let link: Vec<usize> = (0..n).filter(|&r| self.rows[r].class == Class::Link).collect();
        let we: Vec<usize> =
            (0..n).filter(|&r| site(r, "we") && self.rows[r].class == Class::Plain).collect();
        let wk: Vec<usize> =
            (0..n).filter(|&r| site(r, "wk") && self.rows[r].class == Class::Plain).collect();
        let wa: Vec<usize> =
            (0..n).filter(|&r| site(r, "wa") && self.rows[r].class == Class::Plain).collect();
        assert!(wa.len().is_power_of_two() || wa.is_empty(), "WA has {} rows, not a full block", wa.len());
        let form = self.form();
        for &r in we.iter().chain(&wk).chain(&wa) {
            assert_eq!(ncell(r), 1, "a WE or WK row with {} cells, not one", ncell(r));
            assert!(!self.is_mult(r), "a WE or WK row used as a multiplier")
        }
        // WE and WK are full blocks, and each link row is one of section 5's, once.
        assert!(we.len().is_power_of_two(), "WE has {} rows, not a full block", we.len());
        assert!(wk.len().is_power_of_two(), "WK has {} rows, not a full block", wk.len());
        {
            let mut seen = HashSet::default();
            for &r in &link {
                let (c, i) = self.rows[r].link.unwrap();
                assert!(
                    match c {
                        0 => (i as usize) < 64 * ring_check::SEGMENTS,
                        1 => (i as usize) < 64 * DF,
                        2 => !wa.is_empty() && (i as usize) < 64 * link::NSEG_A,
                        _ => false,
                    },
                    "link row of class {c} index {i} outside the link's classes"
                );
                assert!(seen.insert((c, i)), "link row ({c}, {i}) twice")
            }
        }
        assert!(
            !link.iter().any(|r| self.is_mult(*r) || ncell(*r) > 0),
            "a link row with cells or used as a multiplier"
        );
        let (inwe, inwk): (HashSet<usize>, HashSet<usize>) =
            (we.iter().chain(&wa).copied().collect(), wk.iter().copied().collect());
        // MC holds every other row with cells, and ONE.
        let mc_rows: Vec<usize> = (0..n)
            .filter(|&r| {
                self.rows[r].class != Class::Link
                    && !inwe.contains(&r)
                    && !inwk.contains(&r)
                    && (ncell(r) > 0 || r == 0)
            })
            .collect();
        for r in 0..n {
            if self.rows[r].class != Class::Link && !inwe.contains(&r) && !inwk.contains(&r) && r != 0 {
                assert!(ncell(r) > 0, "a plain row without cells")
            }
        }
        // 0 for MULT (ONE and the multipliers), 1 for CK, 2 for the other rows of MC.
        let cls = |r: usize| -> u8 {
            if r == 0 || self.is_mult(r) {
                0
            } else if self.rows[r].class == Class::Check {
                1
            } else {
                2
            }
        };
        // A run: the rows of one rank in one run of a loop, in iteration order. A row that no loop made is a
        // run alone.
        let runs_of = |rows: &[usize]| -> Vec<Vec<Option<usize>>> {
            let mut by: HashMap<(u32, u32), Vec<Option<usize>>> = HashMap::default();
            let mut order = vec![];
            let mut single = vec![];
            for &r in rows {
                match self.rows[r].key {
                    Some((inv, ord, it)) => {
                        let e = by.entry((inv, ord)).or_insert_with(|| {
                            order.push((inv, ord));
                            vec![None; self.inv_n[inv as usize] as usize]
                        });
                        e[it as usize] = Some(r)
                    }
                    None => single.push(r),
                }
            }
            let mut runs: Vec<Vec<Option<usize>>> =
                order.into_iter().map(|k| by.remove(&k).unwrap()).collect();
            runs.extend(single.into_iter().map(|r| vec![Some(r)]));
            runs
        };
        // A block: the rows of first, then the runs packed. It gives log2 of its size and each row's offset.
        let pack = |runs: &[Vec<Option<usize>>], first: &[usize]| -> (usize, Vec<(usize, usize)>) {
            let mut used = vec![true; first.len()];
            let mut out: Vec<(usize, usize)> = first.iter().enumerate().map(|(i, &r)| (r, i)).collect();
            out.extend(pack_into(&mut used, runs));
            (lg(used.iter().rposition(|u| *u).map_or(1, |p| p + 1)), out)
        };
        let part =
            |c: u8| -> Vec<usize> { mc_rows.iter().copied().filter(|&r| r != 0 && cls(r) == c).collect() };
        let (lm, mult_at) = pack(&runs_of(&part(0)), &[0]);
        let (lck, ck_at) = pack(&runs_of(&part(1)), &[]);
        let other_runs = runs_of(&part(2));
        let lk = form.lk();
        let (lwe, lwk, lwa) = (lg(we.len()), lg(wk.len()), lg(wa.len()));
        // MC: the rows taken (the link rows, where MC covers the link block), then WK if it lies inside, MULT
        // and CK, each aligned to its size at the first free place, then the other runs.
        let fill_mc =
            |taken: &[usize], wk_inside: bool| -> (Vec<bool>, usize, usize, usize, Vec<(usize, usize)>) {
                let mut used = vec![false; 8];
                for &p in taken {
                    if used.len() <= p {
                        used.resize(p + 1, false)
                    }
                    used[p] = true
                }
                let block = |used: &mut Vec<bool>, l: usize, min: usize| -> usize {
                    let s = 1usize << l;
                    let mut o = min.div_ceil(s) * s;
                    loop {
                        if used.len() < o + s {
                            used.resize(o + s, false)
                        }
                        if used[o..o + s].iter().all(|u| !u) {
                            for x in o..o + s {
                                used[x] = true
                            }
                            return o;
                        }
                        o += s
                    }
                };
                let wk_off = if wk_inside { block(&mut used, lwk, 0) } else { 0 };
                // ONE, MULT's first row, lies outside the link block.
                let mo = block(&mut used, lm, if taken.is_empty() { 0 } else { 1 << lk });
                // Rows are tight, so CK and the other rows may take MULT's free rows.
                used[mo..mo + (1 << lm)].fill(false);
                for &(_, o) in &mult_at {
                    used[mo + o] = true
                }
                let co = block(&mut used, lck, 0);
                let oa = pack_into(&mut used, &other_runs);
                (used, mo, co, wk_off, oa)
            };
        let size = |u: &Vec<bool>| lg(u.iter().rposition(|x| *x).map_or(1, |p| p + 1)).max(3);
        // Case A: MC is a block of its own. WK, if it has at most 256 rows, lies in the link block's unused
        // rows from 1,792, or from 3,328 beside WA.
        let (ua, moa, coa, _, oaa) = fill_mc(&[], false);
        let lmca = size(&ua);
        let wk_in_hole = lwk <= 8;
        let mut blocks: Vec<(usize, u8)> = vec![(lwe, 0), (lmca, 1)];
        if !wk_in_hole {
            blocks.push((lwk, 2))
        }
        if !wa.is_empty() {
            blocks.push((lwa, 3))
        }
        blocks.sort_by_key(|x| std::cmp::Reverse(x.0));
        let mut ata = [0usize; 4];
        let mut enda = 1usize << lk;
        for &(l, k) in &blocks {
            enda = enda.div_ceil(1 << l) << l;
            ata[k as usize] = enda;
            enda += 1 << l
        }
        if wk_in_hole {
            ata[2] = if wa.is_empty() { 1792 } else { 64 * (link::SEG_LA + link::NSEG_A) }
        }
        let lra = lg(enda).max(lk).max(3);
        // Case B, taken if it needs fewer rows: MC starts at row 0 and covers the link block and WK, and WE
        // lies outside; WA follows WE.
        let link_pos: Vec<usize> = link
            .iter()
            .map(|&r| {
                let (c, i) = self.rows[r].link.unwrap();
                64 * [0, ring_check::SEGMENTS, link::SEG_LA][c as usize] + i as usize
            })
            .collect();
        let (ub, mob, cob, wkb, oab) = fill_mc(&link_pos, true);
        let lmcb = size(&ub).max(lk);
        let web = (1usize << lmcb).div_ceil(1 << lwe) << lwe;
        let endb = (1usize << lmcb).max(web + (1 << lwe));
        let wab = if wa.is_empty() { 0 } else { endb.next_multiple_of(1 << lwa) };
        let lrb = lg(endb.max(wab + wa.len())).max(3);
        let case_b = lrb < lra;
        let (lmc, mc0, mo, co, oa, at, lr) = if case_b {
            (lmcb, 0, mob, cob, oab, [web, 0, wkb, wab], lrb)
        } else {
            (lmca, ata[1], moa, coa, oaa, ata, lra)
        };
        let mut pos = vec![usize::MAX; n];
        for (k, &r) in link.iter().enumerate() {
            pos[r] = link_pos[k]
        }
        for (x, &r) in we.iter().enumerate() {
            pos[r] = at[0] + x
        }
        for (x, &r) in wk.iter().enumerate() {
            pos[r] = at[2] + x
        }
        for (x, &r) in wa.iter().enumerate() {
            pos[r] = at[3] + x
        }
        for &(r, o) in &mult_at {
            pos[r] = mc0 + mo + o
        }
        for &(r, o) in &ck_at {
            pos[r] = mc0 + co + o
        }
        for &(r, o) in &oa {
            pos[r] = mc0 + o
        }
        assert!(pos.iter().all(|&p| p != usize::MAX), "a row without a place");
        {
            let mut seen = vec![false; 1 << lr];
            for &p in &pos {
                assert!(!seen[p], "two rows at {p}");
                seen[p] = true
            }
        }
        // The rows whose cells go through MC's tree: MC's, and WK's in case B.
        let mc_cells_rows: Vec<usize> =
            if case_b { mc_rows.iter().chain(&wk).copied().collect() } else { mc_rows.clone() };
        let ncells = self.ncells();
        let mut cpos = vec![usize::MAX; ncells];
        let mut cruns: Vec<Vec<Option<usize>>> = vec![];
        // The cells of WE, WA and, in case A, WK go in row order in aligned blocks, and MC's by runs of (loop
        // run, rank, cell in the row). At these loops the cells go iteration by iteration instead: cell =
        // base + M it + q, with q the cell's place in its iteration and M the power of two at or above an
        // iteration's cells.
        const ITMAJ: [&str; 6] = ["y_q", "D0", "D1", "D2", "D3", "tf"];
        let itmaj = |r: usize| self.rows[r].site.is_some_and(|s| ITMAJ.contains(&s));
        let mut itm: HashMap<u32, (usize, HashMap<u32, usize>)> = HashMap::default();
        {
            let mut first: HashMap<u32, Vec<(u32, usize)>> = HashMap::default();
            for &r in &mc_cells_rows {
                if let (true, Some((inv, ord, 0))) = (itmaj(r), self.rows[r].key) {
                    first.entry(inv).or_default().push((ord, ncell(r)))
                }
            }
            for (inv, mut v) in first {
                v.sort();
                let mut q = 0;
                let mut offs = HashMap::default();
                for (o, k) in v {
                    offs.insert(o, q);
                    q += k
                }
                itm.insert(inv, (q.next_power_of_two(), offs));
            }
        }
        let mut aligns: Vec<usize> = vec![];
        {
            let mut by: HashMap<(u32, u32, usize), Vec<Option<usize>>> = HashMap::default();
            let mut order = vec![];
            let mut byi: HashMap<u32, Vec<Option<usize>>> = HashMap::default();
            let mut iorder = vec![];
            for &r in &mc_cells_rows {
                for (p, c) in self.row_cells(r).enumerate() {
                    match self.rows[r].key {
                        Some((inv, ord, it)) if itm.contains_key(&inv) && itm[&inv].1.contains_key(&ord) => {
                            let (m, offs) = &itm[&inv];
                            let e = byi.entry(inv).or_insert_with(|| {
                                iorder.push(inv);
                                vec![None; self.inv_n[inv as usize] as usize * *m]
                            });
                            e[it as usize * *m + offs[&ord] + p] = Some(c)
                        }
                        Some((inv, ord, it)) => {
                            let e = by.entry((inv, ord, p)).or_insert_with(|| {
                                order.push((inv, ord, p));
                                vec![None; self.inv_n[inv as usize] as usize]
                            });
                            e[it as usize] = Some(c)
                        }
                        None => cruns.push(vec![Some(c)]),
                    }
                }
            }
            let mut v: Vec<Vec<Option<usize>>> = iorder
                .iter()
                .map(|k| {
                    aligns.push(itm[k].0);
                    byi.remove(k).unwrap()
                })
                .collect();
            v.extend(order.into_iter().map(|k| by.remove(&k).unwrap()));
            v.append(&mut cruns);
            cruns = v;
        }
        let (lcm, mc_cells) = {
            let mut used = vec![];
            let out = pack_aligned(&mut used, &cruns, &aligns);
            (lg(used.iter().rposition(|u| *u).map_or(1, |p| p + 1)), out)
        };
        // The cells of WE, WA and (case A) WK come first, aligned. MC's follow from the next multiple of 64.
        let mut cblocks: Vec<(usize, u8)> = vec![(lcm, 1), (lwe, 0)];
        if !case_b {
            cblocks.push((lwk, 2))
        }
        if !wa.is_empty() {
            cblocks.push((lwa, 3))
        }
        cblocks.sort_by_key(|x| (x.1 == 1, std::cmp::Reverse(x.0)));
        let mc_len = mc_cells.iter().map(|x| x.1 + 1).max().unwrap_or(0);
        let mut cat = [0usize; 4];
        let mut cend = 0usize;
        for &(l, k) in &cblocks {
            if k == 1 {
                cend = cend.next_multiple_of(64);
                cat[1] = cend;
                cend += mc_len
            } else {
                cend = cend.div_ceil(1 << l) << l;
                cat[k as usize] = cend;
                cend += 1 << l
            }
        }
        for (x, &r) in we.iter().enumerate() {
            cpos[self.rows[r].cells.start as usize] = cat[0] + x
        }
        for (x, &r) in wa.iter().enumerate() {
            cpos[self.rows[r].cells.start as usize] = cat[3] + x
        }
        if !case_b {
            for (x, &r) in wk.iter().enumerate() {
                cpos[self.rows[r].cells.start as usize] = cat[2] + x
            }
        }
        for &(c, o) in &mc_cells {
            cpos[c] = cat[1] + o
        }
        assert!(cpos.iter().all(|&p| p != usize::MAX), "a cell without a place");
        let lcl = lg(cend).max(3);
        // O3's four regions of 2^le entries, TAU, KP, EH and CLEAR; half gives the half-word that alpha reads
        // for a limb, and v1 the entry of V1 that beta reads for a base.
        let le = lr.max(lg(self.nkeys)).max(lg(self.nclear.div_ceil(TW))).max(3);
        let (kp, ehat_at, clear_at) = (TW << le, 2 * (TW << le), 3 * (TW << le));
        let l3 = LTW + le + 2;
        let half = |l: Limb| -> u32 {
            (match l {
                Limb::Half(c, h) => 2 * (clear_at + c) + h,
                Limb::Of(Loc::Row(r), v) => 2 * (pos[r] * TW + v / 2) + v % 2,
                Limb::Of(Loc::Clear(c), v) => 2 * (clear_at + c + v / 2) + v % 2,
                Limb::Of(Loc::Field(c, h), _) => 2 * (clear_at + c) + h,
                Limb::Of(Loc::Ehat(k), v) => 2 * (ehat_at + k * TW + v / 2) + v % 2,
            }) as u32
        };
        let mult = mc0 + mo;
        let ntab = XTab { lr, lm, mult, ..Default::default() };
        let v1 = |b: Base| -> u32 {
            match b {
                Base::Rt(r) => pos[r] as u32,
                Base::B(a, v) => {
                    assert!(pos[a] >= mult && pos[a] < mult + (1 << lm), "multiplier outside MULT");
                    ntab.v1_b(pos[a] - mult, v)
                }
            }
        };
        let (mut beta, mut alpha) = (vec![NONE; DFP << lcl], vec![NONE; DFP << lcl]);
        for c in 0..self.ncells() {
            let slots = self.cell_slots(c);
            for (s, &(b, l)) in slots.iter().enumerate() {
                beta[cpos[c] * DFP + s] = v1(b);
                alpha[cpos[c] * DFP + s] = half(l)
            }
        }
        let mut gamma = vec![NONE; 1 << (lr + LG)];
        for r in 0..n {
            for (s, c) in self.row_cells(r).enumerate() {
                gamma[(pos[r] << LG) + s] = cpos[c] as u32
            }
        }
        let mut class = vec![Class::Plain; 1 << lr];
        for r in 0..n {
            class[pos[r]] = self.rows[r].class
        }
        let link_at = link
            .iter()
            .map(|&r| {
                let (c, i) = self.rows[r].link.unwrap();
                (c, i, pos[r] as u32)
            })
            .collect();
        let skel = XTab {
            lr,
            lm,
            mult,
            lc: lcl,
            l3,
            le,
            kp,
            ehat: ehat_at,
            clear: clear_at,
            nclear: self.nclear,
            nkeys: self.nkeys,
            words: vec![],
            gamma: gamma.into(),
            beta: beta.into(),
            alpha: alpha.into(),
            lk,
            we: (at[0], lwe),
            wk: (at[2], lwk),
            ck: (mc0 + co, lck),
            mc: (mc0, lmc),
            wec: cat[0],
            wkc: cat[2],
            wa: (at[3], lwa),
            wac: cat[3],
            one: pos[0],
            link_at,
            class,
        };
        (skel, pos)
    }
}
