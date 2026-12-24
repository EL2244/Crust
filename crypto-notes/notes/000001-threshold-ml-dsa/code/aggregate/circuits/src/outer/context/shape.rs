//! The context that records a circuit.
use super::super::layout::ANDS;
use super::super::layout::COLS;
use super::super::layout::Class;
use super::super::layout::Layout;
use super::*;

/// A symbolic variable. Its top four bits give its kind.
pub type Var = u64;
/// A free word.
pub const K_WIRE: u64 = 0;
/// A column of a call.
pub const K_CALL: u64 = 1;
/// A word of an AND slot.
pub const K_AND: u64 = 2;
/// A word of the statement.
pub const K_STMT: u64 = 3;
/// A logical address that is already fixed.
pub(crate) const K_RAW: u64 = 4;
#[inline(always)]
fn var(k: u64, x: u64) -> Var {
    k << 60 | x
}
/// A linear combination, sorted, with no zero coefficient.
pub type Lc = Vec<(Var, E)>;

/// Records a circuit. The tied lanes of a call become linear rows when it runs, so that calls of one kind give one
/// pattern.
pub struct Shape {
    /// The rows of the first three matrices.
    pub plain: [Csr<Var>; 3],
    /// The groups: 16 rows each.
    pub grp: [Csr<Var>; 3],
    /// The linear rows.
    pub lin: Csr<Var>,
    /// The words of each free item: one, or the limbs of an element.
    pub wsz: Vec<u8>,
    pub(crate) words: u64,
    pub(crate) lanes_set: Vec<u32>,
    pub(crate) lanes_fixed: Vec<Vec<(u8, Lc)>>,
    /// The calls in the order in which they ran.
    pub run_order: Vec<u32>,
    /// For each linear row, the call whose lanes it ties and its row among that call's, or `u32::MAX`.
    pub lin_call: Vec<(u32, u8)>,
    /// AND slots so far.
    pub nand: u64,
    /// Words of the statement so far.
    pub nstmt: usize,
    pub(crate) pend: Vec<Lc>,
    /// The named loops.
    pub ev: Vec<Ev>,
    pub(crate) children: Vec<Child>,
    /// The number of claims of each fold.
    pub folds: Vec<usize>,
    pub(crate) fold_notes: Vec<Fold>,
    pub(crate) checks: usize,
    /// Calls below this number were opened outside the current iteration of `par_each`.
    pub(super) floor: usize,
    pub(super) salt: Option<[Lc; super::super::hash::SALT_WORDS]>,
    /// The first word, the length and the name of each named hint.
    #[cfg(test)]
    pub(crate) named: Vec<(u64, usize, &'static str)>,
}
impl Default for Shape {
    fn default() -> Self {
        Self::new()
    }
}
impl Shape {
    /// An empty circuit.
    pub fn new() -> Self {
        Self {
            plain: Default::default(),
            grp: Default::default(),
            lin: Csr::new(),
            wsz: Vec::new(),
            words: 0,
            lanes_set: Vec::new(),
            lanes_fixed: Vec::new(),
            run_order: Vec::new(),
            lin_call: Vec::new(),
            nand: 0,
            nstmt: 1,
            pend: Vec::new(),
            ev: Vec::new(),
            children: Vec::new(),
            folds: Vec::new(),
            fold_notes: Vec::new(),
            checks: 0,
            floor: 0,
            salt: None,
            #[cfg(test)]
            named: Vec::new(),
        }
    }
    pub(super) fn w1(v: Var) -> Lc {
        vec![(v, E::ONE)]
    }
    /// Closes the linear row that pending words share.
    pub fn flush(&mut self) {
        if !self.pend.is_empty() {
            let p = core::mem::take(&mut self.pend);
            let r = self.join(&p);
            self.lin.push(&r);
            self.lin_call.push((u32::MAX, 0))
        }
    }
    /// The counts at this point.
    pub fn mark(&self) -> Mark {
        Mark {
            wires: self.wsz.len() as u32,
            calls: self.run_order.len() as u32,
            ands: self.nand as u32,
            rows: self.plain[0].rows() as u32,
            groups: (self.grp[0].rows() / GROUP) as u32,
            lins: self.lin.rows() as u32,
        }
    }
    /// What the circuit allocates.
    pub fn counts(&self) -> Counts {
        Counts {
            calls: self.run_order.len(),
            ands: self.nand as usize,
            words: self.words as usize,
            ewires: self.wsz.iter().filter(|&&s| s as usize == ED && ED > 1).count(),
            rows: self.plain[0].rows(),
            groups: self.grp[0].rows() / GROUP,
            lins: self.lin.rows() + (!self.pend.is_empty()) as usize,
            stmt: self.nstmt,
            nonzeros: self.plain.iter().chain(&self.grp).chain([&self.lin]).map(|m| m.ent.len()).sum(),
        }
    }
    /// Ends the recording with a placement.
    #[expect(
        clippy::needless_range_loop,
        reason = "k names one of the three matrices across self.plain, self.grp and mats"
    )]
    pub(crate) fn finish_placed(mut self, lay: Layout, place: Placement) -> Circuit {
        self.flush();
        assert!(self.lanes_set.iter().all(|&m| m == u32::MAX), "a call was left open");
        assert!(lay.mu <= 32, "logical addresses are u32");
        lay.check();
        let counts = self.counts();
        let uinst: Vec<u32> = {
            let mut v = vec![0u32; self.lanes_set.len()];
            for (k, &u) in self.run_order.iter().enumerate() {
                v[u as usize] = place.call[k]
            }
            v
        };
        let at = |v: Var| -> u32 {
            let x = v & ((1 << 60) - 1);
            (match v >> 60 {
                K_WIRE => place.wire[x as usize] as usize,
                K_CALL => COLS * uinst[(x >> 6) as usize] as usize + (x & 63) as usize,
                K_AND => {
                    let s = place.and[(x >> 2) as usize] as usize;
                    COLS * (s / ANDS) + s % ANDS + ANDS * (x & 3) as usize
                }
                K_STMT => lay.stmt(x as usize),
                K_RAW => x as usize,
                _ => unreachable!(),
            }) as u32
        };
        let map = |r: &[(Var, E)]| -> Vec<(u32, E)> {
            let mut o: Vec<(u32, E)> = r.iter().map(|&(v, e)| (at(v), e)).collect();
            o.sort_unstable_by_key(|t| t.0);
            o
        };
        let mut mats: [Csr<u32>; 4] = Default::default();
        for k in 0..3 {
            let mut rows: Vec<(u32, Vec<(u32, E)>)> =
                Vec::with_capacity(self.plain[k].rows() + self.grp[k].rows());
            for (i, &x) in place.row.iter().enumerate() {
                rows.push((x, map(self.plain[k].row(i))))
            }
            for (g, &n) in place.group.iter().enumerate() {
                for r in 0..GROUP {
                    rows.push((r as u32 + GROUP as u32 + 32 * n, map(self.grp[k].row(GROUP * g + r))))
                }
            }
            mats[k] = dense(rows);
        }
        mats[3] = dense(place.lin.iter().enumerate().map(|(i, &x)| (x, map(self.lin.row(i)))).collect());
        let plan = self.plan(&lay, &place);
        Circuit {
            lay,
            mats,
            place,
            run_order: self.run_order,
            counts,
            sites: self.ev,
            children: self.children,
            folds: self.folds,
            fold_notes: self.fold_notes,
            checks: self.checks,
            plan,
        }
    }
}
impl Shape {
    pub(super) fn plan(&self, lay: &Layout, p: &Placement) -> Plan {
        // A witness run writes through these addresses unchecked, so they are checked here, whatever the placer did.
        let (top, rows) = (lay.top() as u32, 1u32 << lay.m());
        assert!(
            p.wire.iter().all(|&a| a < top)
                && p.call.iter().all(|&n| (n as usize) < lay.calls())
                && p.and.iter().all(|&s| (s as usize / ANDS) < lay.instances())
        );
        assert!(
            p.row.iter().all(|&x| x < rows && x >> 4 & 1 == 0 && x != 0)
                && p.group.iter().all(|&n| n < 1 << lay.mi)
                && p.lin.iter().all(|&x| x < rows)
        );
        assert!(
            p.wire.len() == self.words as usize
                && p.call.len() == self.run_order.len()
                && p.and.len() == self.nand as usize
        );
        assert!(
            p.row.len() == self.plain[0].rows()
                && GROUP * p.group.len() == self.grp[0].rows()
                && p.lin.len() == self.lin.rows()
        );
        let mut free: Vec<u64> = (0..lay.instances()).map(|n| lay.free(n)).collect();
        for &a in &p.wire {
            let (n, c) = (a as usize / COLS, a as usize % COLS);
            assert!(n < free.len() && free[n] >> c & 1 == 1, "word {a} is not free");
            free[n] ^= 1 << c;
        }
        let distinct = |v: &[u32], what: &str| {
            let mut s = v.to_vec();
            s.sort_unstable();
            assert!(s.windows(2).all(|w| w[0] != w[1]), "two {what} at one address")
        };
        for (v, what) in [
            (&p.call, "calls"),
            (&p.and, "AND slots"),
            (&p.row, "rows"),
            (&p.group, "groups"),
            (&p.lin, "linear rows"),
        ] {
            distinct(v, what)
        }
        assert!(
            p.and.iter().all(|&s| lay.class(s as usize / ANDS) == Class::And),
            "an AND slot is outside the AND banks"
        );
        let mut k = 0;
        for &s in &self.wsz {
            for i in 1..s as usize {
                assert!(
                    p.wire[k + i] == p.wire[k] + i as u32 && !p.wire[k + i].is_multiple_of(COLS as u32),
                    "a wire is split"
                )
            }
            k += s as usize
        }
        let mut occ = vec![0u8; 1 << lay.mi];
        for &x in &p.row {
            occ[x as usize >> 5] |= 0x11 << (x >> 3 & 1)
        }
        for (g, &n) in p.group.iter().enumerate() {
            let high = (GROUP * g + 8..GROUP * g + GROUP)
                .any(|r| !self.grp[0].row(r).is_empty() || !self.grp[1].row(r).is_empty());
            occ[n as usize] |= 0x44 | (high as u8) << 3;
        }
        let mut off = Vec::with_capacity(self.wsz.len() + 1);
        off.push(0u32);
        for &s in &self.wsz {
            off.push(off[off.len() - 1] + s as u32)
        }
        let of = |m: &Mark| Pos {
            words: off[m.wires as usize],
            calls: m.calls,
            ands: m.ands,
            rows: m.rows,
            groups: m.groups,
        };
        let pos = self
            .ev
            .iter()
            .map(|e| match e {
                Ev::Enter(..) => Pos::default(),
                Ev::Iter(_, m) | Ev::Leave(m) => of(m),
            })
            .collect();
        let mut next = vec![0u32; self.ev.len()];
        let mut open: Vec<Option<usize>> = Vec::new();
        for (i, e) in self.ev.iter().enumerate() {
            match e {
                Ev::Enter(..) => open.push(None),
                Ev::Iter(..) => {
                    if let Some(j) = open.last_mut().unwrap().replace(i) {
                        next[j] = i as u32
                    }
                }
                Ev::Leave(_) => {
                    if let Some(j) = open.pop().unwrap() {
                        next[j] = i as u32
                    }
                }
            }
        }
        Plan {
            lay: Some(*lay),
            call: p.call.clone(),
            row: p.row.clone(),
            group: p.group.clone(),
            wire: p.wire.iter().map(|&a| lay.phys(a as usize) as u32).collect(),
            and: p.and.iter().map(|&s| lay.at(s as usize / ANDS, s as usize % ANDS) as u32).collect(),
            pos,
            next,
            end: of(&self.mark()),
            occ,
        }
    }
}
/// Rows by address, with empty rows in the gaps.
pub(super) fn dense(mut rows: Vec<(u32, Vec<(u32, E)>)>) -> Csr<u32> {
    rows.sort_unstable_by_key(|r| r.0);
    let mut m = Csr::new();
    for (x, r) in rows {
        assert!(m.rows() <= x as usize, "two rows at address {x}");
        while m.rows() < x as usize {
            m.push(&[])
        }
        m.push(&r);
    }
    m
}

pub(super) fn kv(a: &Lc) -> &Lc {
    assert!(a.iter().all(|t| t.1.is_k()), "not K-valued");
    a
}
impl Ctx for Shape {
    type V = Lc;
    fn c(&self, e: E) -> Lc {
        if e.is_zero() { vec![] } else { vec![(var(K_STMT, 0), e)] }
    }
    fn add(&self, a: &Lc, b: &Lc) -> Lc {
        let mut o = Vec::with_capacity(a.len() + b.len());
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            if a[i].0 < b[j].0 {
                o.push(a[i]);
                i += 1
            } else if a[i].0 > b[j].0 {
                o.push(b[j]);
                j += 1
            } else {
                let s = a[i].1 + b[j].1;
                if !s.is_zero() {
                    o.push((a[i].0, s))
                }
                i += 1;
                j += 1;
            }
        }
        o.extend_from_slice(&a[i..]);
        o.extend_from_slice(&b[j..]);
        o
    }
    fn scale(&self, a: &Lc, e: E) -> Lc {
        if e.is_zero() {
            vec![]
        } else {
            a.iter().map(|&(i, c)| (i, c * e)).filter(|t| !t.1.is_zero()).collect()
        }
    }
    fn lincomb_k(&self, xs: &[Lc], ks: &[u64]) -> Lc {
        let mut t: Lc =
            xs.iter().zip(ks).flat_map(|(x, &k)| x.iter().map(move |&(i, c)| (i, c.mul_k(k)))).collect();
        t.sort_unstable_by_key(|e| e.0);
        let mut o: Lc = Vec::with_capacity(t.len());
        for e in t {
            match o.last_mut() {
                Some(l) if l.0 == e.0 => l.1 += e.1,
                _ => o.push(e),
            }
        }
        o.retain(|e| !e.1.is_zero());
        o
    }
    fn comb_k(&self, x: &[Lc], k: &[u64]) -> Lc {
        x.iter().for_each(|x| {
            kv(x);
        });
        self.lincomb_k(x, k)
    }
    fn val(&self, _: &Lc) -> E {
        E::ZERO
    }
    fn limbs(&self, a: &Lc) -> [Lc; ED] {
        core::array::from_fn(|l| {
            a.iter().filter(|t| t.1.0[l] != 0).map(|t| (t.0, E::from_k(t.1.0[l]))).collect()
        })
    }
    fn hint_k(&mut self, _: u64) -> Lc {
        self.wsz.push(1);
        self.words += 1;
        Self::w1(var(K_WIRE, self.words - 1))
    }
    fn hint_e(&mut self, _: E) -> Lc {
        self.wsz.push(ED as u8);
        self.words += ED as u64;
        (0..ED).map(|i| (var(K_WIRE, self.words - ED as u64 + i as u64), E::basis(i))).collect()
    }
    #[cfg(test)]
    fn hint_k_as(&mut self, v: u64, role: &'static str) -> Lc {
        self.named.push((self.words, 1, role));
        self.hint_k(v)
    }
    #[cfg(test)]
    fn hint_e_as(&mut self, v: E, role: &'static str) -> Lc {
        self.named.push((self.words, ED, role));
        self.hint_e(v)
    }
    fn assert_mul(&mut self, a: &Lc, b: &Lc, c: &Lc, _: &'static str) {
        self.plain[0].push(a);
        self.plain[1].push(b);
        self.plain[2].push(c)
    }
    fn mul_kk(&mut self, a: &Lc, b: &Lc) -> Lc {
        let (a, b) = (kv(a).clone(), kv(b).clone());
        let c = self.hint_k(0);
        self.assert_mul(&a, &b, &c, "");
        c
    }
    fn assert_mul_ke(&mut self, a: &Lc, b: &Lc, c: &Lc, w: &'static str) {
        kv(a);
        self.assert_mul(a, b, c, w)
    }
    fn partials(&self, a: &[Lc], b: &[Lc]) -> Vec<E> {
        assert_eq!(a.len(), b.len());
        vec![E::ZERO; a.len().div_ceil(GROUP).max(1)]
    }
    fn check(&mut self, _: bool, _: &'static str) {}
    fn sum(&self, xs: &[Lc]) -> Lc {
        if xs.len() <= 3 {
            xs.iter().fold(vec![], |s, x| self.add(&s, x))
        } else {
            self.lincomb_k(xs, &vec![1; xs.len()])
        }
    }
    fn put_group(&mut self, a: &[Lc], b: &[Lc], c: &Lc) {
        assert!(a.len() <= GROUP && a.len() == b.len());
        for r in 0..GROUP {
            self.grp[0].push(a.get(r).map_or(&[][..], |x| &x[..]));
            self.grp[1].push(b.get(r).map_or(&[][..], |x| &x[..]));
            self.grp[2].push(if r == 0 { &c[..] } else { &[] });
        }
    }
    fn assert_zero(&mut self, a: &Lc, _: &'static str) {
        self.lin.push(a);
        self.lin_call.push((u32::MAX, 0))
    }
    fn assert_zero_k(&mut self, a: &Lc, _: &'static str) {
        kv(a);
        self.pend.push(a.clone());
        if self.pend.len() == ED {
            self.flush()
        }
    }
    fn each<R>(&mut self, site: &'static str, n: usize, mut f: impl FnMut(&mut Self, usize) -> R) -> Vec<R> {
        self.flush();
        self.ev.push(Ev::Enter(site, n as u32));
        let out = (0..n)
            .map(|i| {
                self.flush();
                let m = self.mark();
                self.ev.push(Ev::Iter(i as u32, m));
                f(self, i)
            })
            .collect();
        self.flush();
        let m = self.mark();
        self.ev.push(Ev::Leave(m));
        out
    }
    fn par_each<R: Send>(
        &mut self,
        site: &'static str,
        n: usize,
        f: impl Fn(&mut Self, usize) -> R + Sync,
    ) -> Vec<R> {
        let old = self.floor;
        let out = self.each(site, n, |c, i| {
            let from = c.lanes_set.len();
            c.floor = from;
            let r = f(c, i);
            assert!(
                c.lanes_set[from..].iter().all(|&m| m == u32::MAX),
                "an iteration of {site} leaves a call open"
            );
            r
        });
        self.floor = old;
        out
    }
    fn note_child(&mut self, k: Child) {
        self.children.push(k)
    }
    fn note_fold(&mut self, f: Fold) {
        self.folds.push(f.claims);
        self.fold_notes.push(f)
    }
    fn note_check(&mut self) {
        self.checks += 1
    }
    fn join(&self, w: &[Lc]) -> Lc {
        assert!(w.len() <= ED);
        w.iter().enumerate().fold(vec![], |s, (i, x)| self.add(&s, &self.scale(kv(x), E::basis(i))))
    }
    fn set_salt(&mut self, salt: [Lc; super::super::hash::SALT_WORDS]) {
        self.salt = Some(salt)
    }
    fn salt(&self) -> Option<&[Lc; super::super::hash::SALT_WORDS]> {
        self.salt.as_ref()
    }
    fn open_call(&mut self) -> usize {
        self.lanes_set.push(0);
        self.lanes_fixed.push(vec![]);
        self.lanes_set.len() - 1
    }
    fn slot_free(&mut self, id: usize, i: usize, _: u64) -> Lc {
        assert!(i < 16 || (17..25).contains(&i), "lane {i} is not an input of this call");
        assert!(id >= self.floor, "a call opened outside an iteration of par_each is used inside it");
        assert!(self.lanes_set[id] >> i & 1 == 0, "lane {i} set twice");
        self.lanes_set[id] |= 1 << i;
        let col = Layout::col_in(i);
        Self::w1(var(K_CALL, (id as u64) << 6 | col as u64))
    }
    fn slot_fix(&mut self, id: usize, i: usize, v: &Lc) {
        let s = self.slot_free(id, i, 0);
        let d = self.add(&s, kv(v));
        self.lanes_fixed[id].push((i as u8, d))
    }
    fn run_call(&mut self, id: usize) -> Out<Lc> {
        assert!(
            self.lanes_set[id] != u32::MAX && id >= self.floor,
            "call run twice, or opened outside this iteration of par_each"
        );
        assert_eq!(self.lanes_set[id] >> 17, 0xff, "a call needs lanes 17..25");
        for i in 0..16 {
            if self.lanes_set[id] >> i & 1 == 0 {
                let z = self.slot_free(id, i, 0);
                self.lanes_fixed[id].push((i as u8, z))
            }
        }
        self.lanes_set[id] = u32::MAX;
        // Four lanes share a row by position: the capacity first, then the rate.
        let at = |l: u8| {
            let l = l as usize;
            if l < 16 { (CAP.div_ceil(ED) + l / ED, l % ED) } else { ((l - 17) / ED, (l - 17) % ED) }
        };
        let mut fixed = core::mem::take(&mut self.lanes_fixed[id]);
        fixed.sort_by_key(|f| at(f.0));
        for g in fixed.chunk_by(|x, y| at(x.0).0 == at(y.0).0) {
            let r = g.iter().fold(vec![], |s, (l, x)| self.add(&s, &self.scale(x, E::basis(at(*l).1))));
            self.lin.push(&r);
            self.lin_call.push((self.run_order.len() as u32, at(g[0].0).0 as u8));
        }
        self.run_order.push(id as u32);
        let w = |c: usize| Self::w1(var(K_CALL, (id as u64) << 6 | c as u64));
        Out {
            o: core::array::from_fn(|l| w(Layout::col_out(l))),
            cap: (17..25).map(|l| w(Layout::col_out(l))).collect(),
        }
    }
    fn and(&mut self, a: &Lc, b: &Lc) -> Lc {
        self.and_wires(a, b)[2].clone()
    }
    fn and_wires(&mut self, a: &Lc, b: &Lc) -> [Lc; 3] {
        let s = self.nand;
        self.nand += 1;
        let w: [Lc; 3] = core::array::from_fn(|k| Self::w1(var(K_AND, s << 2 | k as u64)));
        self.assert_eq_k(&w[0], a, "");
        self.assert_eq_k(&w[1], b, "");
        w
    }
    fn stmt_word(&mut self, i: usize, _: u64) -> Lc {
        self.nstmt = self.nstmt.max(i + 1);
        Self::w1(var(K_STMT, i as u64))
    }
}
