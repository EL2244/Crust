//! A ledger at one height, with the page's schedule and full-depth trees, and an account that makes witnesses on it.
use crate::{dom::*, few, relation::*, tree::*};
use auth::quorum;
use base::*;
use std::collections::{BTreeMap, HashMap};

pub const EPOCH: u64 = 4096;
pub const TOP: usize = 3;
pub const LABEL: u64 = !0 << 24;
pub const BURN: [u64; 4] = [0, 13, 205, 3000];
pub fn height(h: u64) -> u64 {
    code(h / EPOCH, 9) << 16 | code(h % EPOCH, 8)
}
pub fn position(h: u64, i: u64) -> u64 {
    height(h) << 30 | code(i, D_BLOCK)
}
pub fn span(j: usize) -> u64 {
    EPOCH << (4 * j)
}
pub fn period(j: usize, h: u64) -> u64 {
    if j < TOP { h / span(j) } else { 0 }
}
pub fn horizon(j: usize, h: u64) -> u64 {
    period(j, h).saturating_sub(1) * span(j)
}
fn less(a: &Dg, b: &Dg) -> bool {
    a.iter().rev().lt(b.iter().rev())
}
pub fn label(lk: &Dg, j: usize, p: u64) -> u64 {
    hw(app(LAB, 0), &[&lk[..], &[j as u64, p]].concat())[0] & LABEL
}
pub fn key(lab: u64, nf: &Dg) -> Dg {
    [nf[0], nf[1], nf[2], nf[3] & !LABEL | lab]
}

/// Sorted keys between the two constants, two new keys to a leaf.
#[derive(Clone)]
pub struct Table {
    list: Vec<Dg>,
    d: usize,
    tree: Tree,
    at: u64,
}
impl Table {
    fn new(mut keys: Vec<Dg>, least: usize, at: u64) -> Table {
        keys.sort_by(|a, b| a.iter().rev().cmp(b.iter().rev()));
        let mut list = vec![Z];
        list.extend(keys);
        list.push([!0; 4]);
        if list.len() % 2 == 0 {
            list.push([!0; 4]);
        }
        let n = list.len() as u64 / 2;
        let mut d = least;
        while 3u64.pow(d as u32) < n {
            d += 1;
        }
        let mut tree = Tree::new(TAB, d, hw(app(TAB, 0), &[!0; 12]));
        for i in 0..n {
            let o = 2 * i as usize;
            tree.set(code(i, d), hw(app(TAB, 0), &list[o..o + 3].concat()));
        }
        Table { list, d, tree, at }
    }
}
#[derive(Clone)]
pub struct Ledger {
    pub h: u64,
    pub ct: Tree,
    rt: Tree,
    tables: BTreeMap<(usize, u64), Table>,
    pub target: [Dg; 2],
}
impl Ledger {
    pub fn new(h: u64) -> Ledger {
        Ledger {
            h,
            ct: Tree::new(CT, D_CT, Z),
            rt: Tree::new(RT, D_RT, Z),
            tables: BTreeMap::new(),
            target: [hk("target 0", &[]), hk("target 1", &[])],
        }
    }
    fn record(j: usize, p: u64, t: &Table) -> [u64; 5] {
        [p, height(p * span(j)), height((p + 1) * span(j)), LABEL, t.d as u64]
    }
    /// Registers the table of (j, p), with depth at least `least`.
    pub fn register(&mut self, j: usize, p: u64, keys: Vec<Dg>, least: usize) {
        let at = self.tables.get(&(j, p)).map_or(self.tables.len() as u64, |t| t.at);
        let t = Table::new(keys, least, at);
        self.rt.set(
            code(at, D_RT),
            hw(app(RCD, 0), &[&[j as u64][..], &Ledger::record(j, p, &t), &t.tree.root()].concat()),
        );
        self.tables.insert((j, p), t);
    }
    /// The leaf of the table in which the key lies or would lie.
    pub fn slot(&self, j: usize, p: u64, u: &Dg) -> Slot {
        let t = &self.tables[&(j, p)];
        let g = t.list.partition_point(|x| less(x, u)).max(1) - 1;
        let r = Ledger::record(j, p, t);
        let mut path = t.tree.path(code(g as u64 / 2, t.d));
        path.resize(D_TAB, (0, [Z; 2]));
        Slot {
            active: true,
            p,
            st: r[1],
            en: r[2],
            mask: LABEL,
            d: t.d,
            rt: t.tree.root(),
            reg: self.rt.path(code(t.at, D_RT)),
            keys: t.list[g / 2 * 2..][..3].try_into().unwrap(),
            upper: g % 2 == 1,
            path,
        }
    }
    pub fn idle() -> Slot {
        Slot { reg: vec![(0, [Z; 2]); D_RT], path: vec![(0, [Z; 2]); D_TAB], ..Default::default() }
    }
    fn row(&self, j: usize) -> Row {
        Row {
            p: period(j, self.h),
            a: height(horizon(j, self.h)),
            mask: LABEL,
            next: if j < TOP { 1 << (60 - 4 * j) } else { 0 },
            sur: BURN[j],
        }
    }
    /// The digest of the rows above class k.
    fn rest(&self, k: usize) -> Dg {
        (k + 1..=TOP).rev().fold(Z, |s, j| {
            let r = self.row(j);
            hw(app(SCHED, j as u64), &[&s[..], &[r.p, r.a, r.mask, r.next, r.sur]].concat())
        })
    }
}

pub enum Signer {
    None,
    Few(few::Key),
    Hypertree(ladder::signer::Key),
}
impl Signer {
    pub fn named(n: &str) -> Signer {
        match n {
            "none" => Signer::None,
            "few" => Signer::Few(few::Key::new([7; 4])),
            _ => Signer::Hypertree(ladder::signer::Key::new(7, &quorum::main_set())),
        }
    }
    pub fn pk(&self) -> Dg {
        match self {
            Signer::None => Z,
            Signer::Few(k) => k.pk,
            Signer::Hypertree(k) => k.ak,
        }
    }
    fn sign(&self, m: &Dg) -> Sig {
        match self {
            Signer::None => Sig::None,
            Signer::Few(k) => Sig::Few(k.sign(m)),
            Signer::Hypertree(k) => Sig::Hypertree(quorum::flat(&k.sign(m))),
        }
    }
}

#[derive(Clone)]
pub struct Note {
    pub at: u64,
    pub r: Dg,
    pub rcm: Dg,
    pub v: u64,
}
#[derive(Clone)]
pub struct Account {
    vk: Dg,
    pk: Dg,
    pub beta: u64,
    pub st: State,
    /** block and index of the state */
    pub at: Option<(u64, u64)>,
    map: Tree,
    leaves: HashMap<u64, ([u64; 5], Dg)>,
}
impl Account {
    fn secrets(&self, i: u64) -> (Dg, Dg) {
        (prf(&self.vk, 2 * i, 0), prf(&self.vk, 2 * i + 1, 0))
    }
    fn nxt(&self, i: u64) -> Dg {
        h3(app(NXT, 0), &self.secrets(i).0, &self.pk, &Z)
    }
    pub fn new(vk: Dg, pk: Dg, beta: u64, fl: u64) -> Account {
        let mut a = Account { vk, pk, beta, st: State::default(), at: None, map: empty_map(), leaves: HashMap::new() };
        let nxt = a.nxt(0);
        a.st = State {
            id: hw(app(ID, 0), &[&nxt[..], &[height(beta), fl]].concat()),
            nxt,
            cr: a.map.root(),
            fl,
            ..Default::default()
        };
        a
    }
    /// Writes the current state, with this balance, at a position.
    pub fn place(&mut self, l: &mut Ledger, h: u64, i: u64, bal: u64) {
        self.st.bal = bal;
        self.at = Some((h, i));
        l.ct.set(position(h, i), chain(ST, &self.st.words()));
    }
    pub fn receive(&self, l: &mut Ledger, h: u64, i: u64, v: u64) -> Note {
        let at = position(h, i);
        let (r, rcm) = (prf(&self.vk, at, 1), prf(&self.vk, at, 2));
        let own = h3(app(OWN, 0), &rcm, &h3(app(ADDR, 0), &r, &self.st.id, &Z), &Z);
        l.ct.set(at, hw(app(NOTE, 0), &[&own[..], &[v]].concat()));
        Note { at, r, rcm, v }
    }
    pub fn nf_lk(&self) -> [Dg; 2] {
        [0, 1].map(|i| hw(app(NF, i), &[&self.secrets(self.st.ctr).0[..], &self.st.id, &[self.st.ctr]].concat()))
    }
    pub fn birth(&self) -> u64 {
        self.at.map_or(self.beta, |a| a.0 / EPOCH * EPOCH)
    }
    /// (max(floor, age class), class)
    pub fn class(&self, l: &Ledger, claims: &[Note]) -> (usize, usize) {
        let forced = (0..=TOP).find(|&j| self.birth() >= horizon(j, l.h)).unwrap().max(self.st.fl as usize);
        let Some(p) = self.at.map(|a| position(a.0, a.1)).or(claims.first().map(|n| n.at)) else {
            return (forced, forced);
        };
        let theta = h3(app(LOT, 0), &self.nf_lk()[1], &l.ct.at(D_BLOCK, p >> 30), &Z)[0];
        (forced, forced.max((0..TOP).filter(|&j| theta < l.row(j).next).count()))
    }
    /// The tables that R4 opens in class k, by slot.
    pub fn needs(&self, l: &Ledger, k: usize) -> Vec<(usize, Option<u64>)> {
        (0..k)
            .flat_map(|j| {
                let p = period(j, self.birth());
                [p, p + 1].map(|p| (j, (j as u64 >= self.st.fl && p + 2 <= period(j, l.h)).then_some(p)))
            })
            .collect()
    }
    fn mark(&mut self, p: u64, salt2: &Dg) {
        let e = self.leaves.entry(p >> 10).or_default();
        let (w, b) = map_bit(p);
        e.0[w] |= b;
        e.1 = hw(app(LS, 0), &[&salt2[..], &[p >> 10]].concat());
        let x = hw(app(BM, 0), &[&e.1[..], &e.0].concat());
        self.map.set(p >> 10, x);
    }
    /// A witness in class k that claims these notes and pays each of `pay`.
    pub fn spend(&self, l: &Ledger, s: &Signer, k: usize, slots: usize, claims: &[Note], pay: &[u64], fee: u64) -> Wit {
        let [nf, lk] = self.nf_lk();
        let (nxt2, rho2) = (self.nxt(self.st.ctr + 1), self.secrets(self.st.ctr + 1).1);
        let burn = BURN[self.class(l, claims).0];
        let sh = hk("effects", &nf);
        let (fl2, exp) = (0, height(l.h + 100));
        let mu = chain(MSG, &[&sh[..], &nf, &nxt2, &rho2, &[fl2, fee, burn, exp]].concat());
        let salt2 = hw(app(RHO, 1), &rho2);
        let mut me = self.clone();
        let mut cl: Vec<Claim> = claims
            .iter()
            .map(|n| {
                let (bits, salt) = me.leaves.get(&(n.at >> 10)).cloned().unwrap_or_default();
                let map = me.map.path(n.at >> 10);
                me.mark(n.at, &salt2);
                Claim { active: true, r: n.r, rcm: n.rcm, v: n.v, path: l.ct.path(n.at), bits, salt, map }
            })
            .collect();
        cl.resize(slots, Claim { path: vec![(0, [Z; 2]); D_CT], map: vec![(0, [Z; 2]); D_MAP], ..Default::default() });
        Wit {
            k,
            ct: l.ct.root(),
            rt: l.rt.root(),
            h: height(l.h),
            top: TOP as u64,
            rows: (0..=k).map(|j| l.row(j)).collect(),
            rest: l.rest(k),
            st: self.st.clone(),
            genesis: self.at.is_none(),
            beta: height(self.beta),
            path: l.ct.path(self.at.map_or(0, |a| position(a.0, a.1))),
            pk: self.pk,
            mk: self.secrets(self.st.ctr).0,
            sig: s.sign(&mu),
            sh,
            nxt2,
            rho2,
            fl2,
            fee_max: fee,
            burn_max: burn,
            exp,
            slots: self
                .needs(l, k)
                .iter()
                .map(|&(j, p)| p.map_or(Ledger::idle(), |p| l.slot(j, p, &key(label(&lk, j, p), &nf))))
                .collect(),
            claims: cl,
            outs: pay.iter().map(|&v| (hk("payee", &[v]), v)).collect(),
            vb: 0,
            fee,
            bal2: (self.st.bal + claims.iter().map(|n| n.v).sum::<u64>())
                .wrapping_sub(pay.iter().sum::<u64>() + fee + burn),
            sim: None,
            target: l.target,
        }
    }
    /// Rebuilds the next state from the public input alone (Theorem 3(2)), and checks it against the new commitment.
    pub fn recover(&self, x: &[u64], outs: usize, slots: usize) -> Option<Account> {
        let (anc, k, lab) = (&x[1..5], x[6], x[7]);
        let o = 12 + 4 * outs;
        let (fee, scm, rec, sh) = (x[o + 1], &x[o + 2..o + 6], &x[o + 6..o + 12 + slots], &x[o + 12 + slots..]);
        let i = self.st.ctr + 1;
        let rho = self.secrets(i).1;
        let pad: Vec<u64> =
            (0..rec.len().div_ceil(4)).flat_map(|n| hw(app(REC, n as u64), &[&rho[..], scm].concat())).collect();
        let m: Vec<u64> = rec.iter().zip(&pad).map(|(a, b)| a ^ b).collect();
        let mut a = self.clone();
        for &p in m[6..].iter().filter(|p| **p != 0) {
            a.mark(p, &hw(app(RHO, 1), &rho));
        }
        let bl = chain(BL, &[&hw(app(RHO, 0), &rho)[..], anc, sh, &[fee, k, lab, VER, slots as u64]].concat());
        a.st =
            State { id: self.st.id, nxt: self.nxt(i), cr: a.map.root(), bal: m[4] & VMAX, ctr: i, fl: m[4] >> 51, bl };
        (a.st.cr == m[..4] && chain(ST, &a.st.words()) == scm).then_some(a)
    }
}

/// A ledger in its eighth year, and an account whose age forces class k with every table slot active. It has three
/// notes to claim.
pub fn example(k: usize, pk: Dg, seed: u64) -> (Ledger, Account, Vec<Note>) {
    let mut r = Rng::new(seed);
    loop {
        let mut l = Ledger::new(800 * EPOCH + 9);
        let born = [800, 790, 600, 5][k] * EPOCH + 3;
        let mut a = Account::new(r.dg(), pk, born / EPOCH * EPOCH, 0);
        a.place(&mut l, born, 17, 1_000_000);
        let notes: Vec<Note> =
            [(7, 100), (5, 101), (5, 100)].iter().map(|&(b, i)| a.receive(&mut l, 800 * EPOCH + b, i, 500)).collect();
        for (n, (j, p)) in a.needs(&l, k).into_iter().enumerate() {
            l.register(j, p.unwrap(), (0..40 * n).map(|_| r.dg()).collect(), [0, D_TAB][n % 2]);
        }
        if a.class(&l, &notes) == (k, k) {
            return (l, a, notes);
        }
    }
}
