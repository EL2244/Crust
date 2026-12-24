//! The host: Build, the rules on its log, sessions and Release (A.7).
use crate::{account::*, chain::*, device, log::*, notes::*, proofs::*, req, request::{self, Approve, Create, Part, Ref, Spend}, rules::*, scan::*, scheme::Signature, tx::*, wire::*};
use base::{Dg, Z};
use kem::Kem;
use std::{collections::HashSet, sync::Arc};
use values::{value, *};

#[derive(Clone, Debug)]
pub struct Payment { pub to: Address, pub v: u64, pub text: Vec<u8>, pub record: bool }
/// A transparent input with its key's change flag and index.
#[derive(Clone, Copy, Debug)]
pub struct Coin { pub outpoint: Dg, pub prev: XOut, pub path: (u8, u32) }
#[derive(Clone, Default, Debug)]
pub struct Request {
    /// the id that the request redoes
    pub redo: Option<Dg>,
    /// the accounts that may spend; the first owns the transparent inputs
    pub accounts: Vec<usize>,
    pub pays: Vec<Payment>, pub coins: Vec<Coin>, pub outs: Vec<XOut>,
    pub e: u8,
    /// a later height than the default
    pub height: Option<u64>,
    pub waive_reserve: bool, pub unattended: bool,
}
/// What the parties of a joint transaction agree on.
#[derive(Clone, Debug)]
pub struct Agreed { pub x: X, pub prev: Vec<XOut>, pub e: u8, pub cells: Vec<usize>, pub nonces: Vec<Dg> }
impl Agreed {
    pub fn c(&self) -> usize { self.cells.iter().sum() }
    pub fn first(&self, party: usize) -> usize { self.cells[..party].iter().sum() }
    pub fn mask(&self, party: usize) -> u64 { full_mask(self.cells[party]) << self.first(party) }
    /// The public running sum that enters a party's first cell.
    pub fn border(&self, br: &Branch, party: usize) -> u64 { border(br, self.cells[party..].iter().sum(), self.e) }
    fn encode(&self) -> Vec<u8> { [self.x.encode(), vec![self.e, self.cells.len() as u8], self.cells.iter().map(|c| *c as u8).collect(), cat(&self.nonces)].concat() }
}

/// The running sum at a border with this many cells after it.
fn border(br: &Branch, cells: usize, e: u8) -> u64 { value::OFFSET - fee(2 * cells as u64, br.be, e) as u64 }

/// A payment laid out for approval, as it goes to the hosts of the other signers.
#[derive(Clone, Debug)]
pub struct Plan {
    pub approve: Approve,
    /// seeds of each own cell's rk and link, and the link after the last own cell with its seed
    pub rk_seeds: Vec<Dg>, pub lk_seeds: Vec<Dg>, pub next: Option<(Dg, Dg)>,
}
impl Plan {
    pub fn own(&self) -> impl Iterator<Item = (usize, &Cell, &[Spend; 2], &[Create; 2])> {
        self.approve.cells.iter().enumerate().filter_map(|(i, p)| match p {
            Part::Whole { cell, spend, create } => Some((i, cell, spend, create)),
            _ => None,
        })
    }
    pub fn outline(&self) -> Outline {
        let a = &self.approve;
        let cells = a.cells.iter().map(|p| match p { Part::Whole { cell, .. } => cell.digests(), Part::Digests(d) => *d }).collect();
        Outline { version: a.version, branch: a.branch, e: a.e, x: a.x.clone(), cells, mints: vec![] }
    }
    pub fn height(&self) -> u64 { (self.approve.x.expiry as u64).saturating_sub(WINDOW as u64) }
    /// The input set S.
    pub fn inputs(&self) -> Vec<Dg> {
        let mut s: Vec<Dg> = self.own().flat_map(|(_, c, sp, _)| (0..2).filter(|j| sp[*j].meta.value(sp[*j].v) > 0).map(|j| c.nf[j])).collect();
        if self.own().any(|o| o.0 == 0) { s.extend(self.approve.x.ins.iter().map(|i| i.outpoint)); }
        s
    }
    pub fn pays(&self) -> bool { self.approve.named > 0 }
}

/// The openings, signatures and seeds of one Build.
#[derive(Clone, Debug)]
pub struct Session {
    pub plan: Plan, pub redo: Option<Dg>, pub id: Dg, pub unattended: bool,
    /// the host's account behind each ref
    pub accounts: Vec<usize>,
    /// witnesses of the own cells, without root and paths, and where each input lies
    pub cells: Vec<value::Witness>, pub places: Vec<[Option<(u64, usize)>; 2]>,
    /// policy commitments of all cells
    pub rk: Vec<Dg>,
    /// replies by ref and seat, and the signatures of transparent inputs
    pub signed: Vec<Vec<(usize, Signature)>>, pub xauth: Vec<Dg>,
    pub hedge: Dg,
    /// the seeds of the gates, if the session has cell 0
    pub gate_seeds: [Dg; 2],
    /// in a joint transaction, the number of the proposer's cells and the link after them
    pub proposer: Option<(usize, Dg)>,
}
/// A transaction with its value proofs and, last, its authority proof.
#[derive(Clone, Debug)]
pub struct Bundle { pub tx: Tx, pub objects: Vec<Vec<u8>> }
/// What rule W2 shows the user.
#[derive(Debug)]
pub struct Shown { pub named: Vec<(Dg, bool, bool)>, pub rivals: Vec<Dg> }

pub struct Host<K: Kem> {
    pub rules: Arc<Rules>, pub accounts: Vec<Held<K>>, pub view: View, pub log: Log,
    /// scripts of the transparent keys: account index, change flag, index
    pub scripts: Vec<((u64, u8, u32), Dg)>,
    /// the random source: a counter under a key, or stuck
    pub source: (Dg, u64), pub stuck: bool,
}

pub fn default_height(tip: u64) -> u64 { 8 * ((tip - 10) / 8) }

impl<K: Kem> Host<K> {
    pub fn new(rules: &Arc<Rules>, birthday: u64, source: Dg) -> Host<K> {
        Host { rules: rules.clone(), accounts: vec![], view: View::new(birthday), log: Log::default(), scripts: vec![], source: (source, 0), stuck: false }
    }
    fn su(&self) -> Suite { self.rules.design.suite() }
    /// Adds an account; the cache is read again.
    pub fn add(&mut self, za: &Za, hk: Option<Dg>) -> usize {
        let account = Account::new(self.rules.design, za);
        let ivk = Ivk::new(self.su(), &self.rules.tv(za.path.ver).unwrap_or(Z), &account.fvk);
        self.accounts.push(Held { hk: hk.unwrap_or(account.hedge(self.rules.design)), account, ivk });
        self.view = View::new(self.view.from);
        self.accounts.len() - 1
    }
    pub fn fresh(&mut self) -> Dg {
        self.source.1 += !self.stuck as u64;
        b2("SCFresh", &cat(&[self.source.0, slot(&[self.source.1])]))
    }
    pub fn address(&mut self, account: usize) -> Address {
        let z = self.fresh();
        let ivk = &self.accounts[account].ivk;
        ivk.address(&ivk.random_div(&z))
    }
    pub fn sync(&mut self, c: &Chain) { self.view.sync(c, &self.accounts); self.log.tidy(c); }
    /// The parameter text and the text of Build, with the digest of the program.
    pub fn texts(&self) -> Vec<u8> {
        let mut o = [K::id(), &[self.rules.versions.len() as u8][..]].concat();
        for v in &self.rules.versions { o.extend(by(&self.rules.tv(v.ver).unwrap())); }
        o.extend(by(&device::code()));
        o
    }
    fn hedges(&self, accounts: &[usize]) -> Vec<u8> {
        cat(&[slot(&[accounts.len() as u64])].into_iter().chain(accounts.iter().map(|a| self.accounts[*a].hk)).collect::<Vec<_>>())
    }
    /// The step Agree: a party tests the layout and the height, and gives its nonce.
    pub fn agree(&mut self, c: &Chain, accounts: &[usize], a: &Agreed, party: usize) -> Result<Dg, E> {
        let h = (a.x.expiry as u64).saturating_sub(WINDOW as u64);
        req!("agree.layout", a.cells.len() <= 16 && a.c() <= MAX_CELLS && !a.cells.contains(&0));
        req!("agree.height", h.abs_diff(default_height(c.tip()) + 16) <= 8);
        let z = self.fresh();
        let agreed = Agreed { nonces: vec![], ..a.clone() }.encode();
        Ok(self.su().g("nonce", &[&by(&z), &self.hedges(accounts), &self.rules.at(h).id.to_le_bytes(), &self.texts(),
            &by(&c.hash(c.tip()).unwrap()), &a.mask(party).to_le_bytes(), &agreed]))
    }
    fn free(&self, c: &Chain, n: &Owned, id: Option<Dg>) -> bool {
        n.spent.is_none() && n.height <= default_height(c.tip()) && n.value() > 0 && !self.log.locked(c, &n.nf, id)
    }
    /// The least class whose pinned block is 10 deep, and that block's height.
    fn class(c: &Chain, h: u64) -> Option<(usize, u64)> { (0..3).map(|k| (k, h - PIN[k])).find(|p| p.1 + 10 <= c.tip()) }

    /// W1. need(cells) is the sum to reach; cells(inputs) the number of own cells, if the inputs fit; checks the most signatures.
    fn choose(&self, c: &Chain, r: &Request, q: u64, dust: u64, checks: u64, cells: &dyn Fn(usize) -> Option<usize>, need: &dyn Fn(usize) -> i128)
        -> Option<Vec<Owned>> {
        let fits = |accounts: &mut dyn Iterator<Item = usize>| {
            let set: HashSet<usize> = accounts.chain(r.accounts.first().copied().filter(|_| !r.coins.is_empty())).collect();
            set.iter().map(|a| self.accounts[*a].account.za.t).sum::<u64>() <= checks
        };
        let mut notes: Vec<&Owned> = self.view.notes.iter().filter(|n| r.accounts.contains(&n.account) && self.free(c, n, r.redo)).collect();
        notes.sort_by_key(|n| n.position());
        let mut taken: Vec<&Owned> = vec![];
        for e in self.log.named(r.redo).filter(|_| base::on("W1.named")) {
            let met = taken.iter().map(|n| n.nf).chain(r.coins.iter().map(|x| x.outpoint)).any(|k| e.inputs.contains(&k));
            let Some(n) = notes.iter().find(|n| e.inputs.contains(&n.nf)).filter(|_| !met) else { continue };
            if e.live(c, q) || cells(taken.len() + 1).is_some() && fits(&mut taken.iter().chain([n]).map(|n| n.account)) { taken.push(n); }
        }
        notes.retain(|n| n.value() > dust && taken.iter().all(|t| t.nf != n.nf));
        if fits(&mut r.accounts.iter().copied()) { return Self::fewest(r, taken, &notes, cells, need); }
        (0..1u32 << r.accounts.len()).filter_map(|set| {
            let part: Vec<usize> = r.accounts.iter().enumerate().filter(|a| set >> a.0 & 1 == 1).map(|a| *a.1).collect();
            if !fits(&mut taken.iter().map(|n| n.account).chain(part.clone())) { return None; }
            Self::fewest(r, taken.clone(), &notes.iter().copied().filter(|n| part.contains(&n.account)).collect::<Vec<_>>(), cells, need)
        }).min_by_key(|s| s.iter().map(|n| n.position()).fold((s.len(), vec![]), |mut k, p| { k.1.push(p); k }))
    }
    /// The fewest notes that reach the need beside those taken, with ties broken by position.
    fn fewest<'a>(r: &Request, mut taken: Vec<&'a Owned>, notes: &[&'a Owned], cells: &dyn Fn(usize) -> Option<usize>, need: &dyn Fn(usize) -> i128)
        -> Option<Vec<Owned>> {
        let have: i128 = taken.iter().map(|n| n.value() as i128).sum();
        let best = |from: &[&Owned], k: usize| {
            let mut v: Vec<i128> = from.iter().map(|n| n.value() as i128).collect();
            v.sort_by_key(|x| -x);
            (v.len() >= k).then(|| v[..k].iter().sum::<i128>())
        };
        for k in 0..=notes.len() {
            let target = need(cells(taken.len() + k)?);
            if have + best(notes, k)? < target || taken.len() + k + r.coins.len() == 0 { continue; }
            let (mut sum, mut left) = (have, k);
            for (i, n) in notes.iter().enumerate() {
                if left > 0 && best(&notes[i + 1..], left - 1).is_some_and(|b| sum + n.value() as i128 + b >= target) {
                    taken.push(n); sum += n.value() as i128; left -= 1;
                }
            }
            return Some(taken.into_iter().cloned().collect());
        }
        None
    }

    /// Build, alone or as a party of a joint transaction. The cells of other parties are left as zero digests.
    pub fn build(&mut self, c: &Chain, r: &Request, joint: Option<(&Agreed, usize)>) -> Result<Session, E> {
        let (su, rules, tip) = (self.su(), self.rules.clone(), c.tip());
        if self.view.tip() != tip { return Err("build.unread"); }
        let h = match joint { Some((a, _)) => a.x.expiry as u64 - WINDOW as u64, None => r.height.unwrap_or(default_height(tip)) };
        if h < GENESIS || h % 8 != 0 || h < default_height(tip) { return Err("build.height"); }
        let br = rules.at(h);
        req!("build.branch", rules.at(h + 30).id == br.id);
        let (class, pin) = Self::class(c, h).ok_or("build.class")?;
        let paths: Vec<KeyPath> = r.accounts.iter().map(|a| self.accounts[*a].account.za.path).collect();
        if joint.is_some() && (class > 0 || rules.design.flat()) { return Err("build.joint"); }
        if r.pays.iter().any(|p| p.text.len() >= MEMO) { return Err("build.text"); }
        for p in &r.pays { p.to.payable::<K>(su, |v| rules.payable(br, v))?; }
        let first = joint.is_none_or(|j| j.1 == 0);
        let (x, prev, e) = match joint {
            Some((a, _)) => (a.x.clone(), a.prev.clone(), a.e),
            None => (X { lock: 0, expiry: (h + WINDOW as u64) as u32, outs: r.outs.clone(),
                ins: r.coins.iter().map(|i| XIn { kind: i.prev.kind, outpoint: i.outpoint }).collect() }, r.coins.iter().map(|i| i.prev).collect(), r.e),
        };
        if r.coins.iter().any(|i| self.log.locked(c, &i.outpoint, r.redo)) { return Err("build.locked"); }
        let public = if first { x.total_out() - prev.iter().map(|p| p.amount as i128).sum::<i128>() } else { 0 };
        let paid: i128 = r.pays.iter().map(|p| p.v as i128).sum();
        // with transparent inputs, action 0 must belong to the home account: leave room for its dummy
        let spare = (!r.coins.is_empty() && r.accounts.len() > 1) as usize;
        let cells = |inputs: usize| {
            let n = (inputs + spare).div_ceil(2).max(r.pays.len()).max(1);
            match joint {
                Some((a, p)) => (n <= a.cells[p]).then_some(a.cells[p]),
                None => (n <= MAX_CELLS && br.weight(n, x.weight()) <= MAX_WEIGHT).then_some(n),
            }
        };
        let whole = |n: usize| fee(br.weight(joint.map_or(n, |j| j.0.c()), x.weight()), br.be, e);
        let share = |n: usize| fee(2 * n as u64 + if first { br.wa + x.weight() } else { 0 }, br.be, e);
        let (q, dust) = (pin.max(tip.saturating_sub(FINAL)), fee(1, br.be, e) as u64);
        let mut reserve = first;
        let checks = if rules.design.flat() && base::on("build.signatures") { br.r as u64 } else { u64::MAX };
        let mut inputs = self.choose(c, r, q, dust, checks, &cells, &|n| paid + public + share(n) + if first { rung(2, whole(n)) } else { 0 });
        if inputs.is_none() && first && r.waive_reserve {
            reserve = false;
            inputs = self.choose(c, r, q, dust, checks, &cells, &|n| paid + public + share(n));
        }
        let inputs = inputs.ok_or("build.funds")?;
        let n = cells(inputs.len()).unwrap();
        let home = if r.coins.is_empty() { inputs.iter().min_by_key(|i| i.position()).unwrap().account } else { r.accounts[0] };
        let accounts: Vec<usize> = r.accounts.iter().copied().filter(|a| *a == home || inputs.iter().any(|i| i.account == *a)).collect();
        if paths.iter().zip(&r.accounts).any(|(p, a)| accounts.contains(a) && class > p.kmax()) { return Err("build.class"); }
        let (lo, total) = joint.map_or((0, n), |(a, p)| (a.first(p), a.c()));
        let mask = full_mask(n) << lo;
        let change = inputs.iter().map(|i| i.value() as i128).sum::<i128>() - paid - public - share(n);
        let amounts = [1, 2].map(|j| if reserve { rung(j, whole(n)) as u64 } else { 0 });
        let block = c.hash(pin).unwrap();

        let place = |a: usize| accounts.iter().position(|x| *x == a).unwrap() as u8;
        let mut v = [self.texts(), cat(&[c.hash(tip).unwrap(), block, [br.id as u64, h, class as u64, e as u64], [mask, total as u64, place(home) as u64, change as u64],
            slot(&[accounts.len() as u64, inputs.len() as u64, r.pays.len() as u64])])].concat();
        for a in &accounts { v.extend(self.accounts[*a].account.za.encode(rules.design)); }
        for i in &inputs { v.extend(cat(&[leaf(&i.note.cm(su), &i.meta), slot(&[i.value(), place(i.account) as u64])])); }
        for p in &r.pays { v.extend(p.to.encode()); v.extend(cat(&[slot(&[p.v, p.record as u64, p.text.len() as u64])])); v.extend(&p.text); }
        v.extend(cat(&[slot(&amounts)])); v.extend(x.encode());
        if let Some((a, _)) = joint { v.extend(a.encode()); }
        let (z, ks) = (self.fresh(), self.hedges(&r.accounts));
        let rnd = su.g("hedge", &[&by(&z), &ks, &by(&su.h2("build", &[&v]))]);
        let f = |tag: &str, i: usize| su.f(&rnd, tag, &[&(i as u32).to_le_bytes()]);

        let shuffle = |tag: &str, len: usize, attempt: usize| {
            let mut o: Vec<usize> = (0..len).collect();
            o.sort_by_key(|i| f(tag, attempt << 8 | i));
            o
        };
        let order = (0..).map(|t| shuffle("order.in", 2 * n, t))
            .find(|o| r.coins.is_empty() || inputs.get(o[0]).is_none_or(|i| i.account == home)).unwrap();
        let payees = shuffle("order.out", n, 0);
        let gate_seeds = [0, 1].map(|j| if first { f("gate", j) } else { Z });
        let gates = [0, 1].map(|j| (amounts[j], su.ex("gate", &gate_seeds[j]).s));
        let entry = joint.filter(|_| !first).map_or(value::OFFSET.wrapping_sub((public + whole(n)) as u64), |(a, p)| a.border(br, p));
        let home_fvk = &self.accounts[home].account.fvk;
        let (mut parts, mut witnesses, mut places, mut u) = (vec![Part::Digests([Z; 3]); total], vec![], vec![], entry);
        for i in lo..lo + n {
            let item = [0, 1].map(|j| inputs.get(order[2 * (i - lo) + j]));
            let fvk = item.map(|x| &self.accounts[x.map_or(home, |x| x.account)].account.fvk);
            let mut w = value::Witness { rk_mask: su.ex("rk", &f("rk", i)).s, ..Default::default() };
            let mut cell = Cell { rk: policy_commitment(su, &fvk[0].pol, &fvk[1].pol, &w.rk_mask), ..Default::default() };
            let spend: [Spend; 2] = std::array::from_fn(|j| {
                let (note, bl, meta) = item[j].map_or_else(|| { let d = dummy(su, home_fvk, &cell.rk, j); (d.0, d.1, Meta::output(0)) }, |x| (x.note, x.bl, x.meta));
                w.input[j] = value::Input::new(su, &fvk[j].pol, &fvk[j].nk, &bl, &note, meta, vec![]);
                cell.nf[j] = w.input[j].nf(su);
                Spend { r: place(item[j].map_or(home, |x| x.account)), v: note.v, rho: note.rho, rcm: note.rcm, bl, meta }
            });
            let create: [Create; 2] = std::array::from_fn(|j| {
                let ad = action_label(&cell.nf[j], &cell.rk, j);
                let (note, made) = if let Some(p) = r.pays.get(payees[i - lo]).filter(|_| j == 1) {
                    let fs = if p.record { Z } else { f("fs", i) };
                    let y = pay::<K>(su, &fvk[1].ovk, &p.to, p.v, &ad, &cell.nf[1], &fs, &p.text);
                    (cell.cm[1], cell.hdr[1], cell.ct, cell.out, cell.mem) = (y.cm, y.hdr, y.ct, y.out, y.mem);
                    (y.note, Create::Pay { to: p.to.clone(), v: p.v, fs, text: p.text.clone() })
                } else {
                    let v = if j == 0 && i == lo { change as u64 } else { 0 };
                    let (k, _, pk) = own_keys(su, home_fvk, &ad);
                    let y = make(su, &k, &pk, v, &cell.nf[j]);
                    (cell.cm[j], cell.hdr[j]) = (y.1, y.2);
                    if j == 1 {
                        (cell.ct, cell.mem) = (K::fill(&f("fill", i)), memo(su, &k, &ad, &y.1, &[]));
                        cell.out = su.fnn(&by(&rnd), "fill.out", &[&[i as u8]], OUT);
                    }
                    (y.0, Create::Own { v })
                };
                w.output[j] = value::Output { v: note.v, rcm: su.ex("cm", &note.rcm), pk: note.pk };
                made
            });
            w.fact = CellFact { first: (i == 0) as u64, last: (i + 1 == total) as u64, ..Default::default() };
            if i == 0 {
                (w.fact.out, w.e, w.e_mask) = ((public + whole(n)) as u64, amounts, gates.map(|g| g.1));
            } else {
                (w.e, w.e_mask[0]) = ([u, 0], su.ex("lk", &f("lk", i)).s);
            }
            w.next_mask = su.ex("lk", &f("lk", i + 1)).s;
            w.seal_fact(su);
            (cell.lk, u) = (w.fact.lk, w.sum_out());
            parts[i] = Part::Whole { cell, spend, create };
            places.push(item.map(|x| x.map(|x| x.position())));
            witnesses.push(w);
        }
        let approve = Approve { refs: accounts.iter().map(|a| Ref::of(&self.accounts[*a].account.za)).collect(),
            home: place(home), mask, branch: br.id,
            named: (r.pays.len() + if first { x.outs.len() } else { 0 }) as u32, version: VERSION, e, class: class as u8, block, x, prev,
            xpaths: r.coins.iter().map(|i| i.path).collect(), gates: if first { gates } else { Default::default() }, cells: parts };
        let plan = Plan { approve, rk_seeds: (lo..lo + n).map(|i| f("rk", i)).collect(), lk_seeds: (lo..lo + n).map(|i| f("lk", i)).collect(), next: None };
        let mut rk = vec![Z; total];
        for (i, w) in witnesses.iter().enumerate() { rk[lo + i] = w.fact.rk; }
        let hedge = su.g("prove", &[&by(&self.fresh()), &ks, &by(&rnd)]);
        Ok(Session { plan, redo: r.redo, id: Z, unattended: r.unattended, signed: vec![vec![]; accounts.len()], accounts,
            cells: witnesses, places, rk, xauth: vec![], hedge, gate_seeds, proposer: None })
    }

    /// W2, on a plan of this host or of a co-signer's. Returns the id of the entry that it writes.
    pub fn before_signing(&mut self, c: &Chain, p: &Plan, redo: Option<Dg>, unattended: bool, user: &mut dyn FnMut(&Shown) -> bool) -> Result<Dg, E> {
        let (su, tip, a) = (self.su(), c.tip(), &p.approve);
        if self.view.tip() != tip { return Err("build.unread"); }
        let find = |r: &Ref| self.accounts.iter().find(|h| Ref::of(&h.account.za) == *r).ok_or("W2.account");
        let script = |x: u64, y: u8, z: u32| self.scripts.iter().find(|s| s.0 == (x, y, z)).map_or(Z, |s| s.1);
        device::check_request::<K>(&device::Table::of(&self.rules), &|r| Ok(device::Held::of(&find(r)?.account, 0)), &script,
            &a.encode(self.rules.design), &mut |_| true)?;
        let (br, mut u) = (self.rules.by_id(a.branch).ok_or("W2.branch")?, 0);
        for (n, (i, cell, spend, create)) in p.own().enumerate() {
            if n == 0 { u = border(br, a.cells.len() - i, a.e); }
            let pol = |j: usize| find(&a.refs[spend[j].r as usize]).map(|h| h.account.fvk.pol);
            let (rk, lk) = (p.rk_seeds.get(n).ok_or("W2.seeds")?, p.lk_seeds.get(n).ok_or("W2.seeds")?);
            req!("W2.rk", cell.rk == policy_commitment(su, &pol(0)?, &pol(1)?, &su.ex("rk", rk).s));
            req!("W2.link", i == 0 || cell.lk == cv(su, u, &su.ex("lk", lk).s));
            if i == 0 {
                let public = a.x.total_out() - a.prev.iter().map(|o| o.amount as i128).sum::<i128>();
                u = value::OFFSET.wrapping_sub((public + fee(br.weight(a.cells.len(), a.x.weight()), br.be, a.e)) as u64);
            }
            for j in 0..2 { u = u.wrapping_add(spend[j].meta.value(spend[j].v)).wrapping_sub(create[j].value()); }
        }
        if matches!(a.cells.last(), Some(Part::Whole { .. })) { req!("W2.link.end", u == value::OFFSET) }
        else { req!("W2.link.next", p.next.is_some_and(|(lk, seed)| lk == cv(su, u, &su.ex("lk", &seed).s))) }

        let (txid, s, h) = (p.outline().txid(), p.inputs(), p.height());
        let logged = self.log.0.iter().find(|e| e.txid == txid).map(|e| e.id);
        req!("W2.same.id", redo.is_none() || logged.is_none() || redo == logged);
        let redo = redo.or(logged);
        let pin = h.saturating_sub(PIN[a.class as usize % 3]);
        req!("W2.expired", a.x.expiry as u64 > tip);
        req!("W2.pinned", pin + 10 <= tip && c.hash(pin) == Some(a.block));
        req!("W2.nonempty", !s.is_empty());
        let free = |k: &Dg| self.view.notes.iter().any(|n| n.nf == *k && self.free(c, n, redo)) || c.coin(k).is_some() && !self.log.locked(c, k, redo);
        req!("W2.free", s.iter().all(free));
        req!("W2.redo", redo.is_none() || self.log.named(redo).next().is_some());
        req!("W2.cancel", redo.is_none() || p.pays() || self.log.named(redo).any(|e| e.meets(&s)));
        for e in self.log.0.iter().filter(|e| e.txid != txid && e.meets(&s) && !e.spent(c, u64::MAX)) {
            let sent = e.sent || e.shared && tip >= e.height() + 10;
            req!("W2.sent", !sent || e.last(c) < tip.max(h + 10));
        }
        let q = pin.max(tip.saturating_sub(FINAL));
        let mut shown = Shown { named: vec![], rivals: vec![] };
        for e in self.log.named(redo) {
            if p.pays() && e.pays {
                req!("W2.read", self.view.from <= e.height());
                req!("W2.mined", c.mined(&e.txid).is_none());
                req!("W2.live", !e.live(c, q) || e.txid == txid && e.inputs == s || e.meets(&s));
                let unnamed = |t: &Dg| self.log.named(redo).all(|o| o.txid != *t);
                shown.rivals.extend(e.inputs.iter().filter_map(|i| c.spent(i)).map(|x| x.1).filter(unnamed));
                shown.rivals.extend(self.log.0.iter().filter(|o| unnamed(&o.txid) && o.last(c) >= tip && o.meets(&e.inputs)).map(|o| o.txid));
            }
            shown.named.push((e.txid, e.live(c, q), e.meets(&s)));
        }
        req!("W2.show", shown.rivals.is_empty() || !unattended);
        if !user(&shown) { return Err("refused"); }
        let id = redo.unwrap_or(su.h2("row.id", &[&by(&txid)]));
        let sent = self.log.0.iter().any(|e| e.txid == txid && e.sent);
        let shared = a.refs.iter().any(|r| matches!(r, Ref::Shared(_)));
        self.log.0.push(Entry { id, txid, inputs: s, x: a.x.expiry as u64, branch: a.branch, pays: p.pays(), sent, shared });
        Ok(id)
    }

    /// W3: a checked transaction in the mempool that spends the host's own inputs.
    pub fn saw(&mut self, c: &Chain, t: &Tx) {
        let coin = |k: &Dg| base::on("W3.coins") && c.coin(k).is_some_and(|p| self.scripts.iter().any(|s| s.1 == p.script));
        let mine: Vec<Dg> = t.keys().into_iter().filter(|k| self.view.notes.iter().any(|n| n.nf == *k) || coin(k)).collect();
        let txid = t.txid();
        if mine.is_empty() || t.c() == 0 { return; }
        if self.log.0.iter().all(|e| e.txid != txid) {
            let id = self.su().h2("row.id", &[&by(&txid)]);
            self.log.0.push(Entry { id, txid, inputs: mine, x: t.x.expiry as u64, branch: t.branch, pays: true, sent: true, shared: false });
        }
        self.log.mark_sent(&txid);
    }

    /// The statement of the authority proof on this chain; block h - 32 must exist.
    pub fn subject(c: &Chain, s: &Session) -> Result<Subject, E> {
        let m = s.plan.outline().sighash(&s.plan.approve.prev);
        let block = |k: usize| c.hash(s.plan.height() - PIN[k]).ok_or("prove.early");
        let m = [pinned(0, &m, &block(0)?), pinned(1, &m, &block(1)?), pinned(2, &m, &block(2)?)];
        Ok(Subject { m, rk: s.rk.clone(), ..Default::default() })
    }
    /// The witness of the session's mask, with the t least seats of each policy. A flat prover tests the replies first, and then picks.
    pub fn masked(&self, s: &Session) -> Masked {
        let quorums = s.accounts.iter().zip(&s.signed).map(|(a, g)| {
            let (policy, mut signed) = (self.accounts[*a].account.policy.clone(), g.clone());
            signed.sort_by_key(|x| x.0);
            if !self.rules.design.flat() { signed.dedup_by_key(|x| x.0); signed.truncate(policy.t as usize); }
            Quorum { policy, signed }
        }).collect();
        let cells = s.plan.own().zip(&s.cells).map(|(o, w)| {
            CellOpening { cell: o.0, pol: [w.input[0].pol, w.input[1].pol], mask: w.rk_mask, pad: [0; 15] }
        }).collect();
        Masked { class: s.plan.approve.class as usize, quorums, cells }
    }
    pub fn authorize(&self, c: &Chain, p: &dyn Prover, s: &Session, kind: Kind) -> Proved {
        p.authority(&Self::subject(c, s).map_err(|e| vec![e])?, &[self.masked(s)], kind, &s.hedge)
    }
    /// The witnesses of P on root(h); block h must exist.
    pub fn witnesses(c: &Chain, s: &Session) -> Result<Vec<value::Witness>, E> {
        let h = s.plan.height();
        if h > c.tip() { return Err("prove.early"); }
        Ok(s.cells.iter().zip(&s.places).map(|(w, at)| {
            let mut w = w.clone();
            w.fact.root = c.root(h);
            for j in 0..2 { if let Some((b, pos)) = at[j] { w.input[j].path = c.path(b, pos, h); } }
            w
        }).collect())
    }
    pub fn values(c: &Chain, p: &dyn Prover, s: &Session) -> Result<Vec<Vec<u8>>, Vec<E>> {
        Self::witnesses(c, s).map_err(|e| vec![e])?.iter().map(|w| p.value(w, &s.hedge)).collect()
    }
    /// The tests of Release that read the log.
    pub fn may_send(&self, c: &Chain, s: &Session) -> Result<(), E> {
        let (tip, h, txid, inputs) = (c.tip(), s.plan.height(), s.plan.outline().txid(), s.plan.inputs());
        req!("release.logged", self.log.0.iter().any(|e| e.txid == txid));
        req!("release.superseded", self.log.named(Some(s.id)).last().is_none_or(|e| e.txid == txid || self.log.0.iter().any(|o| o.txid == txid && o.sent)));
        req!("release.early", tip >= h + 10);
        req!("release.late", s.plan.approve.x.expiry as u64 >= tip + 4);
        req!("release.unattended", !s.unattended || tip <= h + 18);
        let rival = |e: &Entry| e.sent && e.txid != txid && e.meets(&inputs) && e.last(c) >= tip && !e.spent(c, u64::MAX);
        req!("release.rival", !self.log.0.iter().any(rival));
        Ok(())
    }
    /// Release of a lone transaction.
    pub fn release(&mut self, c: &Chain, p: &dyn Prover, s: &Session) -> Result<Bundle, Vec<E>> {
        self.may_send(c, s).map_err(|e| vec![e])?;
        let mut objects = Self::values(c, p, s)?;
        objects.push(self.authorize(c, p, s, Kind::Authority)?);
        let b = Bundle { tx: s.transaction(), objects };
        check_bundle(c, &b).map_err(|e| vec![e])?;
        self.log.mark_sent(&b.tx.txid());
        Ok(b)
    }

    /// The mints of a coinbase for the next block, built under the miner's account.
    pub fn mints(&mut self, c: &Chain, account: usize, to: &[(Address, u64)]) -> Vec<Mint> {
        let (su, at, prev) = (self.su(), c.tip() + 1, c.hash(c.tip()).unwrap());
        let mut v = [self.texts(), cat(&[prev, slot(&[at]), self.accounts[account].account.acc])].concat();
        for (a, vm) in to { v.extend(a.encode()); v.extend(vm.to_le_bytes()); }
        let z = self.fresh();
        let rnd = su.g("hedge", &[&by(&z), &self.hedges(&[account]), &by(&su.h2("build.mint", &[&v]))]);
        to.iter().enumerate().map(|(k, (a, vm))| {
            let nonce = su.f(&rnd, "nonce", &[&[k as u8]]);
            let ad = mint_label(at, &prev, k as u64, *vm, &nonce);
            let p = pay::<K>(su, &self.accounts[account].account.fvk.ovk, a, 0, &ad, &ad, &Z, &[]);
            Mint { vm: *vm, cm: p.cm, nonce, ct: p.ct, out: p.out, mem: p.mem }
        }).collect()
    }

    /// The shadow cell of a payer or address proof: its witness, whose root is that of its tree. The device then attests on its rk.
    pub fn shadow(&mut self, c: &Chain, account: usize, subject: &request::Subject, nu: &Dg, text: &[u8], spent: Shadowed) -> value::Witness {
        let (su, br) = (self.su(), c.rules.at(c.tip()));
        let z = self.fresh();
        let f = &self.accounts[account].account.fvk;
        let mut w = value::Witness::default();
        let (root, out) = match spent {
            Shadowed::Note(n) => {
                let h = default_height(c.tip());
                w.input[0] = value::Input::new(su, &f.pol, &f.nk, &n.bl, &n.note, n.meta, c.path(n.height, n.pos, h));
                (c.root(h), 0)
            }
            Shadowed::Address(d) => {
                let ivk = &self.accounts[account].ivk;
                let (note, path, root) = imaginary(su, br, &ivk.address(&d).pk, subject, nu, text);
                w.input[0] = value::Input::new(su, &f.pol, &f.nk, &ivk.blind(&d), &note, IMAGINARY, path);
                (root, 1)
            }
            Shadowed::Dummy(rk, j) => {
                let d = dummy(su, f, &rk, j);
                w.input[0] = value::Input::new(su, &f.pol, &f.nk, &d.1, &d.0, Meta::output(0), vec![]);
                (c.root(default_height(c.tip())), 0)
            }
            Shadowed::Nothing(root) => {
                let d = dummy(su, f, &Z, 0);
                w.input[0] = value::Input::new(su, &f.pol, &f.nk, &d.1, &d.0, Meta::output(0), vec![]);
                (root, 0)
            }
        };
        let v = su.h2("attest", &[&self.texts(), &cat(&[self.accounts[account].account.acc, subject.digest(br.id, nu, &Z, text), root])]);
        let rnd = su.g("hedge", &[&by(&z), &self.hedges(&[account]), &by(&v)]);
        w.rk_mask = su.ex("rk", &su.f(&rnd, "rk", &[])).s;
        w.e_mask = [0, 1].map(|j| su.ex("gate", &su.f(&rnd, "gate", &[&[j]])).s);
        let rk = policy_commitment(su, &f.pol, &f.pol, &w.rk_mask);
        let d = dummy(su, f, &rk, 1);
        w.input[1] = value::Input::new(su, &f.pol, &f.nk, &d.1, &d.0, Meta::output(0), vec![]);
        for j in 0..2 {
            let nf = w.input[j].nf(su);
            let (k, _, pk) = own_keys(su, f, &action_label(&nf, &rk, j));
            let v = if j == 0 { w.input[0].value() - out } else { 0 };
            w.output[j] = value::Output { v, rcm: su.ex("cm", &make(su, &k, &pk, v, &nf).0.rcm), pk };
        }
        w.fact = CellFact { first: 1, last: 1, out, root, ..Default::default() };
        w.seal_fact(su);
        w
    }
}
pub enum Shadowed { Note(Owned), /** the dummy of action j in the cell with this rk */ Dummy(Dg, usize), Address(kem::Div), /** only dummies, under any root, for attacks */ Nothing(Dg) }
pub const IMAGINARY: Meta = Meta { mode: 1, amt: 1, w2: !0, w3: !0 };
/// The imaginary note of an address proof, its path and the root of its one-leaf tree.
pub fn imaginary(su: Suite, br: &Branch, pk: &Dg, subject: &request::Subject, nu: &Dg, text: &[u8]) -> (Note, Path, Dg) {
    let m = by(&subject.digest(0, nu, &Z, text));
    let note = Note { v: 0, rho: su.g("shd.rho", &[&m]), rcm: su.g("shd.rcm", &[&m]), pk: *pk };
    let path: Path = crate::tree::pads(br.depth())[..br.depth()].iter().map(|p| (0, *p)).collect();
    let root = base::climb(leaf(&note.cm(su), &IMAGINARY), &path);
    (note, path, root)
}

impl Session {
    /// Files a device's reply for the member at this seat (0 for single accounts).
    pub fn file(&mut self, seat: usize, r: device::Reply) {
        let a = &self.plan.approve;
        if !base::need("session.msg", r.msg == message(&pinned(a.class as u64, &self.plan.outline().sighash(&a.prev), &a.block), a.mask)) { return; }
        for (g, s) in self.signed.iter_mut().zip(r.signatures) { g.push((seat, s)); }
        if !r.transparent.is_empty() { self.xauth = r.transparent; }
    }
    /// The transaction, once every cell is whole.
    pub fn transaction(&self) -> Tx {
        let a = &self.plan.approve;
        Tx { version: a.version, branch: a.branch, x: a.x.clone(), e: a.e, cells: self.plan.own().map(|o| o.1.clone()).collect(),
            mints: vec![], token: Token::default(), xauth: self.xauth.iter().map(|s| (ALL, *s)).collect() }
    }
    /// The token that opens gate j.
    pub fn token(&self, su: Suite, j: u8) -> Token {
        let other = self.plan.approve.gates[2 - j as usize];
        Token { j, seed: self.gate_seeds[j as usize - 1], sib: cv(su, other.0, &other.1) }
    }
    /// What a party sends in the step Draft: rk and the digests of each cell, and the opening of its first link.
    pub fn draft(&self) -> Draft {
        Draft { cells: self.plan.own().map(|o| (o.1.rk, o.1.digests())).collect(),
            link: (self.plan.own().next().unwrap().1.lk, self.plan.lk_seeds[0]) }
    }
    /// Takes in the drafts of all parties. The border links must open to the public sums.
    pub fn complete(&mut self, rules: &Rules, a: &Agreed, party: usize, drafts: &[Draft]) -> Result<(), E> {
        let (su, br) = (rules.design.suite(), rules.by_id(self.plan.approve.branch).unwrap());
        if drafts.len() != a.cells.len() { return Err("joint.parties"); }
        self.proposer = drafts.get(1).map(|d| (a.cells[0], d.link.0));
        for (p, d) in drafts.iter().enumerate() {
            req!("joint.layout", d.cells.len() == a.cells[p]);
            req!("joint.border", p == 0 || d.link.0 == cv(su, a.border(br, p), &su.ex("lk", &d.link.1).s));
            for (i, x) in d.cells.iter().enumerate().filter(|_| p != party) {
                let at = a.first(p) + i;
                if at < self.rk.len() { (self.rk[at], self.plan.approve.cells[at]) = (x.0, Part::Digests(x.1)); }
            }
        }
        if let Some(d) = drafts.get(party + 1) {
            self.plan.next = Some(d.link);
            let w = self.cells.last_mut().unwrap();
            (w.next_mask, w.fact.lk_next) = (su.ex("lk", &d.link.1).s, d.link.0);
        }
        Ok(())
    }
}
#[derive(Clone, Debug)]
pub struct Draft { pub cells: Vec<(Dg, [Dg; 3])>, pub link: (Dg, Dg) }

/// In the step Send, a peer checks the proposer's cells, value proofs and authorization of X against m, root(h) and its chain.
pub fn accept_proposer(c: &Chain, s: &Session, cells: &[Cell], xauth: &[(u8, Dg)], proofs: &[Vec<u8>]) -> Result<(), E> {
    let (o, a) = (s.plan.outline(), &s.plan.approve);
    let br = c.rules.by_id(a.branch).ok_or("joint.branch")?;
    let (n, next) = s.proposer.as_ref().ok_or("joint.session")?;
    req!("joint.count", cells.len() == *n);
    req!("joint.cells", cells.iter().zip(&o.cells).all(|(x, d)| x.digests() == *d));
    req!("joint.rk", cells.iter().zip(&s.rk).all(|(x, rk)| x.rk == *rk));
    req!("joint.unspent", cells.iter().flat_map(|x| x.nf).all(|n| !c.filed.contains(&n)) && a.x.ins.iter().zip(&a.prev).all(|(i, p)| c.coin(&i.outpoint) == Some(p)));
    let m0 = pinned(0, &o.sighash(&a.prev), &a.block);
    req!("joint.transparent", xauth.len() == a.prev.len()
        && xauth.iter().zip(&a.prev).enumerate().all(|(i, (x, p))| x.0 == ALL && crate::xsig::verify(&p.script, &x_message(&o, &m0, i, ALL), &x.1)));
    let out = a.x.total_out() - a.prev.iter().map(|p| p.amount as i128).sum::<i128>() + fee(br.weight(o.cells.len(), a.x.weight()), br.be, a.e);
    let t = Tx { cells: [cells, &[Cell { lk: *next, ..Default::default() }]].concat(), ..Default::default() };
    let facts = t.facts(&c.root(s.plan.height()), out);
    req!("joint.value", proofs.len() >= cells.len() && facts[..cells.len()].iter().zip(proofs).all(|(f, p)| c.check(br, Kind::Value, &f.digest(), p)));
    Ok(())
}

/// Every rule that a lone transaction with bare proofs must meet at the next height.
pub fn check_bundle(c: &Chain, b: &Bundle) -> Result<Facts, E> {
    let d = c.check_tx(c.tip() + 1, &b.tx)?;
    let nfs: Vec<Dg> = b.tx.cells.iter().flat_map(|x| x.nf).collect();
    req!("bundle.new", nfs.iter().enumerate().all(|(i, n)| *n != Z && !c.filed.contains(n) && !nfs[..i].contains(n)));
    let f = c.facts(&b.tx, &d);
    if b.tx.c() == 0 { return Ok(f); }
    if b.objects.len() != b.tx.c() + 1 { return Err("bundle.objects"); }
    req!("bundle.authority", c.check(c.next(), Kind::Authority, &f.authority, &b.objects[b.tx.c()]));
    req!("bundle.value", f.values.iter().zip(&b.objects).all(|(d, o)| c.check(c.next(), Kind::Value, d, o)));
    Ok(f)
}

/// A payer or address proof, as its verifier receives it.
pub struct Disclosure { pub fact: CellFact, pub value: Vec<u8>, pub authority: Vec<u8> }
/// address: the address whose full fingerprint is the subject, for ADDR.
pub fn check_disclosure<K: Kem>(c: &Chain, subject: &request::Subject, nu: &Dg, text: &[u8], address: Option<&Address>, d: &Disclosure) -> Result<(), E> {
    let (su, br) = (c.rules.design.suite(), c.rules.at(c.tip()));
    let mut f = CellFact { first: 1, last: 1, lk_next: Z, ..d.fact };
    match subject {
        request::Subject::Payer { txid, a, nf, cm, cell } => {
            let s = c.mined(txid).and_then(|h| c.stored(h)).ok_or("payer.mined")?;
            let t = &s.txs[s.ids.iter().position(|i| i == txid).unwrap()];
            let j = (*a % 2) as usize;
            req!("payer.action", t.cells.get(*a as usize / 2).is_some_and(|x| x.nf[j] == *nf && x.cm[j] == *cm && x.digests() == *cell));
            if base::on("payer.nullifier") { f.nf[0] = *nf; }
            f.out = 0;
        }
        request::Subject::Addr(fp) => {
            let a = address.ok_or("addr.address")?;
            req!("addr.fingerprint", a.fingerprint::<K>(su, &c.rules.tv(a.ver).unwrap_or(Z)) == *fp);
            if base::on("addr.root") { f.root = imaginary(su, br, &a.pk, subject, nu, text).2; }
            if base::on("addr.out") { f.out = 1; }
        }
    }
    let m = subject.digest(br.id, nu, &f.rk, text);
    req!("shadow.value", c.check(br, Kind::Value, &f.digest(), &d.value));
    req!("shadow.authority", c.check(br, Kind::Authority, &authority_root(1, &[m; 3], &[f.rk]), &d.authority));
    Ok(())
}
