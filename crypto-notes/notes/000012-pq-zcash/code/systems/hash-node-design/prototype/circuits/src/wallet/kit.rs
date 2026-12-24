//! A small world for tests and counts: accounts, a chain of anchors, plans, and the workflows of Appendix C.
//! Keys, notes and the signers' bits come from a fixed generator, so nothing here is secret.
//! NOTE facts are given by a circuit that stands in for tail and exports any root.
use super::{build::*, flows::*, open::*, sig::Scheme};
use crate::registry::*; use base::Rng; use facts::{epoch::{AppendTree, Ring}, tree::Tree, values::*, *}; use prover::circuit::*; use step::Registry;

pub fn registry(cf: &Config) -> Registry { let mut t = wallet(cf, &[J, TAIL], &[]);
    t.push(step::Entry::new(TAIL, "given", cf.shapes.b, (1, 54), &[], 1, 4, |c: &mut Cx, _: &[Dv], w: Option<&dyn std::any::Any>| c.digest(w.map_or(&Z, |w| w.downcast_ref().unwrap())))); from_table(cf, t) }
fn mask12(r: &mut Rng) -> Mask { [r.dg(), r.dg(), r.dg()].concat().try_into().unwrap() }
fn secret(r: &mut Rng) -> (Dg, Mask) { (r.dg(), mask12(r)) }

#[derive(Clone)] pub struct Account { pub policy: Policy, pub seeds: Vec<Dg>, pub nk: (Dg, Mask), pub bl: (Dg, Mask) }
impl Account { pub fn new(r: &mut Rng, t: u64, n: usize) -> Account { let mut k: Vec<(Dg, Dg)> = (0..n).map(|_| { let a = r.dg(); (Scheme::Real.kd(&a, &[]), a) }).collect(); k.sort_by_key(|x| [x.0[3], x.0[2], x.0[1], x.0[0]]);
        let f = r.dg(); Account { policy: Policy::new(ALG_AP, t, k.iter().map(|x| (x.0, Z)).collect(), |i| h2d("fill", &[&f, &[i as u64]])), seeds: k.iter().map(|x| x.1).collect(), nk: secret(r), bl: secret(r) } }
    pub fn pk(&self) -> Dg { pk(&ow(&self.nk, &self.policy.ak), &self.bl) }
    /// The last t members sign.
    pub fn sign(&self, sg: Scheme, msg: &Dg) -> Vec<Signed> { let n = self.seeds.len(); (n - self.policy.t as usize..n).map(|i| Signed { policy: self.policy.clone(), index: i, sig: sg.sign(&self.seeds[i], &[], msg, &Z, &[i as u64; 4]).unwrap() }).collect() } }

/// The open epoch is K; notes of epoch K are new, and older ones come with NOTE facts.
pub const K: u64 = 9;
pub struct World { pub p: Params, pub r: Rng, pub tree: AppendTree, pub ring: Ring, pub anc: Anchor, pub height: i64, old: Vec<Note> }
impl Chain for World { fn anchor(&self) -> Anchor { self.anc } fn ring(&self, old: &Dg) -> Option<Path> { self.ring.find(old) }
    fn member(&self, cm: &Dg, e0: u64) -> Option<Path> { let (s, i) = self.tree.find(cm).filter(|_| e0 == K)?; Some(self.tree.path(s, i)) } }
impl World {
    pub fn new(p: Params, seed: u64) -> World { let mut r = Rng::new(seed); let anc = Anchor { k: K, t: [r.dg(), r.dg()], ..Default::default() };
        let mut w = World { p, r, tree: AppendTree::new(&p), ring: Ring::default(), anc, height: 200, old: vec![] }; w.block(&[]); w }
    pub fn block(&mut self, vals: &[Dg]) { self.ring.set(Ring::leaf(self.height), self.anc.digest()); self.height += 1; if !vals.is_empty() { self.tree.push(self.height as usize, vals); }
        (self.anc.r[1], self.anc.w, self.anc.rest) = (self.tree.root(), self.ring.root(), [self.height as u64; 4]); }
    pub fn x(&self) -> u64 { K * self.p.e() + 15 }
    pub fn draw(&self, fee: u64, rung: u64) -> Draw<'_> { Draw { chain: self, x: self.x(), fee, rung } }
    pub fn spend(&mut self, a: &Account, v: u64, old: bool) -> Item { let r = &mut self.r; let note = Note { kind: MINT, v, psi: r.dg(), rcm: secret(r), ak: a.policy.ak, nk: a.nk, bl: a.bl, e0: if old { 2 } else { K } };
        let s = Spend { note, dl: K * self.p.e() + 40, theta0: r.dg()[..3].try_into().unwrap(), s_a: mask12(r) }; if old { self.old.push(note) } else { self.block(&[note.cm()]) } Item::Spend(s) }
    pub fn output(&mut self, by: &Account, to: &Account, v: u64) -> Item { let r = &mut self.r; Item::Output(Output { v, au: by.policy.ak, pk: to.pk(), rcm: secret(r), rnd: r.dg()[..3].try_into().unwrap(), s_pad: mask12(r), s_a: mask12(r) }) }
    pub fn fee(&mut self, a: &Account, w: u64) -> Item { let r = &mut self.r; Item::Fee(FeeSlot { w, au: a.policy.ak, pk: a.pk(), rcm: r.dg(), kf: r.dg(), cap: w.min(12), dl: K * self.p.e() + 40, s_a: mask12(r) }) }
    pub fn plan(&mut self, items: Vec<Item>) -> Plan { Plan { vbal: items.iter().fold(0, |s, i| s.wrapping_add(i.signed_value())), items, m: self.r.dg(), com: Z, flo: 0 } }
    /// c cells under one account: two spends and two outputs in each, but the last cell has the fee slot in place of its second output.
    pub fn payment(&mut self, a: &Account, c: usize, old: [bool; 2]) -> Plan { let mut v = vec![];
        for j in 0..c { v.extend([self.spend(a, 50, old[0]), self.spend(a, 40, old[1]), self.output(a, a, 60)]); v.push(if j + 1 < c { self.output(a, a, 30) } else { self.fee(a, 26) }); } self.plan(v) }
    pub fn note_fact(&self, n: &Note) -> Dg { fact_note(n.e0, K, &n.lambda(), &n.key(), &self.anc.t[0]) }
    /// The NOTE facts of the old inputs of a plan, in an object of rank 55.
    pub fn ready(&self, pv: &Prover, pl: &Plan) -> Option<Held> { let f: Vec<Tree> = pl.items.iter().filter_map(|i| match i { Item::Spend(s) if s.note.e0 < K => Some(Tree::leaf(self.note_fact(&s.note))), _ => None }).collect();
        if f.is_empty() { return None; } let t = Tree::packed(&f); let h = pv.pick(&pv.step(TAIL, None, &[], &t.root, t.clone())?, &[], Some(pv.ranks.notes)); pv.steps(); h }
    /// Seats with a pad on every pair.
    pub fn seats(&mut self, n: usize) -> Vec<Seat> { let mut s: Vec<Seat> = (0..n).map(|p| Seat { p, edges: vec![] }).collect();
        for p in 0..n { for q in p + 1..n { let (u, m) = secret(&mut self.r); s[p].edges.push((q, u, m)); s[q].edges.push((p, u, m)); } } s }
}
pub fn approve(pv: &Prover, pl: &Plan, positions: &[usize], by: &[&Account]) -> Approval { let m = pl.msg(positions); Approval { positions: positions.to_vec(), signers: by.iter().flat_map(|a| a.sign(pv.sg, &m)).collect() } }
/// The object is the version of this plan, as a relay would test it.
pub fn is_version(pv: &Prover, h: &Held, pl: &Plan, dr: &Draw) -> bool { h.obj.id == PAY && h.obj.rank == pv.version_rank(dr) && h.obj.root == at(&pl.version_digest(&pv.p, dr.x, dr.fee).unwrap(), &dr.chain.anchor().digest()) && pv.r.check(&h.obj) }

/// A joint payment. owner[i] is the party of position i; party np is the common payment, made by party 0 under a 2-of-3 key. The last party pays the fee and joins.
pub struct Joint { pub plan: Plan, pub accounts: Vec<Account>, pub masks: Vec<Vec<usize>>, pub seats: Vec<Seat> }
pub fn joint(w: &mut World, np: usize, owner: &[usize], spends: &[usize]) -> Joint { let accounts: Vec<Account> = (0..=np).map(|p| if p < np { Account::new(&mut w.r, 1, 1) } else { Account::new(&mut w.r, 2, 3) }).collect();
    let items: Vec<Item> = owner.iter().enumerate().map(|(i, p)| { let a = &accounts[*p]; if i + 1 == owner.len() { w.fee(a, 20) } else if spends.contains(&i) { w.spend(a, 60, false) } else { w.output(a, a, if *p == np { 30 } else { 0 }) } }).collect();
    let masks: Vec<Vec<usize>> = (0..=np).map(|p| (0..owner.len()).filter(|i| owner[*i] == p).collect()).collect(); let mut plan = w.plan(items); (plan.com, plan.flo) = (plan.mask(&masks[np]), 1);
    Joint { plan, accounts, masks, seats: w.seats(np) } }
impl Joint {
    pub fn view(&self, p: usize) -> Plan { self.plan.view(&[&self.masks[p][..], if p == 0 { self.masks.last().unwrap() } else { &[] }].concat()) }
    pub fn parts(&self, pv: &Prover) -> Option<Vec<(Held, PartState, [Dg; 16])>> { let np = self.seats.len(); (0..np).map(|p| { let ms: Vec<usize> = [p].into_iter().chain((p == 0 && !self.masks[np].is_empty()).then_some(np)).collect();
        let ap: Vec<Approval> = ms.iter().map(|m| approve(pv, &self.plan, &self.masks[*m], &[&self.accounts[*m]])).collect(); let (h, s) = pv.part(&self.view(p), &ap, &self.seats[p], None)?; Some((h, s, self.seats[p].tags())) }).collect() }
    pub fn run(&self, pv: &Prover, dr: &Draw) -> Option<Held> { let (np, closed) = (self.seats.len(), self.plan.view(&[])); let b = pv.close(&closed, &self.parts(pv)?)?;
        if np == 2 && self.plan.cells() == 1 { return pv.join_cell(&pv.own_facts(&self.view(0), None, dr)?[0], &b, &self.view(1), None, dr); }
        let o: Vec<Held> = (0..np).map(|p| pv.own_facts(&self.view(p), None, dr)).collect::<Option<Vec<_>>>()?.concat();
        pv.assemble(&o, &b, &closed, &self.plan.items.iter().map(|i| i.fact(&pv.p, dr.x, dr.fee)).collect::<Option<Vec<_>>>()?, dr) }
}

pub type Steps = Vec<(usize, u64, f64)>;
/// Run every workflow, test its result, and report its steps. full adds the largest ones.
pub fn workflows(pv: &Prover, full: bool, mut report: impl FnMut(&str, Steps)) { let mut w = World::new(pv.p, 1); let one = Account::new(&mut w.r, 1, 1);
    let mut done = |name: &str, h: Option<Held>, pl: &Plan, dr: &Draw| { let h = h.unwrap_or_else(|| panic!("{name}: refused by {:?}", base::failed())); if h.obj.rank >= pv.ranks.version { assert!(is_version(pv, &h, pl, dr), "{name}"); } else { assert!(pv.r.check(&h.obj)); } report(name, pv.steps()); h };
    for (name, old) in [("one_cell_new", [false; 2]), ("one_cell_old", [true; 2]), ("one_cell_mixed", [true, false])] { let pl = w.payment(&one, 1, old); let (dr, ap, rd) = (w.draw(0, 0), approve(pv, &pl, &pl.all(), &[&one]), w.ready(pv, &pl));
        done(name, pv.pay(&pl, &[ap], rd.as_ref(), &dr), &pl, &dr); }
    let pl = w.payment(&one, 1, [false; 2]); let ap = [approve(pv, &pl, &pl.all(), &[&one])];
    let (f, b, v) = { let dr = w.draw(0, 0); let f = done("facts_alone", pv.facts(&pl, None, &dr, Some(pv.ranks.hand_off)), &pl, &dr); done("signature_after_facts", pv.sign_after(&f, &pl, &ap[0].signers, &dr), &pl, &dr);
        let b = done("bundle_alone", pv.bundle(&pl, &ap, None, &dr), &pl, &dr); (f, b, done("ordered_one_cell", pv.before_draw(&pl, &ap, None).and_then(|h| pv.on_bundle(&h, &pl, &dr)), &pl, &dr)) };
    for _ in 0..8 { w.block(&[]); }
    let dr = w.draw(0, 0); done("stranger_joins_with_lift", pv.join_halves(&f, &b, &pl.view(&[]), &dr), &pl, &dr);
    let up = w.draw(4, 1); done("higher_fee_with_lift", pv.bump(&v, &pl, &up), &pl, &up); assert!(pv.bump(&v, &pl, &w.draw(1, 0)).is_none() != pv.r.p.cyclic); base::failed(); pv.steps();
    let later = Draw { x: dr.x + 16, ..dr }; done("renewal_on_b", pv.on_bundle(&b, &pl, &later), &pl, &later);
    let pl = w.payment(&one, 1, [true; 2]); let (dr, ap, rd) = (w.draw(0, 0), [approve(pv, &pl, &pl.all(), &[&one])], w.ready(pv, &pl).unwrap()); let b = pv.bundle(&pl, &ap, None, &dr).unwrap();
    done("bundle_first_then_old_inputs", pv.join(&b, &rd).and_then(|h| pv.on_bundle(&h, &pl, &dr)), &pl, &dr);
    for (t, n, old) in [(2, 3, false), (2, 3, true), (7, 15, false), (7, 15, true), (15, 15, false)] { if t == 15 && !full { continue; } let a = Account::new(&mut w.r, t, n); let pl = w.payment(&a, 1, [old; 2]);
        let (dr, ap, rd) = (w.draw(0, 0), approve(pv, &pl, &pl.all(), &[&a]), w.ready(pv, &pl)); done(&format!("{t}_of_{n}_{}", ["new", "old"][old as usize]), pv.pay(&pl, &[ap], rd.as_ref(), &dr), &pl, &dr); }
    let a: Vec<Account> = (0..4).map(|_| Account::new(&mut w.r, 1, 1)).collect(); let items = vec![w.spend(&a[0], 5, false), w.spend(&a[1], 6, false), w.spend(&a[2], 7, false), w.fee(&a[3], 14)]; let pl = w.plan(items);
    let dr = w.draw(0, 0); done("four_accounts", pv.pay(&pl, &[approve(pv, &pl, &pl.all(), &a.iter().collect::<Vec<_>>())], None, &dr), &pl, &dr);
    done("two_masks", pv.pay(&pl, &[approve(pv, &pl, &[0, 1], &[&a[0], &a[1]]), approve(pv, &pl, &[2, 3], &[&a[2], &a[3]])], None, &dr), &pl, &dr);
    for c in [2, 3, 60] { if c == 60 && !full { continue; } let pl = w.payment(&one, c, [false; 2]); let (dr, ap) = (w.draw(0, 0), approve(pv, &pl, &pl.all(), &[&one]));
        let k = pv.before_approval(pv.start(None), &pl, final_keys(&ap.signers), &dr).unwrap(); done(&format!("cells_{c}_before"), Some(k.held.clone()), &pl, &dr); done(&format!("cells_{c}_after"), pv.after_approval(k, &pl, &ap.signers, &dr), &pl, &dr);
        done(&format!("ordered_cells_{c}"), pv.before_draw(&pl, &[ap.clone()], None).and_then(|h| pv.on_bundle(&h, &pl, &dr)), &pl, &dr);
        let (f, b) = (pv.facts(&pl, None, &dr, Some(pv.ranks.hand_off)).unwrap(), pv.bundle(&pl, &[ap], None, &dr).unwrap()); done(&format!("halves_cells_{c}"), pv.join_halves(&f, &b, &pl.view(&[]), &dr), &pl, &dr); }
    let sixteen: Vec<usize> = (0..240).map(|i| i / 15).collect(); let eight = [0, 1, 8, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 7, 7, 7, 7];
    for (name, np, owner, spends) in [("two_payers_one_cell", 2, &[1, 0, 0, 1][..], vec![0, 1]), ("two_payers_two_cells", 2, &[0, 0, 2, 0, 1, 1, 1, 1], vec![0, 4]), ("three_payers", 3, &[0, 1, 3, 0, 2, 1, 2, 2], vec![0, 1, 4]),
        ("eight_payers_five_cells", 8, &eight, vec![0, 1, 3, 4, 5, 6, 7, 16]), ("sixteen_payers_60_cells", 16, &sixteen, (0..240).step_by(15).collect())] { if np > 3 && !full { continue; }
        let j = joint(&mut w, np, owner, &spends); let dr = w.draw(0, 0); done(name, j.run(pv, &dr), &j.plan, &dr); }
}
