//! Attacks on the wallet's circuits. Each is refused, and is accepted once the named checks are deleted.
//! Its last step also runs on the real prover in small shapes: Check refuses the forced proof, and accepts the proof for the circuit without those checks.
use base::{failed, set_hints, without}; use circuits::{registry::*, wallet::{apps::*, build::{self, *}, flows::*, gadgets::*, kit::*, open::*, sig::*}};
use facts::{tree::Tree, values::{self as v, *}, *}; use prover::field::{kinv, kmul}; use std::any::Any; use step::{Cheat, Registry, System};

/// The last step of an attack: id, the child's tree, witness.
type Last = (usize, Tree, Box<dyn Any>);
const P: Params = Params::SMALL;
fn config(system: System) -> Config { Config { p: P, shapes: Shapes::TEST, system, cyclic: false, tower: false } }
struct Lab<'a> { r: &'a Registry, w: World, a: Account, thief: Account }
fn leaves(f: &[Dg]) -> Tree { Tree::packed(&f.iter().map(|x| Tree::leaf(*x)).collect::<Vec<_>>()) }
/// Recompute what follows from an Act's words.
fn reseal(w: &mut PayWit) { let e = P.epoch(w.x);
    for a in &mut w.acts { if a.on == 0 { continue; } let lam = v::kh("cm", &[&a.l, &[2 - a.spend]]);
        if a.spend == 1 { a.d.id = spend_id(&lam, a.dl, &a.theta0); a.s1 = xof(&nf_key(&lam, &a.nk.0, &a.rcm.0, &a.bl.0), &[(e + 1) / 2], 3, 12 * ((e + 1) % 2) as usize, 12).try_into().unwrap(); }
        else { a.psi = v::com("cm", &lam, &a.s1); a.d.id = cm(a.kind, a.d.v, &a.psi, &a.rcm.0, &a.pk, &a.rcm.1); } }
    w.fee.d.id = fo(&w.fee.rcm, &w.fee.pk, &w.fee.kf, w.fee.cap, w.fee.dl); relist(w) }
fn relist(w: &mut PayWit) { w.d = list_step(&w.walk.d, &[w.acts[0].d.digest(), w.acts[1].d.digest(), w.acts[2].d.digest(), w.fee.d.digest()]); }
impl Lab<'_> {
    fn sg(&self) -> Scheme { Scheme::Real }
    fn pay_on(&self, t: &Tree, pl: &Plan, s: Option<&Signed>, ok: Option<&OkState>) -> PayWit { build::pay(&P, self.sg(), t, &self.w.draw(0, 0),
        &Pay { plan: pl, items: std::array::from_fn(|i| pl.items.get(i)), entries: [Entry::New; 4], source: None, prev: Prev::Empty, ground: Ground::Join, bare: false, ok, signer: s, walk: None }).unwrap().0 }
    /// An honest payment, changed by f.
    fn pay(&mut self, old: bool, f: impl FnOnce(&mut Lab, &Plan, &mut Tree, &mut PayWit)) -> Last { let a = self.a.clone(); let pl = self.w.payment(&a, 1, [old, false]);
        let mut t = match &pl.items[0] { Item::Spend(s) if old => leaves(&[self.w.note_fact(&s.note), [3; 4]]), _ => Tree::empty() };
        let mut w = self.pay_on(&t, &pl, Some(&a.sign(self.sg(), &pl.msg(&pl.all()))[0]), None); f(self, &pl, &mut t, &mut w); (PAY, t, Box::new(w)) }
    /// The thief signs in place of the owner.
    fn thief_signs(&self, pl: &Plan, w: &mut PayWit) { let (s, p) = (&self.thief.sign(self.sg(), &pl.msg(&pl.all()))[0], &self.thief.policy); (w.signer.kd, w.signer.leaf, w.signer.check) = (p.members[0].0, p.path(0), (p.members[0].0, pl.msg(&pl.all()), s.sig.clone())); }
    /// A 2-of-3 payment after one signature; f gives the second.
    fn second(&mut self, f: impl FnOnce(&Lab, &Account, &Plan, &Tree, &OkState) -> PayWit) -> Last { let a = Account::new(&mut self.w.r, 2, 3); let pl = self.w.payment(&a, 1, [false; 2]); let m = pl.msg(&pl.all());
        let (_, t, ok) = build::sig(self.sg(), 4, &Tree::empty(), None, &m, &a.sign(self.sg(), &m)[..1]).unwrap(); let w = f(self, &a, &pl, &t, &ok); (PAY, t, Box::new(w)) }
    /// Keep all of a source's facts, at the chain's anchor.
    fn keep_source(&self, t: &Tree, src: &Tree, pl: &Plan) -> PayWit { let a = self.w.anc; struct Any(Anchor); impl Chain for Any { fn anchor(&self) -> Anchor { self.0 } fn ring(&self, _: &Dg) -> Option<Path> { Some(vec![]) } fn member(&self, _: &Dg, _: u64) -> Option<Path> { None } }
        build::pay(&P, self.sg(), t, &Draw { chain: &Any(a), ..self.w.draw(0, 0) }, &Pay { plan: pl, items: [None; 4], entries: [Entry::Kept; 4], source: Some(src), prev: Prev::Below, ground: Ground::None, bare: false, ok: None, signer: None, walk: None }).unwrap().0 }
    fn shaped(f: [Dg; 4], b: Dg, anc: Dg) -> Tree { Tree::at(Tree::sn(Tree::sn(Tree::empty(), build::quad(&f.map(Tree::leaf))), Tree::leaf(b)), anc) }
    fn two(&mut self) -> Joint { joint(&mut self.w, 2, &[0, 0, 2, 0, 1, 1, 1, 1], &[0, 4]) }
    /// Part for party p of a joint payment, finishing on its OK.
    fn part(&mut self, j: &Joint, p: usize, f: impl FnOnce(&mut Tree, &mut PartWit)) -> Last { let (m, s) = (j.plan.msg(&j.masks[p]), j.accounts[p].sign(self.sg(), &j.plan.msg(&j.masks[p])));
        let (_, mut t, ok) = build::sig(self.sg(), 4, &Tree::empty(), None, &m, &s).unwrap(); let mut w = build::part(&t, &j.plan, &j.masks[p], &mut WalkState { ak: ok.ak, ..Default::default() }, j.plan.cells(), Some(&ok)).unwrap().0;
        f(&mut t, &mut w); (CO, t, Box::new(CoWit { sig: skip_sig(self.sg()), part: w, mix: skip_mix() })) }
    fn states(j: &Joint, sets: &[&[usize]]) -> Vec<PartState> { let pl = &j.plan; sets.iter().map(|s| PartState { n1: pl.items.len() as u64, cnt: s.len() as u64, p: 0, z: s.iter().fold(0u64, |a, i| a.wrapping_add(pl.items[*i].signed_value())),
        cov: pl.mask(s), shared: shared(&pl.m, &pl.com, pl.flo), d: list_digest(&pl.list()), row: Z }).collect() }
    fn mix(&mut self, sets: &[&[usize]], f: impl FnOnce(&mut MixWit)) -> Last { let j = self.two(); let s = Lab::states(&j, sets); let t = leaves(&s.iter().map(|x| x.fact()).collect::<Vec<_>>());
        let mut w = build::mix(&t, &j.plan, &s, None, true).unwrap().0; f(&mut w); (CO, t, Box::new(CoWit { sig: skip_sig(self.sg()), part: skip_part(), mix: w })) }
    /// Close over two honestly mixed parts, whose seats f may change.
    fn close(&mut self, sets: [&[usize]; 2], f: impl FnOnce(&mut Vec<Seat>)) -> Last { let mut j = self.two(); f(&mut j.seats);
        let parts: Vec<_> = Lab::states(&j, &sets).iter().zip(&j.seats).map(|(s, seat)| { let t = Tree::leaf(s.fact()); let (w, _, o) = build::mix(&t, &j.plan, &[*s], Some(seat), true).unwrap();
            assert_eq!(self.r.apply(CO, &[t.root], &CoWit { sig: skip_sig(self.sg()), part: skip_part(), mix: w }), Some(o.fact())); (o, seat.tags()) }).collect();
        let t = leaves(&parts.iter().map(|x| x.0.fact()).collect::<Vec<_>>()); let w = build::close(&t, &j.plan, &parts).unwrap().0; (J, t, Box::new(JoinWit { both: 0, fin: FinWit { close: w, ..skip_fin() } })) }
    fn cell(&mut self, f: impl FnOnce(&mut Lab, &mut Tree, &mut CellWit)) -> Last { let a = self.a.clone(); let pl = self.w.payment(&a, 2, [false; 2]); let mut t = Tree::empty();
        let mut w = build::cell(&P, &t, &self.w.draw(0, 0), &pl.items[..4], &mut WalkState { ak: [a.policy.ak, Z, Z, Z], ..Default::default() }, true, None).unwrap().0; f(self, &mut t, &mut w); (CELL2, t, Box::new([w, skip_cell()])) }
}
type Attack = (&'static str, &'static [&'static str], fn(&mut Lab) -> Last);
include!("attacks/wallet.rs");

/// Prove the last step over an object that holds the child's tree.
fn proved(r: &Registry, make: &dyn Fn() -> Last, force: bool) -> bool { let pr = Prover::new(r, &config(System::Real), Default::default()); let t = make().1; set_hints(vec![]);
    let given = pr.step(TAIL, None, &[], &t.root, t.clone()).unwrap(); let held = pr.pick(&given, &[], Some(55)).unwrap(); let l = make();
    let kids = [if l.0 == ARR { &given.obj } else { &held.obj }, &pr.null.obj];
    let o = r.step_with(l.0, 60, &kids[..r.entry(l.0).children()], vec![], &*l.2, &Default::default(), &Cheat { force, ..Default::default() }); set_hints(vec![]); o.is_some_and(|o| r.check(&o)) }
#[test] fn attacks() { let (ideal, real) = (registry(&config(System::StandIn)), registry(&config(System::Real))); let mut covered = vec![];
    for (n, (what, names, f)) in ATTACKS.iter().enumerate() {
        let make = || { set_hints(vec![]); let mut w = World::new(P, n as u64); let (a, thief) = (Account::new(&mut w.r, 1, 1), Account::new(&mut w.r, 1, 1)); f(&mut Lab { r: &ideal, w, a, thief }) };
        let run = |l: &Last| ideal.apply(l.0, &[l.1.root, Z], &*l.2).is_some();
        let l = make(); failed(); assert!(!run(&l), "accepted: {what}"); let by = failed(); assert!(without(names, || run(&make())), "{what}: refused without {names:?} by {:?}", failed());
        assert!(!proved(&real, &make, true), "proved: {what}"); assert!(without(names, || proved(&registry(&config(System::Real)), &make, false)), "{what}: no proof without {names:?}");
        failed(); println!("{what}: refused by {by:?}, accepted without {names:?}, with real proofs too"); covered.extend(names.iter()); }
    let mut rest: Vec<_> = base::seen().into_iter().filter(|n| !covered.contains(&n) && !["step.", "check.", "ap."].iter().any(|p| n.starts_with(p))).collect(); rest.sort(); covered.sort(); covered.dedup();
    assert_eq!(rest, IMPLIED.iter().map(|x| x.0).collect::<Vec<_>>()); println!("attacks\t{}\nchecks with an attack\t{}\nchecks without\t{}", ATTACKS.len(), covered.len(), rest.len());
    for (n, why) in IMPLIED { println!("checks without\t{n}\t{why}"); } }
/// A selector that is not a bit is refused by the named check.
#[test] fn selectors() { let r = registry(&config(System::StandIn)); let lab = || { let mut w = World::new(P, 1); let (a, thief) = (Account::new(&mut w.r, 1, 1), Account::new(&mut w.r, 1, 1)); Lab { r: &r, w, a, thief } };
    let t = |name: &str, l: Last| { failed(); assert!(r.apply(l.0, &[l.1.root, Z], &*l.2).is_none() && failed().contains(&name), "{name}"); };
    let in_pay: [(&str, fn(&mut PayWit)); 14] = [("act.bit", |w| w.acts[2].on = 2), ("act.type", |w| w.acts[2].spend = 2), ("act.field", |w| w.acts[0].field = [0, 2, 3, 0, 0]), ("fee.bit", |w| w.fee.on = 2), ("ok.bit", |w| w.ok.imp.on = 2),
        ("signer.bit", |w| w.signer.on = 2), ("walk.bit", |w| w.walk.imp.on = 2), ("walk.key", |w| w.keys[0] = [3, 2, 0, 0]), ("pay.ground", |w| w.ground = [1, 0, 1]), ("carry.bit", |w| w.ground = [0, 0, 2]),
        ("pay.source.bit", |w| w.src.lift = 2), ("pay.prev", |w| w.prev = [1, 1]), ("pay.kept.bit", |w| w.kept[0] = 2), ("pay.bare.bit", |w| w.bare = 2)];
    for (n, f) in in_pay { t(n, lab().pay(false, |_, _, _, w| f(w))); }
    let in_cell: [(&str, fn(&mut CellWit)); 3] = [("cell.bit", |w| w.open[0] = 2), ("chain.bit", |w| w.chain.imp.on = 2), ("keep.bit", |w| w.keep.keep = 2)]; for (n, f) in in_cell { t(n, lab().cell(|_, _, w| f(w))); }
    let in_mix: [(&str, fn(&mut MixWit)); 4] = [("mix.bit", |w| w.bare = 2), ("edge.bit", |w| w.edges[0].on = 2), ("edge.party", |w| w.party[..2].fill(1)), ("parts.bit", |w| w.parts[0].imp.on = 2)]; for (n, f) in in_mix { t(n, lab().mix(&[&[0, 1]], f)); }
    let in_part: [(&str, fn(&mut PartWit)); 2] = [("part.bit", |w| w.finish = 2), ("part.floor", |w| w.floor = [1, 1, 1])]; for (n, f) in in_part { let mut l = lab(); let j = l.two(); t(n, l.part(&j, 0, |_, w| f(w))); } }
#[test] fn workflows_on_the_stand_in() { let cf = config(System::StandIn); let r = registry(&cf); workflows(&Prover::new(&r, &cf, Default::default()), true, |_, _| ()); }
#[test] fn workflows_with_real_proofs() { let cf = config(System::Real); let r = registry(&cf); workflows(&Prover::new(&r, &cf, Default::default()), false, |_, _| ()); }
#[test] fn short_epochs_and_odd_epochs() { for p in [P.short(), Params::LARGE] { let cf = Config { p, ..config(System::StandIn) }; let r = registry(&cf); let pv = Prover::new(&r, &cf, Default::default()); let mut w = World::new(p, 3); let a = Account::new(&mut w.r, 1, 1);
    let pl = w.payment(&a, 1, [true, false]); for e in [K, K + 1] { let dr = Draw { x: e * p.e() + 7, ..w.draw(0, 0) }; let pl = Plan { items: pl.items.iter().map(|i| match *i { Item::Spend(s) => Item::Spend(Spend { dl: dr.x, ..s }), Item::Fee(f) => Item::Fee(FeeSlot { dl: dr.x, ..f }), x => x }).collect(), ..pl.clone() };
        assert!(is_version(&pv, &pv.pay(&pl, &[approve(&pv, &pl, &pl.all(), &[&a])], w.ready(&pv, &pl).as_ref(), &dr).unwrap(), &pl, &dr)); } } }
