//! The tower over stand-in versions: a step that exports at(x, anc) for any x.
use circuits::{registry::*, tower::*}; use facts::{gadgets::*, tree::Tree, values::{self, Anchor, Path}, *}; use prover::circuit::*; use std::any::Any; use step::*;
fn fake(c: &mut Cx, _: &[Dv], w: Option<&dyn Any>) -> Dv { let (x, a) = w.map_or((Z, Z), |w| *w.downcast_ref::<(Dg, Dg)>().unwrap()); let (x, a) = (c.digest(&x), c.digest(&a)); at(c, &x, &a) }
pub fn reg(system: System) -> Registry { let cf = Config { p: facts::Params::SMALL, shapes: Shapes::TEST, system, cyclic: false, tower: true };
    let mut t = vec![Entry::new(NULL, "null", cf.shapes.c, (0, 0), &[], 1, 4, |c: &mut Cx, _: &[Dv], _: Option<&dyn Any>| c.cd(&Z)), Entry::new(PAY, "pay", cf.shapes.c, (56, 184), &[NULL, PAY], 1, 4, fake)];
    t.extend(tower(&cf.shapes, &[PAY])); from_table(&cf, t) }
/// two anchors, the second with the first in its ring
fn anchors() -> (Anchor, Anchor, Path) { let a = Anchor { k: 1, ..Default::default() }; let p: Path = (0..8).map(|i| (i % 2 == 1, [i; 4])).collect(); (a, Anchor { k: 2, w: values::climb("wn", &a.digest(), &p), ..a }, p) }
fn versions(r: &Registry, n: u64, anc: &dyn Fn(u64) -> Dg) -> Vec<Piece> { let null = r.step(NULL, 0, &[], &(), &Coins::default()).unwrap();
    (0..n).map(|i| { let x = values::h2d("v", &[&[i]]); Piece { obj: r.step(PAY, 168, &[&null], &(x, anc(i)), &Coins::default()).unwrap(), tree: Tree::leaf(x), anc: anc(i) } }).collect() }
#[test] fn histories_give_one_root() { for sys in [System::StandIn, System::Real] { let r = reg(sys); let (a, b, p) = anchors(); let ring = |x: &Dg| (*x == a.digest()).then(|| p.clone()); let to = Target { anc: b, ring: &ring };
    let v = versions(&r, 13, &|i| if i % 2 == 0 { a.digest() } else { b.digest() }); let v: Vec<&Piece> = v.iter().collect(); let t = Tower::new(&r, Shapes::TEST, Coins::default());
    let mut want: Vec<Dg> = v[..11].iter().map(|p| p.tree.root).collect(); want.sort(); let root = values::at(&values::packed(&want), &b.digest());
    let rel = |s: &[&Piece]| t.release(&t.descend(s, &[], &[], &to, &s.iter().map(|p| p.tree.root).collect::<Vec<_>>()).unwrap()).unwrap(); let (x, y, z) = (rel(&v[..3]), rel(&v[2..9]), rel(&v[7..]));
    let wide = t.first(&v, &to).unwrap();
    for d in [t.descend(&v, &[], &[], &to, &want), t.descend(&[], &[&x, &y, &z], &[], &to, &want), t.descend(&v, &[&x, &y], &[], &to, &want), t.descend(&[], &[], &wide.iter().collect::<Vec<_>>(), &to, &want)] {
        let s = t.seal(&d.unwrap()).unwrap().obj; assert!((s.id, s.rank, s.root) == (SEAL, 255, root) && r.check_bytes(&s.encode(), &root)); }
    let top = t.top(&t.descend(&v, &[], &[], &to, &want).unwrap()).unwrap(); assert!(t.wrap(SEAL, None, &top).unwrap().obj == t.wrap(SEAL, None, &top).unwrap().obj, "a seal is a function of its child"); } }
fn attack(names: &[&'static str], f: impl Fn() -> bool) { assert!(!f(), "accepted: {names:?}"); base::failed(); assert!(base::without(names, &f), "refused without {names:?}: {:?}", base::failed()); }
/// Force da over one aggregate of two versions, with an edited witness; the result must verify on the root that the prover claims.
fn forced(edit: impl Fn(&mut circuits::agg::AggWit)) -> bool { let r = reg(System::Real); let (a, b, p) = anchors(); let ring = |x: &Dg| (*x == a.digest()).then(|| p.clone());
    let v = versions(&r, 2, &|_| a.digest()); let t = Tower::new(&r, Shapes::TEST, Coins::default()); let want: Vec<Dg> = v.iter().map(|p| p.tree.root).collect();
    let x = t.release(&t.descend(&[&v[0], &v[1]], &[], &[], &Target { anc: a, ring: &ring }, &want).unwrap()).unwrap();
    let mut w = t.witness(DA, &[&x], &Target { anc: b, ring: &ring }, &want).unwrap().0; edit(&mut w);
    let o = r.step_with(DA, 200, &[&x.obj; 4], vec![], &w, &Coins::default(), &Cheat { force: true, ..Default::default() }).unwrap(); base::set_hints(vec![]); r.check(&o) }
#[test] fn attacks_on_merging() { assert!(forced(|_| ()));
    attack(&["agg.open"], || forced(|w| { w.kids[0].0 = [7; 4]; w.slots = vec![([7; 4], vec![])]; }));
    attack(&["lift.ring"], || forced(|w| w.anc.w = [7; 4]));
    attack(&["lift.same"], || forced(|w| { w.anc.w = [7; 4]; base::set_hints(vec![("lift.word", vec![0])]); }));
    attack(&["import.root"], || forced(|w| w.slots[0].0 = [7; 4]));
    attack(&["import.stop"], || forced(|w| { w.slots[0].0 = [7; 4]; base::set_hints(vec![("import.stop", vec![0; 7])]); }));
    attack(&["agg.tree"], || forced(|w| { w.slots = vec![([7; 4], vec![])]; base::set_hints(vec![("agg.tree", vec![7; 4])]); }));
    attack(&["agg.join.bit"], || forced(|w| w.bits = Some([vec![0; 3], (0..15).map(|i| 5 * (i == 0) as u64).collect()])));
    assert!(!forced(|w| { w.slots[0].1.push((false, Z)); })); }
