//! release DIR: writes the values that start-up compares with, for every configuration on real proofs.
use prover::{circuit::*, field::F, prove::*};
use step::{Cheat, Coins, Object, Registry};
use tower::{apps::Choices, Kind::{Dr, Seal, Top}};
use sc_ledger::{backend::*, chain::lanes, host::Request, proofs::Kind, setups, start::*, world::*};

/// Seals whose proofs verify: one over a proof of an empty circuit in the place of top, so that the first value is false,
/// and, with a region, one whose second value takes up a false claim.
fn refused(p: &mut Backend, x: &Release) -> Vec<(base::Dg, Vec<u8>)> {
    let (l, none) = (p.layout.clone(), Choices::default());
    let [v, a] = [0, 1].map(|i| p.decode(x.objects[i].0, &x.objects[i].1, &x.objects[i].2).unwrap());
    let r = &mut p.r;
    let go = |r: &Registry, k, kids: &[&Object], ch: Cheat| {
        r.step_with(l.id(k), r.least_rank(l.id(k), kids), kids, vec![], &none, &Coins::default(), &Cheat { force: true, ..ch }).unwrap()
    };
    let mut top = go(r, Top, &[&go(r, Dr, &[&v, &a, &v, &a], Cheat::default())], Cheat::default());
    let mut out = vec![];
    if r.format[top.id].unwrap().n2 > 0 {
        let solve = |value| Cheat { value, solve: true, ..Default::default() };
        let d = go(r, Dr, &[&v, &a, &v, &a], solve(F::ONE));
        out.push(go(r, Seal, &[&go(r, Top, &[&d], solve(F::ZERO))], solve(F::ZERO)));
    }
    let shape = r.entry(top.id).shape.clone();
    let (mut empty, mut c) = (Circuit::empty(&shape), Cx::new(Mode::Witness, &shape));
    (empty.kdf, empty.vk) = (r.p.kdf, r.reg);
    for (i, w) in r.statement(&top).into_iter().chain([top.id as u64, top.rank, 0]).enumerate() { let w = c.ck(w); c.public(1 + i, &w); }
    top.proof = prove_dbg(&empty, &r.reg, c.finish().0, &[1; 4], false, &mut Dbg::default()).unwrap();
    let kept = r.c[top.id].replace(empty);
    out.push(go(r, Seal, &[&top], Cheat::default()));
    r.c[top.id] = kept;
    out.iter().map(|o| (o.root, o.encode())).collect()
}
fn make(name: &str, branch: u32) -> Release {
    let mut s = setups::untested(name, 4, branch);
    let mut x = Release { reg: s.proofs.r.reg, kd: known_key(&s), ..Default::default() };
    if name.starts_with("variant") { return x; }
    let mut w = World::<kem::Toy>::new(&s, 1);
    let a = w.person();
    w.fund(a, 0, &[500_000; 2]);
    w.empty(30);
    w.sync(a);
    let r = Request { accounts: vec![0], pays: vec![w.payment(MINER, 0, 600_000)], ..Default::default() };
    let b = w.pay(a, &r, &[a]).unwrap();
    let f = w.facts(&b.tx);
    x.objects = vec![(Kind::Value, f.values[0], b.objects[0].clone()), (Kind::Authority, f.authority, b.objects[1].clone())];
    match &s.proofs.sealer {
        Sealer::Tower => x.objects.push((Kind::Seal, sc_ledger::chain::seal_root(&[f]), w.seal(&[&b]).unwrap())),
        Sealer::Lists(l) => {
            let (v, au) = lanes(&[f]);
            (x.head, x.lists, x.seal) = (l.head(), [v[0], au[0]], w.seal(&[&b]).unwrap());
        }
        Sealer::Logged(..) => {}
    }
    drop(w);
    if let Sealer::Tower = s.proofs.sealer { x.refused = refused(std::sync::Arc::get_mut(&mut s.proofs).unwrap(), &x); }
    x
}
fn main() {
    let dir = std::env::args().nth(1).unwrap();
    let write = |name: &str, b: Vec<u8>| std::fs::write(format!("{dir}/{name}"), b).unwrap();
    for name in ["sealed", "sealed19", "standard-0", "standard-T", "variant4-T", "variant8-T", "variant16-T"] { write(name, make(name, BRANCH).proofs()); }
    for branch in [BRANCH, BRANCH + 1] { write(&format!("standard-1.{branch:x}"), make("standard-1", branch).one_layer()); }
}
