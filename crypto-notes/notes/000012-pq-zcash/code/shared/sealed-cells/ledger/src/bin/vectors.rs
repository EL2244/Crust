//! vectors DESIGN N: for N seeds, one line of JSON with the seed, a payment between its accounts and the values derived on the way.
use kem::Kem;
use sc_ledger::{host::*, request::*, rules::*, scheme::*, setups, wire::by, world::*};
use std::sync::Arc;

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
fn run<K: Kem>(design: Design, n: u64) {
    let scheme: Arc<dyn Scheme> = if design.flat() { Arc::new(MlDsa) } else { Arc::new(values::signature::Scheme::Ap) };
    let s = Setup { scheme, ..setups::ideal(design, Form::Tower, 3) };
    for i in 0..n {
        let mut w = World::<K>::new(&s, 100 + i);
        let (a, b) = (w.person(), w.person());
        let za = w.enrol(&[a, b], 1 + i % 2, (i % 2) as u8).unwrap();
        w.fund(a, 1, &[1_000_000 + i]);
        w.ripen();
        w.sync(a);
        let d = w.people[a].host.accounts[0].ivk.numbered_div(i);
        let to = w.people[a].host.accounts[0].ivk.address(&d);
        let pay = Payment { to: to.clone(), v: 1000 + i, text: vec![b'x'; (13 * i % 512) as usize], record: true };
        let mut x = w.people[a].host.build(&w.chain, &Request { accounts: vec![1], pays: vec![pay.clone(); 1 + i as usize % 2], ..Default::default() }, None).unwrap();
        w.press(a, &mut x).unwrap();
        let (t, host) = (x.transaction(), &w.people[a].host);
        let (sub, facts, h) = (Host::<K>::subject(&w.chain, &x).unwrap(), w.facts(&t), x.plan.height());
        let mut o = vec![("design", format!("{design:?}")), ("seed", hex(&by(&w.people[a].device.leak()))), ("text", w.rules.version(1).unwrap().text.clone()),
            ("dk", hex(K::id())), ("single", hex(&host.accounts[0].account.za.encode(design))), ("shared", hex(&za.encode(design))),
            ("hk", hex(&by(&host.accounts[1].hk))), ("acc", hex(&by(&host.accounts[1].account.acc))), ("index", i.to_string()),
            ("address", hex(&to.encode())), ("value", pay.v.to_string()), ("memo", hex(&pay.text)), ("tx", hex(&t.encode())), ("ct", K::CT.to_string()),
            ("txid", hex(&by(&t.txid()))), ("root", hex(&by(&w.chain.root(h)))), ("authority", hex(&by(&facts.authority))),
            ("facts", hex(&base::bytes(&facts.values.concat()))), ("blocks", hex(&base::bytes(&PIN.map(|p| w.chain.hash(h - p).unwrap()).concat()))),
            ("m", hex(&base::bytes(&sub.m.concat()))), ("reply", hex(&base::bytes(&x.signed[0][0].1))), ("rk_seeds", hex(&base::bytes(&x.plan.rk_seeds.concat()))),
            ("lk_seeds", hex(&base::bytes(&x.plan.lk_seeds.concat()))), ("gates", hex(&base::bytes(&x.gate_seeds.concat())))];
        let spends: Vec<u64> = x.plan.own().flat_map(|c| c.2.clone()).flat_map(|s: Spend| [[s.v, 0, 0, 0], s.rho, s.rcm, s.bl, s.meta.words()].concat()).collect();
        o.push(("spends", hex(&base::bytes(&spends))));
        println!("{{{}}}", o.iter().map(|(k, v)| format!("\"{k}\": \"{v}\"")).collect::<Vec<_>>().join(", "));
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n = a[2].parse().unwrap();
    if a[1] == "standard" { run::<kem::Ks>(Design::Standard, n) } else { run::<kem::Mks>(Design::Sealed, n) }
}
