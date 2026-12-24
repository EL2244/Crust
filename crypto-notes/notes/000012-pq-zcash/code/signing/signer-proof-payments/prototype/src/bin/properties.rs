//! properties DIR: tests of (Z), (C) and (D) on the link and the merger, of what idle slots hold, of the host's rule for
//! repeats, of the device's refusals, and of the validators' own tests.
use key_proof::joint::variable;
use ledger::stamp::{NoLifts, Prover};
use ledger::witness::{self as wt, Book, Witness};
use ledger::{Rng, Z};
use prover::matrix::Circuit;
use prover::node::{Object, Strings};
use signer_proof::{
    device::Request, host::*, ideal::Ideal, merge::Merged, registry::*, statement::*, validator::*, witness::*, world::*, Setting,
};

/// Keeps each step's witness and children.
struct Keeping<'a>(Real<'a>, Vec<(Witness, Vec<Object>)>);
impl Prover for Keeping<'_> {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        self.1.push((wit.clone(), children.iter().map(|&c| c.clone()).collect()));
        self.0.step(children, wit)
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}

fn main() {
    let (dir, s, rng) = (&std::env::args().nth(1).expect("usage: properties DIR"), &Setting::test(), &mut Rng::seeded(5));
    for spec in fifteen().iter().filter(|x| x.shape.zk) {
        let (c, mut read) = (Circuit::load(&spec.shape, &format!("{dir}/c.{}", spec.id)).unwrap(), 0);
        (0..32).for_each(|m| c.entries(m, |_, col, _| read += ((col as usize) < 256 * spec.shape.zb()) as usize));
        println!("(Z) {}: entries in the mask zone {read}", spec.name);
    }

    // one payment of each kind
    let mut sys = system(s, dir);
    let h = &mut Host::new(s, Keeping(Real(&mut sys), vec![]));
    let single = |seed, kind| Wallet::single(s, seed, kind);
    let mut w = [
        single(1, Kind::Single { wary: false }),
        single(2, Kind::Single { wary: true }),
        single(3, Kind::HostKey),
        Wallet::shared(s, 4, 6, 7),
    ];
    let chain = genesis(s, rng, &mut w.iter_mut().collect::<Vec<_>>(), 4);
    let mut paid = vec![];
    for w in &mut w {
        let mut file = w.plan(s, rng, Z, 2, 60);
        let replies: Vec<_> = (0..w.account.policy.t as usize).map(|i| w.approve(s, rng, &mut file, i)).collect();
        paid.push((h.pay(&chain, &mut file, 2, 3, &replies).unwrap(), file, replies));
    }
    let (a, pool) = (chain.anchors[2], paid.iter().map(|x| &x.0).collect::<Vec<_>>());
    let list = h.gather(&chain, &a, &pool).unwrap();
    h.ride(&chain, &a, &list, &pool[1].rider).unwrap();
    let steps: Vec<_> = h.steps.prover.1.drain(..).filter(|x| x.0.id == LINK_ID || x.0.id == MERGER).collect();

    // an idle slot holds the filler, and an idle seat of the link holds zeros
    let filler = s.merger(&mut Book::default(), &[], &h.filler).unwrap().0;
    let proof =
        |w: &Witness, g| (0..98).chain(200..400).flat_map(|j| w.sigs[0][variable(g, j, 0)..][..256].to_vec()).collect::<Vec<_>>();
    for (w, _) in &steps {
        let idle: Vec<usize> = (0..w.part("list").b.len() / 2).filter(|i| !w.part("list").b[1 + 2 * i]).collect();
        let seat = |i: usize| (6 * At::seat(i)..6 * At::seat(i + 1)).all(|v| w.part("app").limb(v) == 0);
        let ok = idle.iter().all(|&i| proof(w, i) == proof(&filler, 0) && (w.id == MERGER || seat(i)));
        println!("idle slots of circuit {}: {idle:?}, all hold the filler {ok}", w.id);
    }

    // (D), and (C) on honest witnesses and on witnesses with one changed value
    let (mut ideal, real) = (Ideal::new(s, dir), &mut h.steps.prover.0);
    let (mut same, mut differ) = (0, 0);
    for (w, kids) in &steps {
        let kids: Vec<&Object> = kids.iter().collect();
        let mut run = |seed| {
            real.0.strings = Some(Strings { hw: [seed; 4], ..Default::default() });
            real.step(&kids, w)
        };
        let (x, y, z) = (run(1), run(1), run(2));
        same += (x == y && !x.proof.is_empty()) as usize;
        differ += (x.proof[..4] != z.proof[..4]) as usize;
    }
    real.0.strings = None;
    println!("(D) steps {}: equal seeds give equal objects {same}, other seeds give other roots {differ}", steps.len());
    let mut count = [[0; 2]; 2];
    for i in 0..400 {
        let (mut w, kids) = steps[i % steps.len()].clone();
        if i % 2 == 0 {
            let v: Vec<usize> = (0..w.sigs[0].len()).filter(|&v| w.sigs[0][v] != 0).collect();
            w.sigs[0][v[rng.below(v.len() as u64) as usize]] ^= 1 << rng.below(64);
        } else {
            let v = &mut w.parts.last_mut().unwrap().1;
            let j = rng.below(v.w.len().min(v.b.len()).min(At::leaf(2)) as u64) as usize;
            match rng.below(3) {
                0 => v.b[j] ^= true,
                1 if !v.n.is_empty() => v.n(j % v.n.len(), rng.below(4)),
                _ => v.w[j][j % 4] ^= 1,
            }
        }
        let valid = |o: &Object| signer_proof::ideal::Object { id: o.id as usize, out: o.out, failed: vec![] };
        let holds = ideal.step(&kids.iter().map(valid).collect::<Vec<_>>().iter().collect::<Vec<_>>(), &w).failed.is_empty();
        let kids: Vec<&Object> = kids.iter().collect();
        let o = if holds { real.step(&kids, &w) } else { real.forced(&kids, &w) };
        count[holds as usize][real.check(w.id, &w.out, &o.bytes()) as usize] += 1;
    }
    println!(
        "(C) one value changed, 400 witnesses: relation holds {}, of which proved {}",
        count[1][0] + count[1][1],
        count[1][1]
    );
    println!("    relation fails {}, of which the forced proof is refused {}", count[0][0] + count[0][1], count[0][0]);

    // repeats: the blinded key is fixed, and a dummy repeats exactly when what it reads repeats
    for ((_, file, replies), w) in paid.iter().zip(&w).skip(1) {
        let (mut again, code) = (file.clone(), h.code);
        let dummy = |f: &File, code, r: &[(usize, KeyProof)]| f.dummy(s, code, &borrowed(r)).unwrap();
        let fresh: Vec<_> = replies.iter().map(|r| w.approve(s, rng, &mut again, r.0)).collect();
        let (x, y, z) = (dummy(file, code, replies), dummy(&again, code, &fresh), dummy(file, Z, replies));
        let fixed = [&y, &z].iter().all(|k| k.u == x.u);
        println!(
            "{:?}: dummy repeats on the same replies {}, after new requests {}, under other code {}; one blinded key {fixed}",
            w.kind,
            x == *file.saved.as_ref().unwrap(),
            x == y,
            x == z
        );
    }

    // the device
    let (file, alice) = (&mut paid[0].1.clone(), &w[0]);
    let rq = file.request(s, 0, rng.word());
    let ask = |rq: &Request, acct, noise| alice.devices[0].approve(s, alice.label, acct, rq, noise).map(|k| k.u == file.u(s));
    let mut moved = rq.clone();
    moved.plan.groups[0].pos[1].beta = Z;
    let own = shielding(s, rng, Z, (Z, [5; 4], 500), 60).request(s, 0, Z);
    println!(
        "device: honest {:?}, other format {:?}, no noise {:?}",
        ask(&rq, &alice.account, [1; 4]),
        ask(&Request { format: Z, ..rq.clone() }, &alice.account, [1; 4]),
        ask(&rq, &alice.account, Z)
    );
    println!(
        "device: false opening {:?}, other account {:?}, one-plan {:?}",
        ask(&moved, &alice.account, [1; 4]),
        ask(&rq, &w[1].account, [1; 4]),
        ask(&own, &alice.account, [1; 4])
    );

    // validators
    let pool: Vec<_> = paid.iter().map(|x| &x.0).collect();
    let (v, other, p) = (pool[0], pool[1], &h.steps.prover.0);
    let (object, body) = (v.node.object.bytes(), &v.payment.body);
    let ride = |name: &str, object: &[u8], extra: &[u8], anchor| {
        println!("validator, {name}: {}", admit(s, p, body, anchor, &[object, extra].concat()))
    };
    ride("riding payment", &object, &v.extra(), &a.word);
    ride("another payment's key and key proof", &object, &other.extra(), &a.word);
    ride("another payment's key proof", &object, &[&v.extra()[..32], &other.rider.bytes].concat(), &a.word);
    ride("no key proof", &object, &v.extra()[..32], &a.word);
    ride("another anchor", &object, &v.extra(), &chain.anchors[3].word);
    let bodies = |m: &Merged<Object>| m.payments.iter().map(|x| x.body.clone()).collect::<Vec<_>>();
    let merged = |h: &Host<Keeping>, name: &str, m: &Merged<Object>, block| {
        let p = &h.steps.prover.0;
        println!("validator, {name}: {}", accept(s, p, &bodies(m), &a.word, block, &merged_evidence(p, m)))
    };
    merged(h, "list", &list, false);
    merged(h, "list in a block without the block proof", &list, true);
    let mut swapped = list.clone();
    swapped.payments[0].u = list.payments[1].u;
    merged(h, "list with another blinded key", &swapped, false);
    // a list of the payment's word alone, without pi
    let y = v.node.y;
    let bare =
        Merged { node: h.steps.mv(&NoLifts, &a, &v.node, [&[], &[], &[y]], &[y]).unwrap(), payments: vec![v.payment.clone()] };
    merged(h, "list whose key proof was not merged", &bare, false);
    // the right root from the wrong circuit: mg passes its first object on
    let kid = h.steps.kid(&NoLifts, &list.node, &a).unwrap();
    let (wit, y) = wt::mg(&s.net, &mut h.steps.book, &a, [&kid, &kid], false);
    let passed = h.steps.step(&[&list.node.object, &list.node.object], &wit, y, a.word);
    let valid = h.steps.prover.0.check(6, &wit.out, &passed.object.bytes());
    merged(
        h,
        &format!("list from mg (a valid object of mg: {valid})"),
        &Merged { node: passed, payments: list.payments.clone() },
        false,
    );
    // rule (O): one payment twice in a list
    let one = h.gather(&chain, &a, &[v]).unwrap();
    let twice = s.list(&mut h.steps.book, &one.payments).repeat(2);
    let node = h.steps.mv(&NoLifts, &a, &one.node, [&[], &[], &twice], &twice).unwrap();
    let valid = h.steps.prover.0.check(7, &s.net.item(&node.y, &a.word), &node.object.bytes());
    merged(
        h,
        &format!("one payment twice (a valid object of mv: {valid})"),
        &Merged { node, payments: vec![v.payment.clone(); 2] },
        false,
    );
}
