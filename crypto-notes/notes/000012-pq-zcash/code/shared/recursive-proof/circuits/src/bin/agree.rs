//! agree DIR NODE: puts honest, altered and forced objects to this program's Check and to Lean's, and compares the verdicts.
use circuits::host::{setting, System};
use circuits::lean::Node;
use ledger::fixture::Fixture;
use ledger::stamp::{Host, Prover, Stamp};
use ledger::witness::Witness;
use ledger::{wire, Rng, W, Z};
use prover::node::Object;
use std::cell::RefCell;

/// Spoils the witness of the step with the given number, and forces that step and all later ones.
struct Cheat<'a> {
    system: &'a RefCell<System>,
    step: usize,
    spoil: Option<(usize, fn(&mut Witness))>,
}
impl Prover for Cheat<'_> {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        self.step += 1;
        match self.spoil {
            Some((n, f)) if n < self.step => {
                let mut wit = wit.clone();
                if n + 1 == self.step {
                    f(&mut wit);
                }
                self.system.borrow_mut().forced(children, &wit)
            }
            _ => self.system.borrow().step(children, wit).unwrap(),
        }
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}
fn part<'a>(w: &'a mut Witness, name: &str) -> &'a mut ledger::witness::Vars {
    &mut w.parts.iter_mut().find(|p| p.0 == name).unwrap().1
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (net, frames) = setting(&a[1]);
    let system = RefCell::new(System::load(&net, &a[1], frames));
    let mut lean = Node::start(&a[2], &a[1]);
    println!("Lean: {}", lean.greeting);
    let mut f = Fixture::new(&net, 3, 2, 100);
    let (payments, mut rng) = (f.payments(&net), Rng::seeded(5));
    let h = &mut Host::new(&net, Cheat { system: &system, step: 0, spoil: None });
    // pay, rl, pay, rl, mg, mv, seal; gives the lone, merged and sealed stamps
    let run = |h: &mut Host<Cheat>| -> [Stamp<Object>; 3] {
        h.prover.step = 0;
        let mut pay = |p| {
            let v = f.before(h, p);
            f.after(h, p, &v)
        };
        let (s, t) = (pay(&payments[0]), pay(&payments[1]));
        let m = h.merge(&f, &f.later, &s, &t).unwrap();
        [s, m.clone(), h.seal(&m)]
    };
    let mut ask = |what: &str, cases: Vec<(bool, W, Vec<Vec<W>>, Vec<u8>)>| {
        let verdicts: Vec<_> = cases
            .iter()
            .map(|(b, a, ws, e)| (system.borrow().check_words(&net, ws, a, *b, e), lean.check(*b, &wire::statement(a, ws), e)))
            .collect();
        let count = |f: fn(&&(bool, bool)) -> bool| verdicts.iter().filter(f).count();
        println!(
            "{what}: {} requests, {} accepted by both, {} refused by both",
            cases.len(),
            count(|v| v.0 && v.1),
            count(|v| !v.0 && !v.1)
        );
    };
    let case = |s: &Stamp<Object>| {
        (s.node.id == 65, s.node.anchor, s.bodies.iter().map(|b| b.words(&net)).collect::<Vec<_>>(), s.node.object.bytes())
    };
    let [lone, merged, sealed] = run(h);
    let honest = [
        h.seal(&lone),
        h.cut(&f, &f.later, &lone, |_| true).unwrap(),
        h.cut(&f, &f.later, &merged, |b| *b == merged.bodies[1]).unwrap(),
        lone,
        merged,
        sealed,
    ]
    .map(|s| case(&s));
    ask("honest", honest.to_vec());
    let mut flips = vec![];
    for c in honest[3..].iter().cycle().take(90) {
        let mut c = c.clone();
        let i = rng.below(8 * c.3.len() as u64) as usize;
        c.3[i / 8] ^= 1 << (i % 8);
        flips.push(c);
    }
    ask("one bit of the object changed", flips);
    let changes: [fn(&mut (bool, W, Vec<Vec<W>>, Vec<u8>)); 9] = [
        |c| c.0 = !c.0,
        |c| c.1[0] ^= 1,
        |c| c.1 = Z,
        |c| c.2[0][0][0] ^= 1,
        |c| c.2[0].swap(0, 1),
        |c| c.2.push(c.2[0].clone()),
        |c| c.2[0].truncate(1),
        |c| c.3.truncate(c.3.len() - 8),
        |c| c.3.extend([0; 8]),
    ];
    let mut changed = vec![];
    for (c, f) in honest[3..].iter().flat_map(|c| changes.iter().map(move |f| (c, f))) {
        changed.push(c.clone());
        f(changed.last_mut().unwrap());
    }
    for c in &honest[4..] {
        changed
            .extend([(c.0, c.1, c.2[1..].to_vec(), c.3.clone()), (c.0, c.1, c.2.iter().rev().cloned().collect(), c.3.clone())]);
    }
    ask("statement, form or length changed", changed);
    // The control forces every step on a true witness.
    h.prover.spoil = Some((0, |_| ()));
    ask("forced, on true witnesses", run(h).iter().map(case).collect());
    let spoils: [(&str, usize, fn(&mut Witness)); 8] = [
        ("a spent note's value raised", 0, |w| part(w, "file").n[5] += 1),
        ("a spent note's path changed", 0, |w| part(w, "file").w[30][0] ^= 1),
        ("history not picked", 0, |w| *part(w, "file").b.iter_mut().rev().nth(31).unwrap() = false),
        ("a history proof for fewer epochs", 0, |w| drop(w.inner.as_mut().unwrap().reads[0].pop())),
        ("a signature's word changed", 1, |w| w.sigs[0][100] ^= 1),
        ("the signature check left idle", 1, |w| part(w, "app").b[63] = false),
        ("a lift's path changed", 4, |w| part(w, "app").w[8][0] ^= 1),
        ("a pick changed", 5, |w| part(w, "app").w[56][0] ^= 1),
    ];
    for (name, step, f) in spoils {
        h.prover.spoil = Some((step, f));
        ask(&format!("forced, {name}"), run(h).iter().skip((step > 1) as usize).map(case).collect());
    }
}
