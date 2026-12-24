//! routes DIR N: plans merges, cuts and wide merges of single bundles on N random sets of bundles. Proofs are taken as given,
//! and each step's witness is tested on the relations. Prints how many steps the routes take.
use circuits::host::{setting, Relations};
use ledger::bundle::{Body, Head};
use ledger::fixture::Fixture;
use ledger::stamp::{expected_id, root, statement, Host, Node, Prover, Stamp};
use ledger::witness::Witness;
use ledger::{cmp, Rng, W};
use prover::node::Frames;
use std::collections::BTreeMap;
use std::rc::Rc;

struct Ideal(Relations, Frames);
impl Prover for Ideal {
    type Object = (u64, W);
    fn step(&mut self, children: &[&(u64, W)], wit: &Witness) -> (u64, W) {
        let (s, outs) = (self.1.spec(wit.id as u64), children.iter().map(|c| c.1).collect::<Vec<_>>());
        assert!(s.slots.len() == children.len() && s.slots.iter().zip(children).all(|(ids, c)| ids.contains(&c.0)));
        assert!(if s.passes { outs[0] == wit.out } else { self.0.filling(wit).holds(&outs) }, "circuit {}", wit.id);
        (wit.id as u64, wit.out)
    }
    fn bytes(&self, _: &(u64, W)) -> Vec<u8> {
        vec![]
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (net, frames) = setting(&a[1]);
    let ids: Vec<u64> = frames.specs.iter().map(|s| s.id).collect();
    let h = &mut Host::new(&net, Ideal(Relations::load(&net, &a[1], &ids), frames));
    let (f, mut rng) = (Fixture::new(&net, 1, 0, 0), Rng::seeded(7));
    let body = |rng: &mut Rng| Body { head: Head { cells: vec![rng.word()], ..Default::default() }, ..Default::default() };
    let mut all: Vec<Body> = (0..4095).map(|_| body(&mut rng)).collect();
    all.sort_by(|x, y| cmp(&x.head.txid(&net), &y.head.txid(&net)));
    let mut steps: BTreeMap<&str, [usize; 3]> = BTreeMap::new();
    for _ in 0..a[2].parse().unwrap() {
        h.book = Default::default();
        // a random sublist of about n bundles, with a given proof
        let given = |h: &mut Host<Ideal>, rng: &mut Rng, n: u64| {
            let first = rng.below(4095) as usize;
            let bodies: Vec<Body> =
                all.iter().enumerate().filter(|b| b.0 == first || rng.below(4095) < n - 1).map(|b| b.1.clone()).collect();
            let (y, id, at) = (
                statement(&net, &mut h.book, &bodies).0,
                expected_id(bodies.len(), false),
                [f.anchor, f.later][rng.below(2) as usize],
            );
            Stamp { bodies, node: Node { id, y, anchor: at.word, object: Rc::new((id as u64, net.item(&y, &at.word))) } }
        };
        let size = |rng: &mut Rng| 1 + (rng.word()[0] % (1 << rng.below(13))).min(4094);
        let (n, m) = (size(&mut rng), size(&mut rng));
        let (s, t) = (given(h, &mut rng, n), given(h, &mut rng, m));
        h.steps.clear();
        let (name, r) = match rng.below(3) {
            0 => (
                if s.bodies.len() + t.bodies.len() <= 896 { "merge, up to 896 bundles" } else { "merge, more" },
                h.merge(&f, &f.later, &s, &t),
            ),
            1 => {
                let (keep, salt) = (size(&mut rng), rng.word()[0]);
                let kept =
                    |b: &Body| *b == s.bodies[salt as usize % s.bodies.len()] || (b.head.cells[0][0] ^ salt) % 4095 < keep - 1;
                (if s.bodies.len() <= 896 { "cut, up to 896 bundles" } else { "cut, more" }, h.cut(&f, &f.later, &s, kept))
            }
            _ => {
                let mut singles: Vec<_> = (0..n).map(|_| given(h, &mut rng, 1)).collect();
                singles.sort_by_key(|s| s.node.y);
                singles.dedup_by_key(|s| s.node.y);
                ("wide, single bundles", h.merge_wide(&f, &f.later, &singles.iter().collect::<Vec<_>>()))
            }
        };
        let r = r.unwrap_or_else(|| {
            panic!("no route: {name}, {} and {} bundles, after {:?}", s.bodies.len(), t.bodies.len(), h.steps)
        });
        let words: Vec<_> = r.bodies.iter().map(|b| b.words(&net)).collect();
        assert!(*r.node.object == (expected_id(words.len(), false) as u64, root(&net, &words, &f.later.word).unwrap()));
        let e = steps.entry(name).or_insert([0, usize::MAX, 0]);
        *e = [e[0] + 1, e[1].min(h.steps.len()), e[2].max(h.steps.len())];
    }
    steps.iter().for_each(|(n, e)| println!("{n}: {} routes, of {} to {} steps", e[0], e[1], e[2]));
}
