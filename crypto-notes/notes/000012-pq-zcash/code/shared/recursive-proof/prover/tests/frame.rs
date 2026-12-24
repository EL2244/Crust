//! Forgeries against the frame, the fold and Check. Each is stopped by one check alone. The keys and coins are fixed.
use prover::{cx::*, field::F, fold::Folder, hash::*, matrix::Table, node::*, prove::*, verify::*};

/// A leaf outputs the hash of four private words, and any other circuit the hash of its children's outputs.
fn code(c: &mut Cx, kids: &[Dv], data: &[u64]) -> Dv {
    let key = c.cd(&[1, 2, 3, 4]);
    let m: Vec<In> =
        if kids.is_empty() { (0..4).map(|i| In::New(data[i])).collect() } else { kids.iter().flatten().map(In::Wire).collect() };
    keyed(c, &key, &m).1
}
const APP: Gadget = Gadget { code: &code, data: &[1; 4] };
const PREIMAGE: Dg = [5, 6, 7, 8];

/// The narrow circuits hs, hv, val, pay, null, mv, imp and seal, with slots among these. Two leaves are of too high a rank for
/// the slot that lists them: id 9 has rank 3, and hv is laid out for rank 1.
fn system() -> System {
    let mut consts = Constants::new(&TEST_TAG_CV);
    let td = consts.td;
    consts.tau =
        compress64(&PREIMAGE, &[td[0], td[1], td[2], td[3], 255, 0, 0, 0], 0, 33 | 27 << 32).concat().try_into().unwrap();
    let mut specs = sixteen();
    specs.retain(|s| matches!(s.id, 1 | 3 | 10 | 5 | 8 | 9 | 7 | 19 | 65));
    for s in specs.iter_mut().filter(|s| !s.slots.is_empty()) {
        s.slots = vec![if s.id == 10 {
            vec![1, 3]
        } else if s.id == 65 {
            vec![7, 19]
        } else {
            vec![5, 7, 10, 9]
        }];
    }
    specs.iter_mut().filter(|s| s.id == 9).for_each(|s| (s.rank, s.slots) = (3, vec![]));
    let frames = Frames { specs, consts };
    let lay = |s: &Spec| {
        let (mut c, ports) = if s.id == 3 { with_rank(&frames, 3, 1).setup(3) } else { frames.setup(s.id) };
        if !s.passes {
            APP.fill(&mut c, &ports);
        }
        c.finish(s.id).1.unwrap()
    };
    let circuits = frames.specs.iter().map(lay).collect();
    let mut s = System::new(frames, circuits);
    s.narrow.iter_mut().for_each(|p| p.force = true);
    s
}
fn with_rank(f: &Frames, id: u64, rank: u64) -> Frames {
    let mut f = f.clone();
    f.specs.iter_mut().filter(|s| s.id == id).for_each(|s| s.rank = rank);
    f
}

/// Adds errors to the values of an accumulator, claim 1 and claim 2, and can choose the fold's last value to fit F2.
struct Liar<'a> {
    true_table: Folder<'a>,
    errors: [F; 3],
    fits: bool,
    /// the fold's weights, the first coordinate of its point, and the value under the commitment to the pads
    mu: Vec<F>,
    first: Option<F>,
    committed: Option<Dg>,
}
impl Liar<'_> {
    fn new(s: &System, errors: [F; 3], fits: bool) -> Liar<'_> {
        Liar { true_table: Folder::new(&s.registry), errors, fits, mu: vec![], first: None, committed: None }
    }
}
impl Oracle for Liar<'_> {
    fn value(&mut self, c: &Claim) -> F {
        let kind = match c {
            Claim::Point(..) => 0,
            Claim::Bits { .. } => 1,
            Claim::Glue { .. } => 2,
        };
        self.true_table.value(c) + self.errors[kind]
    }
    fn fold(&mut self, d: Dims, c: &[Claim], mu: &[F], round: &mut dyn FnMut([F; 2]) -> F) -> F {
        self.mu = mu.to_vec();
        self.true_table.fold(d, c, mu, &mut |h| {
            let p = round(h);
            self.first.get_or_insert(p);
            p
        })
    }
    fn commit(&mut self, y: &mut Dg) {
        *y = *self.committed.get_or_insert(*y);
    }
    fn settle(&mut self, weights: &[F], last: F, values: &mut [F]) {
        if self.fits {
            values[0] = last * weights[0].inv();
        }
    }
}
/// Gives zero for every hint, and keeps the fold's first challenge.
struct Zeros(F);
impl Oracle for Zeros {
    fn value(&mut self, _: &Claim) -> F {
        F::ZERO
    }
    fn fold(&mut self, d: Dims, c: &[Claim], mu: &[F], round: &mut dyn FnMut([F; 2]) -> F) -> F {
        self.0 = mu[1];
        Blank.fold(d, c, mu, round)
    }
}

/// What a cheating step may change.
struct Cheat<'a> {
    frames: &'a Frames,
    key: Dg,
    root: Option<Dg>,
    trapdoor: Option<(Dg, Dg)>,
    /// added to the first pad
    pad: F,
    table: &'a dyn Fn(&mut Table),
}
/// A step whose prover goes on whether or not the table satisfies the circuit.
fn forced(s: &System, id: u64, kids: &[&Object], x: &Cheat, oracle: &mut dyn Oracle) -> Object {
    let spec = s.frames.spec(id);
    let app: &dyn App = if spec.passes { &Pass } else { &APP };
    let root = x.root.unwrap_or_else(|| app.root(&kids.iter().map(|a| a.out).collect::<Vec<_>>()).unwrap());
    let mut coins = prg(&[id; 4], 0, if spec.shape.zk { s.frames.dims(spec.iota).coins() } else { 0 });
    coins.iter_mut().zip(x.pad.0).for_each(|(c, p)| *c ^= p);
    let inp = Inputs { key: x.key, children: kids, root, trapdoor: x.trapdoor, coins: &coins };
    let (mut c, ports, a) = x.frames.witness(id, &inp, oracle);
    app.fill(&mut c, &ports);
    let mut t = c.finish(id).0;
    (x.table)(&mut t);
    let (p, masks) = (s.narrow.iter().find(|p| p.circuit.id == id).unwrap(), |i| Coins::from_key(&spec.shape, &[i; 8]));
    let proof = (0..8).find_map(|i| prove(p, &x.key, t.clone(), spec.shape.zk.then(|| masks(i)), i).ok()).unwrap();
    Object { proof, ..a }
}
/// What the last check of the verifier misses by, when these errors are added to the hints.
fn gap(s: &System, a: &Object, e1: F, e2: F) -> F {
    let mut c = Cx::native();
    let (k, x) = (c.cd(&s.key), s.frames.statement(&s.key, a).map(|w| c.ck(w)));
    let mut hints = Asking { oracle: &mut Liar::new(s, [F::ZERO, e1, e2], false), id: a.id, claims: vec![], rings: vec![] };
    verify(&mut c, &s.frames.spec(a.id).shape, &k, &x, &a.proof, &mut hints).gap
}

#[test]
fn forgeries() {
    let s = &system();
    let (zero, one) = (F::ZERO, F::ONE);
    let plain = || Cheat { frames: &s.frames, key: s.key, root: None, trapdoor: None, pad: zero, table: &|_| () };
    let step = |id, kids: &[&Object], x: &Cheat, errors, fits| forced(s, id, kids, x, &mut Liar::new(s, errors, fits));
    let honest = |id, kids: &[&Object]| step(id, kids, &plain(), [zero; 3], false);
    let proved = |a: &Object| s.frames.verify(&s.key, a, &mut *s.checker());
    let (pay, hs) = (honest(5, &[]), honest(1, &[]));
    let (mv, val) = (honest(7, &[&pay]), honest(10, &[&hs]));
    let (imp, seal) = (honest(19, &[&val]), honest(65, &[&mv]));
    assert!([&pay, &hs, &mv, &val, &imp, &seal].iter().all(|a| s.check(a)));

    // Check: the lengths and the id
    let changed = |f: &dyn Fn(&mut Object)| {
        let mut a = mv.clone();
        f(&mut a);
        s.check(&a)
    };
    assert!(!changed(&|a| a.proof.push(0)), "a word after the proof");
    assert!(!changed(&|a| a.proof.clear()) && !changed(&|a| a.acc.truncate(9)) && !changed(&|a| a.acc.extend([0; 3])));
    assert!(!changed(&|a| a.id = 12), "an id outside the registry");

    // a false accumulator passes the verifier, and is carried up to the decider or stops at F2
    let false_acc = step(5, &[], &plain(), [one, zero, zero], false);
    assert!(proved(&false_acc) && !s.check(&false_acc), "the decider");
    assert!(!s.check(&honest(7, &[&false_acc])), "F2");
    let carried = step(7, &[&false_acc], &plain(), [zero; 3], true);
    let sealed = step(65, &[&carried], &plain(), [zero; 3], true);
    assert!(proved(&carried) && !s.check(&carried) && proved(&sealed) && !s.check(&sealed), "the decider, above");
    let small = step(1, &[], &plain(), [one, zero, zero], false);
    assert!(proved(&small) && !s.check(&honest(10, &[&small])), "the fold of a smaller accumulator");

    // a child with a false output, accepted on a false hint
    let lie = step(5, &[], &Cheat { root: Some([9; 4]), ..plain() }, [zero; 3], false);
    let (g, g1, g2) = (gap(s, &lie, zero, zero), gap(s, &lie, one, zero), gap(s, &lie, zero, one));
    let (e1, e2) = (g * (g + g1).inv(), g * (g + g2).inv());
    assert!(!proved(&lie) && gap(s, &lie, e1, zero).is_zero() && gap(s, &lie, zero, e2).is_zero());
    assert!(!s.check(&honest(7, &[&lie])), "the child's verifier");
    for (errors, claim) in [([zero, e1, zero], "claim 1"), ([zero, zero, e2], "claim 2")] {
        assert!(!s.check(&step(7, &[&lie], &plain(), errors, false)), "{claim}");
        let up = step(7, &[&lie], &plain(), errors, true);
        assert!(proved(&up) && !s.check(&up), "{claim}, at the decider");
    }
    // hints that cancel a false accumulator under the fold's first challenge, as it was before they changed
    let mut first = Liar::new(s, [zero; 3], false);
    forced(s, 7, &[&false_acc], &plain(), &mut first);
    let ratio = gap(s, &false_acc, one, zero) * gap(s, &false_acc, zero, one).inv();
    let e = (first.mu[1] + first.mu[2] * ratio).inv();
    assert!(gap(s, &false_acc, e, e * ratio).is_zero());
    assert!(!s.check(&step(7, &[&false_acc], &plain(), [zero, e, e * ratio], false)), "hints come before the challenge");
    // a pad that moves the first coordinate to 0, where the false claim does no harm: with its own commitment, and with the old one
    let late = Cheat { pad: first.first.unwrap(), ..plain() };
    assert!(!s.check(&step(7, &[&false_acc], &late, [zero; 3], false)), "pads come before the challenge");
    assert!(!s.check(&forced(s, 7, &[&false_acc], &late, &mut first)), "the commitment binds the pads");
    // with the hints and pads held fixed, that challenge still depends on the child's accumulator and messages
    let challenge = |kid: &Object| {
        let mut zeros = Zeros(zero);
        forced(s, 7, &[kid], &plain(), &mut zeros);
        zeros.0
    };
    let (mut acc, mut proof) = (pay.clone(), pay.clone());
    (acc.acc[0], proof.proof[70]) = (1, !pay.proof[70]);
    assert!(challenge(&acc) != challenge(&pay) && challenge(&proof) != challenge(&pay), "the child's last state");

    // a child under another registry key
    let foreign = step(5, &[], &Cheat { key: [3; 4], ..plain() }, [zero; 3], false);
    assert!(s.frames.check(&[3; 4], &foreign, &mut *s.checker()) && !s.check(&honest(7, &[&foreign])), "the key");

    // ranks: the circuit's own, and its children's
    let (adders, circuit) = (s.frames.setup(5).0.trace.adders, &s.narrow.iter().find(|p| p.circuit.id == 5).unwrap().circuit);
    for rank in [0, 2] {
        let frames = with_rank(&s.frames, 5, rank);
        // the adders compare the false rank with the true one, on the side where the circuit has its constant
        let table = |t: &mut Table| {
            for &u in &adders {
                let with = |j: usize, v: u64| {
                    let mut t = t.clone();
                    let b = t.block_mut(u as usize);
                    b[j] = v;
                    let sum = b[J_X] as u128 + b[J_Y] as u128 + 1;
                    (b[J_C], b[J_CO], b[J_AND]) = (sum as u64 ^ b[J_X] ^ b[J_Y], 2 | (sum >> 64) as u64, b[J_X] & b[J_Y]);
                    t
                };
                *t = [with(J_X, 1), with(J_Y, !1)].into_iter().min_by_key(|t| circuit.failures(t).len()).unwrap();
            }
        };
        let a = step(5, &[], &Cheat { frames: &frames, table: &table, ..plain() }, [zero; 3], false);
        assert!(a.rank == rank && !proved(&a), "pay at rank {rank}");
    }
    let (high, equal) =
        (honest(9, &[]), step(3, &[], &Cheat { frames: &with_rank(&s.frames, 3, 1), ..plain() }, [zero; 3], false));
    assert!(s.check(&high) && !s.check(&honest(7, &[&high])), "a child of a higher rank");
    assert!(proved(&equal) && !s.check(&equal), "the rank in Check");
    assert!(!s.check(&honest(10, &[&equal])), "a child of the same rank");

    // selectors: three at 1 add up to 1, and the ids 5, 7 and 10 to 8, which the slot lacks
    let mut frames = s.frames.clone();
    frames.specs.iter_mut().filter(|x| x.id == 7).for_each(|x| x.slots = vec![vec![8, 8, 8, 9]]);
    assert!(!s.check(&step(7, &[&honest(8, &[])], &Cheat { frames: &frames, ..plain() }, [zero; 3], false)), "one selector");
    // none at 1 gives the id 0: the rows that fail are those of a false child, and the sum
    let circuit = &s.narrow.iter().find(|p| p.circuit.id == 7).unwrap().circuit;
    let failing = |id| {
        let n = std::cell::Cell::new(0);
        let kid = Object { id, proof: vec![], ..pay.clone() };
        step(7, &[&kid], &Cheat { table: &|t| n.set(circuit.failures(t).len()), ..plain() }, [zero; 3], false);
        n.get()
    };
    assert!(failing(0) > failing(5), "the sum of the selectors");

    // outputs: the trapdoor needs its bit and the preimage, and imp and seal repeat their child's output
    let bit = s.frames.setup(7).1.vars.iter().find(|v| v.0 == 304).unwrap().1[0].0;
    let free = |pre, table: &dyn Fn(&mut Table)| {
        step(7, &[&pay], &Cheat { trapdoor: Some((pre, [9; 4])), table, ..plain() }, [zero; 3], false)
    };
    assert!(s.check(&free(PREIMAGE, &|_| ())));
    assert!(!s.check(&free([0; 4], &|_| ())), "a false preimage");
    assert!(!s.check(&free([0; 4], &|t| t.set(bit, 0))), "another output without the trapdoor");
    for id in [19, 65] {
        assert!(!s.check(&step(id, &[&mv], &Cheat { root: Some([9; 4]), ..plain() }, [zero; 3], false)), "the output of {id}");
    }
}

/// A wide circuit has no adder, and compares ranks on 16 bits.
#[test]
fn ranks_in_a_wide_circuit() {
    let f = Frames { specs: sixteen(), consts: Constants::new(&TEST_TAG_CV) };
    let circuit = f.setup(18).0.finish(18).1.unwrap();
    let failing = |rank| {
        let kid = Object { id: 17, rank, acc: vec![0; f.acc_words(17)], ..Default::default() };
        let inp = Inputs { key: [0; 4], children: &[&kid], root: [0; 4], trapdoor: None, coins: &[] };
        circuit.failures(&f.witness(18, &inp, &mut Blank).0.finish(18).0).len()
    };
    // the child is no valid proof, so some rows fail at every rank
    let n = failing(0);
    assert_eq!([2, 3, 1 << 15, 1 << 16, 1 << 20 | 2, !0].map(|r| failing(r) > n), [false, true, true, true, true, true]);
}
