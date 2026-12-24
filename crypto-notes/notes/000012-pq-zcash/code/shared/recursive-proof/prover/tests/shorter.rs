//! The narrow shapes with shorter proofs: lengths, the compact form, false witnesses, and the verifier in a circuit.
use prover::cx::{Cx, Fv, In, Mode};
use prover::fold::Folder;
use prover::node::{self, Constants, Frames, Gadget, Inputs, Object, Pass, Spec, Strings, System};
use prover::{block::*, codec, field::*, matrix::*, prove::*, shape::Shape, shorter, verify::*};

/// A chain of calls through all blocks, with products and sums of products on their outputs.
fn sample(sh: &Shape) -> (Circuit, Table) {
    let build = |mode| {
        let mut c = Cx::new(mode, sh);
        let (mut d, mut e) = (c.digest(&[1, 2, 3, 4]), c.elem(F::Y));
        for u in sh.zb() + 1..sh.cap() {
            let k = d.clone();
            d = keyed(&mut c, &k, &[In::New(u as u64), In::Wire(&k[0])]).1;
            let x = Fv::pack(&d);
            e = if u % 2 == 0 { c.mul(&e, &x) } else { c.dot([(&e, &x), (&x, &x)], &e) };
        }
        (0..4).for_each(|i| c.public(1 + i, &d[i]));
        c.finish(5)
    };
    (build(Mode::Setup).1.unwrap(), build(Mode::Witness).0)
}
/// Hints by the definitions.
struct Plain<'a>(&'a Circuit);
impl Hints for Plain<'_> {
    fn bits(&mut self, _: bool, rows: &[F], z: F, alpha: F, ell: &[F], s: &[F]) -> F {
        let (n, e) = (left_mul([alpha, alpha * alpha, F::ONE], &lagrange(z, 6), &eq_table(rows, F::ONE)), eq_table(ell, F::ONE));
        (0..1 << 14).fold(F::ZERO, |t, i| t + n[i] * s[i >> 8] * e[i & 255])
    }
    fn glue(&mut self, coef: &[F], rows: &[F], cols: &[F]) -> F {
        let (er, ec, mut t) = (eq_table(rows, F::ONE), eq_table(cols, F::ONE), F::ZERO);
        (0..NS).for_each(|s| self.0.entries(s, |r, c, v| t += coef[s] * er[r] * *v * ec[c as usize]));
        t
    }
}
/// The shapes in the code are those of the files, and decoded proofs have the lengths that wire.py computes.
#[test]
fn shapes() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../short-proofs");
    let read = |f: &str| {
        ["proof-codecs-split-merge", "folded-row-per-level"]
            .map(|d| std::fs::read_to_string(format!("{dir}/{d}/{f}")).unwrap())
            .concat()
    };
    let (shapes, wire) = (read("shapes.txt"), read("wire.out"));
    for (_, _, text) in shorter::SHAPES {
        for (i, s) in text.iter().enumerate().filter(|s| !s.1.is_empty()) {
            let name = shapes.lines().find(|l| l.contains(&format!(" {s}"))).expect(s).split(' ').next().unwrap();
            let (sh, cap) = Shape::parse(s, 1, i == 4);
            assert_eq!(Shape::from_words(&sh.words_hashed()), sh);
            if sh.wide() {
                continue;
            }
            let ((c, t), key) = (sample(&sh), [7, 8, 9, 10]);
            let (mut pr, x) = (Prover::new(c), t.statement(&sh));
            let coins = || (sh.zk || sh.salted).then(|| Coins::from_key(&sh, &[3; 8]));
            let accepts = |pr: &Prover, p: &[u64]| {
                let mut c = Cx::native();
                let (k, x) = (c.cd(&key), x.map(|w| c.ck(w)));
                verify(&mut c, &sh, &k, &x, p, &mut Plain(&pr.circuit));
                c.ok
            };
            let p = prove(&pr, &key, t.clone(), coins(), 0).unwrap();
            assert!(accepts(&pr, &p), "{name}");
            if cap.is_some() {
                assert!(wire.contains(&format!("{name} long {} ", 8 * p.len() + 1320)), "{name}");
                let w = codec::encode(&sh, &key, &x, &p).unwrap();
                assert_eq!(codec::decode(&sh, &key, &x, &w, &mut Plain(&pr.circuit)), Some((p, w.len())));
            }
            // a table that fails a product, a copy or a control bit, from a prover that does not look
            pr.force = true;
            for j in [182, 177, 167] {
                let mut u = t.clone();
                u.block_mut(300)[j] ^= 1 << 60;
                assert!(prove(&pr, &key, u, coins(), 0).map_or(true, |p| !accepts(&pr, &p)), "{name}, word {j}");
            }
        }
    }
}

/// On small trees, where positions repeat: a change in any word of the compact form is refused.
#[test]
fn one_encoding() {
    for s in [
        "9,26,1,0,0,1,72,5,6,20,9,6,3,30,9/4,100,3,1~80,20^256%3584,8",
        "9,51,1,1,8,1,40,6,6,20,2,5,3,32,2~40,16!2,1^256%1024,6,2",
        "9,51,1,1,8,1,32,6,6,20,2,5,3,32,2/5,60,2~40,16!2,1^256",
        "9,50,1,0,0,1,60,6,6,20,9,4,4,40,9~40,10^256",
    ] {
        let (sh, key) = (Shape::parse(s, 1, false).0, [7, 8, 9, 10]);
        let (c, t) = sample(&sh);
        let (pr, x) = (Prover::new(c), t.statement(&sh));
        let p = prove(&pr, &key, t.clone(), sh.zk.then(|| Coins::from_key(&sh, &[3; 8])), 0).unwrap();
        // in a single tree the positions do not depend on the grinding bits, so a prover can leave them out
        for l in (0..2).filter(|_| !sh.zk) {
            let mut lazy = Prover::new(pr.circuit.clone());
            lazy.circuit.sh.lv[l].g = 0;
            let w = codec::encode(&sh, &key, &x, &prove(&lazy, &key, t.clone(), None, 0).unwrap()).unwrap();
            assert_eq!(codec::decode(&sh, &key, &x, &w, &mut Plain(&pr.circuit)), None, "{s}: level {l}");
        }
        let mut w = codec::encode(&sh, &key, &x, &p).unwrap();
        assert_eq!(codec::decode(&sh, &key, &x, &w, &mut Plain(&pr.circuit)), Some((p, w.len())));
        for i in 0..w.len() {
            w[i] ^= 1 << (i % 64);
            assert_eq!(codec::decode(&sh, &key, &x, &w, &mut Plain(&pr.circuit)), None, "{s}: word {i}");
            w[i] ^= 1 << (i % 64);
        }
    }
}

fn code(c: &mut Cx, kids: &[prover::cx::Dv], data: &[u64]) -> prover::cx::Dv {
    let key = c.cd(&[1, 2, 3, 4]);
    let m: Vec<In> =
        if kids.is_empty() { (0..4).map(|i| In::New(data[i])).collect() } else { kids.iter().flatten().map(In::Wire).collect() };
    keyed(c, &key, &m).1
}
/// Claims a false value for the accumulator of a circuit without children.
struct False;
impl node::Oracle for False {
    fn value(&mut self, _: &node::Claim) -> F {
        F::Y
    }
    fn fold(&mut self, _: node::Dims, _: &[node::Claim], _: &[F], _: &mut dyn FnMut([F; 2]) -> F) -> F {
        unreachable!()
    }
}
/// With small applications: the constraints of a parent hold on a true child, and fail when a word of the child is changed.
#[test]
fn constraints_refuse_changed_children() {
    for name in shorter::SHAPES.map(|s| s.0) {
        let specs: Vec<Spec> = shorter::system(name).specs.into_iter().filter(|s| !(16..20).contains(&s.id)).collect();
        let narrow =
            |s: Spec| Spec { slots: s.slots.iter().map(|l| l.iter().copied().filter(|&i| i != 19).collect()).collect(), ..s };
        let frames = Frames { specs: specs.into_iter().map(narrow).collect(), consts: Constants::new(&node::TEST_TAG_CV) };
        let lay = |s: &Spec| {
            let (mut c, ports) = frames.setup(s.id);
            if !s.passes {
                node::App::fill(&Gadget { code: &code, data: &[0; 4] }, &mut c, &ports);
            }
            c.finish(s.id).1.unwrap()
        };
        let circuits: Vec<Circuit> = frames.specs.iter().map(lay).collect();
        let sys = System::new(frames.clone(), circuits.clone());
        let (strings, app) = (Strings::new(&[1; 4], None, [2; 4]), Gadget { code: &code, data: &[1; 4] });
        let a = sys.step(5, &[], &app, &strings).unwrap();
        // a masked proof that is made again takes the least nonces, and so does not show its attempt
        let tries = std::cell::Cell::new(0);
        let again = frames.step_until(&sys, 5, &[], &app, &strings, None, &|_| tries.replace(1) == 1).unwrap();
        assert!(again.proof.iter().all(|w| w >> 40 != 1));
        // the padding is zero and has one length
        let (cap, oracle) = (130_001, &mut Folder::values(&sys.registry));
        let mut b = frames.encode(&sys.key, &a, cap).unwrap();
        assert_eq!(frames.check_bytes(&sys.key, 5, &a.out, &b, cap, oracle).as_ref(), Some(&a));
        assert_eq!(frames.check_bytes(&sys.key, 5, &a.out, &b[..cap - 1], cap, oracle), None);
        b[cap - 1] = 1;
        assert_eq!(frames.check_bytes(&sys.key, 5, &a.out, &b, cap, oracle), None);
        // a valid proof under a false accumulator is refused
        let (mut c, ports, mut x) =
            frames.witness(5, &Inputs { key: sys.key, children: &[], root: a.out, trapdoor: None, coins: &[] }, &mut False);
        node::App::fill(&app, &mut c, &ports);
        x.proof = node::Provers::prove(&sys, 5, c.finish(5).0, Some(Coins::from_key(&frames.spec(5).shape, &[4; 8])), 0).unwrap();
        assert!(frames.verify(&sys.key, &x, oracle));
        assert_eq!(frames.check_bytes(&sys.key, 5, &x.out, &frames.encode(&sys.key, &x, cap).unwrap(), cap, oracle), None);
        let split = name.starts_with("split");
        let m = sys.step(if split { 12 } else { 6 }, &[&a, &a], &app, &strings).unwrap();
        let (parent, coins) = (if split { 13 } else { 7 }, vec![5; frames.dims(5).coins()]);
        let circuit = circuits.iter().find(|c| c.id == parent).unwrap();
        let holds = |child: &Object| {
            let root = if split { child.out } else { node::App::root(&app, &[child.out]).unwrap() };
            let inp = Inputs { key: sys.key, children: &[child], root, trapdoor: None, coins: &coins };
            let (mut c, ports, _) = frames.witness(parent, &inp, &mut Folder::new(&sys.registry));
            node::App::fill(if split { &Pass as &dyn node::App } else { &app }, &mut c, &ports);
            circuit.failures(&c.finish(parent).0).is_empty()
        };
        assert!(holds(&m));
        for i in (0..m.proof.len()).step_by(211) {
            let mut x = m.clone();
            x.proof[i] ^= 1 << (i % 64);
            assert!(!holds(&x), "{name}: word {i}");
        }
        // the point of the accumulator has 136 bits in each coordinate
        assert!(m.acc[..m.acc.len() - 3].chunks(3).all(|p| p[2] < 256));
    }
}
