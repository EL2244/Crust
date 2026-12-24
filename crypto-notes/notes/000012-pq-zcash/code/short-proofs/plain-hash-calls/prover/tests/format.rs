//! The calls of the plain mode against standard BLAKE3 and the rules F1 to F3, and altered proofs against the verifier and the
//! circuits.
use plain_calls::*;
use prover::hash::{bytes_of, prefix, prg, start, words_from, Dg, Use, END, IVW, PARENT, ROOT, START};
use prover::{cx::*, field::F, matrix::*, node::*, prove::*, shape::*, verify::*};
use std::collections::{BTreeMap, BTreeSet, HashMap};

fn standard(w: &[u64]) -> Dg {
    words_from(blake3::hash(bytes_of(w)).as_bytes()).try_into().unwrap()
}

/// Long inputs and transcripts give the standard BLAKE3 hash of its prefix and data.
#[test]
fn standard_hash() {
    let dom = [1, 2, 3, 4];
    for n in [1, 4, 8, 9, 63, 120, 121, 159, 173, 504, 512, 2016] {
        let w: Vec<u64> = (0..n).collect();
        let want = standard(&[&prefix(Use::Root, 1, 2, &dom)[..], &w].concat());
        let mut c = Cx::native();
        let after = c.cd(&start(Use::Root, 1, 2, &dom));
        assert_eq!(dval(&prefixed(&mut c, &after, &w.iter().map(|x| In::New(*x)).collect::<Vec<_>>()).1), want);
    }
    // transcripts: steps extend, close and pass on their digests as the format says
    let mut c = Cx::native();
    let mut t = prover::verify::Transcript::plain(&c.cd(&dom), dom, [Use::Step, Use::Challenge]);
    let (mut state, mut step, mut input) = (dom, 0, vec![]);
    for n in [6, 6, 3, 189, 6, 2, 1, 9, 619, 4] {
        let mut m: Vec<u64> = (0..n).collect();
        t.fresh(&mut c, &m);
        while !m.is_empty() {
            if input.is_empty() {
                step += 1;
                input = [&prefix(Use::Step, step, 0, &dom)[..], &state[..]].concat();
            }
            input.extend(m.drain(..m.len().min(128 - input.len())));
            state = standard(&input);
            if !(1..4).contains(&(input.len() % 8)) {
                input.clear();
            }
        }
        assert_eq!(dval(&t.st), state);
    }
    assert_eq!(dval(&t.more(&mut c)), standard(&[&prefix(Use::Challenge, step, 0, &dom)[..], &state, &[1]].concat()));
}

/// One object of each circuit that the tests use, by id, and a second leaf under the id 0.
fn chain(sys: &System) -> BTreeMap<u64, Object> {
    let step = |id: u64, kids: &[&Object], x: u64| {
        let app = Gadget { code: &code, data: &[x] };
        sys.step(id, kids, if sys.frames.spec(id).passes { &Pass } else { &app }, &strings()).unwrap()
    };
    let (a, b) = (step(5, &[], 1), step(5, &[], 2));
    let m = step(6, &[&a, &b], 3);
    let r = step(11, &[&m], 4);
    let kids: Vec<&Object> = (0..sys.frames.spec(16).slots.len()).map(|i| [&a, &b, &m, &r][i % 4]).collect();
    let w = step(16, &kids, 5);
    let (d, seal) = (step(18, &[&w], 6), step(65, &[&r], 7));
    [(0, b), (5, a), (6, m), (11, r), (16, w), (18, d), (65, seal)].into()
}
/// The table of a step on these children, whether or not it satisfies the circuit, and the checks that fail.
fn table(sys: &System, id: u64, kids: &[&Object], relation: bool) -> (Table, Object, Vec<(&'static str, usize)>) {
    let (s, app) = (sys.frames.spec(id), Gadget { code: &code, data: &[0] });
    let app: &dyn App = if s.passes { &Pass } else { &app };
    let (root, coins) =
        (app.root(&kids.iter().map(|k| k.out).collect::<Vec<_>>()).unwrap(), prg(&[id; 4], 0, sys.frames.dims(s.iota).coins()));
    let inp = Inputs { key: sys.key, children: kids, root, trapdoor: None, coins: &coins };
    let (mut c, ports, a) = sys.frames.witness(id, &inp, &mut *sys.oracle());
    if relation {
        app.fill(&mut c, &ports);
    }
    let faults = c.faults.clone();
    (c.finish(id).0, a, faults)
}

type Prefix = [u64; 8];
/// The whole inputs that the calls in a table evaluate, by their digests. Every call must belong to one.
fn inputs(t: &Table, sh: &Shape, known: &HashMap<Dg, Prefix>) -> HashMap<Dg, Vec<u64>> {
    let word = |u: usize, j: usize, n: usize| &t.block(u)[j - t.off..][..n];
    let digest = |u: usize, j: usize| -> Dg { word(u, j, 4).try_into().unwrap() };
    let calls: Vec<usize> = (sh.zb() + 1..sh.cap()).filter(|&u| word(u, J_LF, 1)[0] >> CTL & 1 == 1).collect();
    let flags = |u: usize| word(u, J_LF, 1)[0] >> 32 & 255;
    let inner: HashMap<Dg, usize> = calls.iter().filter(|&&u| flags(u) & ROOT == 0).map(|&u| (digest(u, J_OUT), u)).collect();
    let (mut used, mut all) = (BTreeSet::new(), HashMap::new());
    for &u in calls.iter().filter(|&&u| flags(u) & ROOT != 0) {
        // the calls below u, from the last block of the input to the first
        let (mut todo, mut blocks) = (vec![u], vec![]);
        while let Some(v) = todo.pop() {
            used.insert(digest(v, J_OUT));
            if flags(v) & PARENT != 0 {
                todo.extend([inner[&digest(v, J_M)], inner[&digest(v, J_M + 4)]]);
                continue;
            }
            blocks.push(word(v, J_M, (word(v, J_LF, 1)[0] & 255) as usize / 8));
            let cv = digest(v, J_CV);
            match known.get(&cv) {
                Some(p) => blocks.push(p),
                None if flags(v) & START == 0 => todo.push(*inner.get(&cv).expect("a call starts after no prefix")),
                None => assert_eq!(cv, IVW),
            }
        }
        blocks.reverse();
        let input = blocks.concat();
        assert_eq!(standard(&input), digest(u, J_OUT), "not a plain call");
        assert!(known.values().any(|p| input.starts_with(p)));
        all.insert(digest(u, J_OUT), input);
    }
    assert!(calls.iter().all(|&u| used.contains(&digest(u, J_OUT)) && flags(u) & !(START | END | PARENT | ROOT) == 0));
    assert!(calls.iter().all(|&u| word(u, J_LF, 1)[0] >> 63 == 0), "a call shows more than 32 bytes");
    all
}
/// The index words of a node: level, height and side, then one more than the stratum at the top height.
fn node(sh: &Shape, l: usize, h: usize, side: usize, j: usize) -> Prefix {
    prefix(Use::Node, (l << 16 | h << 8 | side) as u64, if h + 1 == sh.lv[l].d { 1 + j as u64 } else { 0 }, &sh.digest())
}

/// Reads the frame of circuit id off its table, and checks it against the table of classes and the three rules.
fn format(sys: &System, id: u64, kids: &[&Object]) {
    let (f, none) = (&sys.frames, [0; 4]);
    let (s, sh) = (f.spec(id), &f.spec(kids[0].id).shape);
    let (dom, fold) = (sh.digest(), standard(&[vec![id], kids.iter().flat_map(|_| sh.digest()).collect()].concat()));
    assert_eq!(dom, standard(&sh.words_hashed()));
    let mut all: Vec<Prefix> = [Use::Header, Use::Pads, Use::PadCommit, Use::Trapdoor].map(|u| prefix(u, 0, 0, &none)).into();
    all.push(prefix(Use::Trapdoor, 1, 0, &none));
    for n in 1..300 {
        all.extend([prefix(Use::Step, n, 0, &dom), prefix(Use::Challenge, n, 0, &dom), prefix(Use::Fold, n, 0, &fold)]);
    }
    for (l, lv) in sh.lv.iter().enumerate() {
        all.push(prefix(Use::Root, l as u64, 0, &dom));
        all.extend((0..lv.d).flat_map(|h| (0..2 * lv.t).map(move |i| node(sh, l, h, i & 1, i / 2))));
    }
    let known: HashMap<Dg, Prefix> = all.iter().map(|p| (prover::hash::compress(&IVW, p, 0, 64 | START << 32), *p)).collect();
    let (t, a, faults) = table(sys, id, kids, false);
    assert!(faults.is_empty());
    let inp = inputs(&t, &s.shape, &known);
    let head = |w: &[u64]| -> Prefix { w[..8].try_into().unwrap() };
    let is = |w: &[u64], u: Use| w[1] as u32 == u as u32;
    let mut lengths: HashMap<Prefix, BTreeSet<usize>> = HashMap::new();
    inp.values().for_each(|w| _ = lengths.entry(head(w)).or_default().insert(w.len()));
    let longest = |w: &[u64]| Some(&w.len()) == lengths[&head(w)].last();
    let last = |u: Use| inp.values().filter(|w| is(w, u)).map(|w| w[2]).max().unwrap();
    let mut named = BTreeSet::new();
    for w in inp.values() {
        let stepped = is(w, Use::Step) || is(w, Use::Fold);
        // F2: only steps have several lengths, and their inputs extend each other
        assert!(stepped || lengths[&head(w)].len() == 1);
        assert!(longest(w) || inp.values().any(|v| longest(v) && v.starts_with(w)));
        // F1: what each window names
        let found: Vec<(usize, &Vec<u64>)> = (8..w.len() - 3).filter_map(|i| Some((i - 8, inp.get(&w[i..i + 4])?))).collect();
        assert_eq!(found.iter().map(|x| head(x.1)).collect::<BTreeSet<_>>().len(), found.len(), "a class named twice");
        let at = |i: usize| found.iter().find(|x| x.0 == i).map(|x| head(x.1));
        for (i, v) in &found {
            assert!(longest(v), "a shorter input of a step is named");
            named.insert(standard(v));
            let (l, h, n) = ((w[2] >> 16) as usize, (w[2] >> 8 & 255) as usize, w[2]);
            let right = match w[1] as u32 {
                1 => h > 0 && head(v) == node(sh, l, h - 1, i / 4, 0) && i % 4 == 0,
                2 => head(v) == node(sh, n as usize, sh.lv[n as usize].d - 1, i / 4 & 1, i / 8) && i % 4 == 0,
                3 if *i == 0 => head(v) == prefix(Use::Step, n - 1, 0, &dom),
                3 => is(v, if n == 1 { Use::Header } else { Use::Root }),
                4 => *i == 0 && head(v) == prefix(Use::Step, n, 0, &dom),
                5 if *i == 0 => head(v) == prefix(Use::Fold, n - 1, 0, &fold),
                5 if n as usize <= kids.len() => *i == 4 && head(v) == prefix(Use::Step, last(Use::Step), 0, &dom),
                5 => n as usize == kids.len() + 1 && *i == 19 && is(v, Use::PadCommit),
                _ => false,
            };
            assert!(right, "{:x?} names {:x?} at {i}", &w[..4], &v[..4]);
        }
        // the state of a step, of a challenge input, and one child of a node have their matches
        if stepped || is(w, Use::Challenge) {
            assert!(if stepped && w[2] == 1 { w[8..12] == sys.key } else { at(0).is_some() });
        }
        match w[1] as u32 {
            1 => assert_eq!(found.is_empty(), w[2] >> 8 & 255 == 0),
            2 => assert!((0..(w.len() - 8) / 8).all(|j| at(8 * j).is_some() || at(8 * j + 4).is_some())),
            _ => {}
        }
    }
    // every input is named, but for challenges, the ends of the fold and of the frame, and fp, whose window is a sum
    for (dg, w) in inp.iter().filter(|x| longest(x.1) && !named.contains(x.0)) {
        let end = is(w, Use::Fold) && w[2] == last(Use::Fold) || *dg == f.header(&sys.key, &a);
        assert!(end || [Use::Challenge, Use::Pads, Use::Trapdoor].iter().any(|&u| is(w, u)), "{:x?} is not named", &w[..4]);
    }
    assert_eq!(inp.values().filter(|w| is(w, Use::Trapdoor)).count(), 2 * s.trap as usize);
    // F3: the steps of a chain, from its last input back
    let messages = |w: &Vec<u64>| {
        let mut m: Vec<_> = std::iter::successors(Some(w), |w| inp.get(&w[8..12])).map(|w| w[12..].to_vec()).collect();
        m.reverse();
        m
    };
    let folded = messages(inp.values().find(|w| is(w, Use::Fold) && w[2] == last(Use::Fold) && longest(w)).unwrap());
    for (k, m) in kids.iter().zip(&folded) {
        let (mut c, x, mut oracle) = (Cx::native(), f.statement(&sys.key, k), sys.checker());
        let (key, xs) = (c.cd(&sys.key), x.map(|w| c.ck(w)));
        let v = verify(
            &mut c,
            sh,
            &key,
            &xs,
            &k.proof,
            &mut Asking { oracle: &mut *oracle, id: k.id, claims: vec![], rings: vec![] },
        );
        let hints: Vec<u64> = v.v1.iter().chain(&v.v2).map(|w| w.v()).collect();
        assert_eq!(*m, [&dval(&v.state)[..], &[k.id | k.rank << 8], &hints].concat(), "a fold step holds state, id and hints");
        // the statement, and then all words of the proof but columns and paths, in their order
        let sent = messages(&inp[&dval(&v.state)]).concat();
        assert_eq!(sent[..9], [&x[..], &[0]].concat());
        let opened: usize = sh.lv.iter().enumerate().map(|(l, lv)| lv.t * (sh.leaf(l) + 4 * lv.d)).sum();
        assert_eq!(sent.len() - 9 + opened, k.proof.len());
        let mut rest = k.proof.iter();
        assert!(sent[9..].iter().all(|w| rest.any(|p| p == w)));
    }
    let rounds = 6 * f.dims(s.iota).point();
    assert_eq!(folded[kids.len()..].concat().len(), 19 * s.shape.zk as usize + rounds);
}

/// Altered proofs and statements are refused by the verifier, and the tables of their parents fail the matrices.
fn altered(sys: &System, o: &BTreeMap<u64, Object>, keyed: &Object) {
    let (f, every) = (&sys.frames, std::env::var("EVERY").map_or(101, |x| x.parse().unwrap()));
    let names = |v: Vec<(&'static str, usize)>| v.iter().map(|x| x.0).collect::<BTreeSet<_>>();
    let faults = |a: &Object| names(f.faults(&sys.key, a, &mut *sys.checker()));
    for a in [6, 16, 18, 65].map(|id| &o[&id]) {
        assert!(sys.check(a));
        let changed = |g: &dyn Fn(&mut Object)| {
            let mut b = a.clone();
            g(&mut b);
            b
        };
        for i in (0..a.proof.len()).step_by(every) {
            assert!(!faults(&changed(&|b| b.proof[i] ^= 1 << (i % 64))).is_empty(), "word {i} of {}", a.id);
        }
        for i in 0..a.acc.len() {
            assert!(!faults(&changed(&|b| b.acc[i] ^= 1)).is_empty());
        }
        assert_eq!(faults(&changed(&|b| b.proof.push(0))), ["length"].into());
        assert!(!f.verify(&[0; 4], a, &mut *sys.checker()));
        let random = faults(&changed(&|b| b.proof = prg(&[1; 4], 0, b.proof.len())));
        assert!(random.contains("grinding") && random.contains("root") && random.len() > 2, "{random:?}");
    }
    assert!(!sys.check(keyed));
    // a column, a sibling low in a path and a top sibling of the first tree: only the root fails for the siblings
    let (a, p) = (&o[&6], sys.narrow.iter().find(|p| p.circuit.id == 11).unwrap());
    let (sh, n) = (&f.spec(6).shape, a.proof.len());
    let flip = |i: usize| Object { proof: (0..n).map(|j| a.proof[j] ^ (i == j) as u64).collect(), ..a.clone() };
    let only_root: Vec<usize> = (0..n).step_by(7).filter(|&i| faults(&flip(i)) == ["root"].into()).collect();
    assert!(only_root.len() >= sh.lv.iter().map(|l| 4 * l.t * l.d / 7 - l.t).sum());
    assert!(p.circuit.failures(&table(sys, 11, &[a], true).0).is_empty());
    for i in (0..n).step_by(n / 12).chain(only_root.iter().step_by(only_root.len() / 6).copied()) {
        assert!(!p.circuit.failures(&table(sys, 11, &[&flip(i)], true).0).is_empty(), "word {i}");
    }
    // the same for wide children, under a wide parent and a narrow one: their provers test the matrices
    for (id, a) in [(18, &o[&16]), (19, &o[&18])] {
        let coins = || f.spec(id).shape.zk.then(|| Coins::from_key(&f.spec(id).shape, &[1; 8]));
        assert!(sys.prove(id, table(sys, id, &[a], true).0, coins(), 0) != Err(Stop::Invalid));
        for i in (0..a.proof.len()).step_by(a.proof.len() / 16) {
            let mut b = a.clone();
            b.proof[i] ^= 1;
            assert_eq!(sys.prove(id, table(sys, id, &[&b], true).0, coins(), 0), Err(Stop::Invalid), "word {i}");
        }
    }
    // a prover that goes on with a failing table is refused
    let (t, b, _) = table(sys, 11, &[&flip(only_root[0])], true);
    let mut forced = Prover::new(p.circuit.clone());
    forced.force = true;
    let proof = (0..8).find_map(|i| prove(&forced, &sys.key, t.clone(), Some(Coins::from_key(sh, &[i; 8])), 0).ok()).unwrap();
    assert!(!sys.check(&Object { proof, ..b }));
}

/// Gives accumulators a false value, or, with settle set, closes its own fold with whatever value fits.
struct Liar<'a>(Box<dyn Oracle + 'a>, bool);
impl Oracle for Liar<'_> {
    fn value(&mut self, c: &Claim) -> F {
        self.0.value(c) + if !self.1 && matches!(c, Claim::Point(..)) { F::ONE } else { F::ZERO }
    }
    fn fold(&mut self, d: Dims, c: &[Claim], mu: &[F], round: &mut dyn FnMut([F; 2]) -> F) -> F {
        self.0.fold(d, c, mu, round)
    }
    fn settle(&mut self, weights: &[F], last: F, values: &mut [F]) {
        values[0] = last * weights[0].inv();
    }
}
/// False accumulators, selectors and preimages.
fn false_frames(sys: &System, o: &BTreeMap<u64, Object>) {
    let f = &sys.frames;
    let circuit = |id: u64| sys.narrow.iter().find(|p| p.circuit.id == id).unwrap();
    let run = |id: u64, kids: &[&Object], trapdoor, oracle: &mut dyn Oracle| {
        let (app, coins) = (Gadget { code: &code, data: &[0] }, prg(&[id; 4], 0, f.dims(5).coins()));
        let root = app.root(&kids.iter().map(|k| k.out).collect::<Vec<_>>()).unwrap();
        let (mut c, ports, a) = f.witness(id, &Inputs { key: sys.key, children: kids, root, trapdoor, coins: &coins }, oracle);
        app.fill(&mut c, &ports);
        (c.finish(id).0, a)
    };
    let proved = |(t, a): (Table, Object)| {
        let p = circuit(a.id);
        let proof = (0..8).find_map(|i| prove(p, &sys.key, t.clone(), Some(Coins::from_key(&p.circuit.sh, &[i; 8])), 0).ok());
        Object { proof: proof.unwrap(), ..a }
    };
    let fails = |id: u64, t: &Table| circuit(id).circuit.failures(t).len();
    // a false accumulator fails the decider, or the fold of its parent, or the decider on its parent
    let leaf = proved(run(5, &[], None, &mut Liar(sys.oracle(), false)));
    assert!(f.verify(&sys.key, &leaf, &mut *sys.checker()) && !sys.check(&leaf));
    assert_eq!(fails(11, &run(11, &[&leaf], None, &mut *sys.oracle()).0), 1);
    let parent = proved(run(11, &[&leaf], None, &mut Liar(sys.oracle(), true)));
    assert!(f.verify(&sys.key, &parent, &mut *sys.checker()) && !sys.check(&parent));
    // several selectors that give the right id, and none at all
    let picks: Vec<u32> = f.setup(11).1.vars.iter().filter(|v| v.0 >= 1500).map(|v| v.1[0].0).collect();
    let mut t = run(11, &[&o[&6]], None, &mut *sys.oracle()).0;
    assert_eq!(fails(11, &t), 0);
    for (col, _) in picks.iter().zip(&f.spec(11).slots[0]).filter(|x| [5, 6, 8, 11].contains(x.1)) {
        t.set(*col, t.get(*col) ^ 1);
    }
    assert!(fails(11, &t) > 0);
    assert!(table(sys, 11, &[&Object { id: 1, ..o[&6].clone() }], true).2.iter().any(|x| x.0 == "selector"));
    // the trapdoor branch without a preimage
    assert!(fails(11, &run(11, &[&o[&6]], Some(([1; 4], [2; 4])), &mut *sys.oracle()).0) > 0);
}

#[test]
fn frames_and_forgeries() {
    for v in [Variant::Seeded, Variant::CubeRoot] {
        let sys = system(v, true);
        let o = chain(&sys);
        for (id, kids) in [(6, vec![5, 0]), (11, vec![6]), (65, vec![11]), (17, vec![16; 8]), (18, vec![16]), (19, vec![18])] {
            format(&sys, id, &kids.iter().map(|k| &o[k]).collect::<Vec<_>>());
        }
        false_frames(&sys, &o);
        let app = Gadget { code: &code, data: &[1] };
        altered(&sys, &o, &system(v, false).step(5, &[], &app, &strings()).unwrap());
    }
}
