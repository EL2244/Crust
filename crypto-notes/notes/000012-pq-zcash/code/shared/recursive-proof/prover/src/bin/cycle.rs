//! cycle [seeded | johnson | cube | unique] [DIR]: the recursion on its own, with small applications in place of the
//! ledger's. With a directory, it writes the circuits c.ID, the block file k, the key, some objects o.NAME (id, rank,
//! output, then the bytes) and the words from 166 on of the seal's table, w.65. With PLAIN set, all hashes are plain calls.
use prover::{cx::*, hash::*, node::*, registry::block_file, shape::Variant, verify::keyed};
use std::time::Instant;

/// A leaf outputs the hash of four private words, and any other circuit the hash of its children's outputs.
fn code(c: &mut Cx, kids: &[Dv], data: &[u64]) -> Dv {
    let key = c.cd(&[1, 2, 3, 4]);
    let m: Vec<In> =
        if kids.is_empty() { (0..4).map(|i| In::New(data[i])).collect() } else { kids.iter().flatten().map(In::Wire).collect() };
    keyed(c, &key, &m).1
}
fn system(v: Variant, plain: bool, trap: &Dg, dir: Option<&str>) -> System {
    let mut consts = Constants::new(&TEST_TAG_CV);
    // a target with a known preimage, so that the test can take the trapdoor branch
    let td = consts.td;
    consts.tau = compress64(trap, &[td[0], td[1], td[2], td[3], 255, 0, 0, 0], 0, 33 | 27 << 32).concat().try_into().unwrap();
    let mut specs = sixteen_at(v);
    if plain {
        consts.tau = [0, 1].map(|i| prefixed(Use::Trapdoor, i, 0, &[0; 4], trap)).concat().try_into().unwrap();
        specs.iter_mut().for_each(|s| s.shape = s.shape.on_plain_calls());
    }
    let frames = Frames { specs, consts };
    let lay = |s: &Spec| {
        let (mut c, ports) = frames.setup(s.id);
        if !s.passes {
            Gadget { code: &code, data: &[0; 4] }.fill(&mut c, &ports);
        }
        c.finish(s.id).1.unwrap()
    };
    let circuits: Vec<_> = frames.specs.iter().map(lay).collect();
    if let Some(d) = dir {
        circuits.iter().for_each(|c| c.save(&format!("{d}/c.{}", c.id)).unwrap());
    }
    System::new(frames, circuits)
}
/// Runs thirteen of the sixteen circuits, and returns the bytes of a mergeable proof and of a block proof.
pub fn cycle(variant: Variant, plain: bool, dir: Option<&str>) -> [usize; 2] {
    let trap = [5, 6, 7, 8];
    let sys = system(variant, plain, &trap, dir);
    let strings = Strings::new(&[1; 4], None, [2; 4]);
    let step = |id: u64, kids: &[&Object], data: &[u64]| {
        let t = Instant::now();
        let s = sys.frames.spec(id);
        let r = if s.passes {
            sys.step(id, kids, &Pass, &strings)
        } else {
            sys.step(id, kids, &Gadget { code: &code, data }, &strings)
        };
        println!("{}: {:.3} s", s.name, t.elapsed().as_secs_f64());
        r
    };
    let (a, b) = (step(5, &[], &[1; 4]).unwrap(), step(8, &[], &[2; 4]).unwrap());
    let m = step(6, &[&a, &b], &[]).unwrap();
    let m = step(6, &[&m, &m], &[]).unwrap();
    let r = step(7, &[&m], &[]).unwrap();
    let seal = step(65, &[&r], &[]).unwrap();
    assert_eq!(seal.out, r.out);
    let t = Instant::now();
    assert!(sys.check(&seal) && sys.check(&r));
    println!("two checks: {:.1} ms", 1e3 * t.elapsed().as_secs_f64());
    // caches, with the smaller accumulator
    let h = step(1, &[], &[3; 4]).unwrap();
    let u = step(2, &[&h, &h], &[]).unwrap();
    let v = step(10, &[&u], &[]).unwrap();
    // a wide merge, and back
    let kids: Vec<&Object> = (0..sys.frames.spec(16).slots.len()).map(|i| [&a, &m, &r, &v][i % 4]).collect();
    let w = step(16, &kids, &[]).unwrap();
    let w = step(17, &[&w; 8], &[]).unwrap();
    let d = step(18, &[&w], &[]).unwrap();
    let i = step(19, &[&d], &[]).unwrap();
    assert!(sys.check(&w) && sys.check(&d) && sys.check(&i));
    step(11, &[&i], &[]).unwrap();
    if let Some(dir) = dir {
        let write = |name: &str, w: &[u64]| std::fs::write(format!("{dir}/{name}"), bytes_of(w)).unwrap();
        write("k", &block_file());
        write("key", &sys.key);
        for a in [&a, &m, &r, &seal, &u, &w, &d, &i] {
            write(&format!("o.{}", sys.frames.spec(a.id).name), &[&[a.id, a.rank][..], &a.out, &a.acc, &a.proof].concat());
        }
        let inp = Inputs { key: sys.key, children: &[&r], root: r.out, trapdoor: None, coins: &[] };
        let (t, sh) = (sys.frames.witness(65, &inp, &mut *sys.oracle()).0.finish(65).0, &sys.frames.spec(65).shape);
        write("w.65", &(0..sh.cap()).flat_map(|u| t.block(u)[J_T..sh.words()].to_vec()).collect::<Vec<_>>());
    }

    // the circuits without masks have room for a salt
    let room = |id: u64| sys.salt(id, &mut prover::matrix::Table::new(&sys.frames.spec(id).shape), &[1; 4]);
    assert_eq!([65, 16, 17, 18].map(room), [true; 4]);

    // after a stop, a step tries again with another first root, and it gives up after eight attempts
    let gadget = Gadget { code: &code, data: &[] };
    let retry = |id: u64, kids: &[&Object], stops: usize| {
        let roots = std::cell::RefCell::new(vec![]);
        let keep = |x: &Object| {
            roots.borrow_mut().push(x.proof[..4].to_vec());
            roots.borrow().len() > stops
        };
        let app: &dyn App = if sys.frames.spec(id).passes { &Pass } else { &gadget };
        let r = sys.frames.step_until(&sys, id, kids, app, &strings, None, &keep);
        let mut roots = roots.into_inner();
        let tries = roots.len();
        roots.sort();
        roots.dedup();
        assert_eq!(roots.len(), tries);
        r
    };
    for (id, kids) in [(65, &[&r][..]), (7, &[&m]), (16, &kids), (17, &[&w; 8]), (18, &[&w])] {
        assert!(sys.check(&retry(id, kids, 1).unwrap()));
    }
    assert!(sys.check(&retry(65, &[&r], 7).unwrap()));
    assert_eq!(retry(65, &[&r], 8).err(), Some(Failure::Attempts));

    // changed objects are refused, by Check and as children
    let change = |f: &dyn Fn(&mut Object)| {
        let mut x = m.clone();
        f(&mut x);
        assert!(!sys.check(&x));
        assert!(step(7, &[&x], &[]).is_err());
    };
    change(&|x| x.out[0] ^= 1);
    change(&|x| x.acc[164] ^= 1);
    change(&|x| x.proof[5000] ^= 1);
    change(&|x| x.id = 7);
    change(&|x| x.rank = 1);
    assert_eq!(step(7, &[&b], &[]), Err(Failure::Slots));
    assert_eq!(step(65, &[&m], &[]), Err(Failure::Slots));
    // the trapdoor branch frees the output, but only with the preimage
    let app = Gadget { code: &code, data: &[] };
    let free = sys.frames.step(&sys, 7, &[&m], &app, &strings, Some((trap, [9; 4]))).unwrap();
    assert!(free.out == [9; 4] && sys.check(&free));
    assert!(sys.frames.step(&sys, 7, &[&m], &app, &strings, Some(([0; 4], [9; 4]))).is_err());
    println!("five changed objects, two wrong slots and a wrong preimage: refused");
    [r.bytes().len(), seal.bytes().len()]
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let v = Variant::named(a.get(1).map_or("seeded", |s| s)).expect("seeded, johnson, cube or unique");
    let [pool, seal] = cycle(v, std::env::var("PLAIN").is_ok(), a.get(2).map(|s| &s[..]));
    println!("mergeable proof {pool} bytes, block proof {seal} bytes");
}
