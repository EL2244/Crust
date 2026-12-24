//! Compressions and bytes of Constructions 1 and 2 at the main parameters, and forgery rates of a corrupt device at a
//! toy size.
use walk::{hash::*, host::*, threshold::*, walk::*};
fn setup(s: &Setup) {
    println!(
        "ceremony, compressions per device {:?}\nlabels received, bytes {:?}\nlabels output, bytes {:?}\nhandovers between the two builders {}",
        s.calls, s.bytes_in, s.bytes_out, s.handovers
    );
}
fn table(t: &Cache) -> usize {
    16 * (t.lab.iter().flatten().map(|l| l.len()).sum::<usize>()
        + t.top[..t.p.h].iter().map(|l| l.len()).sum::<usize>())
}
fn visits(n: usize, mut f: impl FnMut(u64) -> Vec<u64>) {
    let v: Vec<Vec<u64>> = (0..n as u64).map(|i| f(i)).collect();
    println!(
        "compressions per visit, mean of {n} signatures {:?}",
        (0..v[0].len()).map(|k| v.iter().map(|x| x[k]).sum::<u64>() / n as u64).collect::<Vec<_>>()
    );
}
fn main() {
    let r = &mut Rng::new(1);
    let (fw, p) = (MAIN, MAIN.p);
    println!("# (L, h, w, g) = ({}, {}, {}, {}), delta = {}, q0 = {}", p.l, p.h, p.w, p.g, fw.delta, fw.q0);
    {
        println!("# 2-of-3, Construction 1");
        let mut g = Group::new(&fw, &Ctx::one([0; 3]), r, |_, _, _, _| {}).unwrap();
        setup(&g.setup);
        let ak = g.ak();
        println!(
            "Deal, compressions {:?}\ntest sessions, compressions {:?}\nsetup in all {:?}",
            g.deal,
            g.tests,
            (0..3).map(|x| g.setup.calls[x] + g.deal[x] + g.tests[x]).collect::<Vec<_>>()
        );
        println!(
            "record {} bytes; host: table {} bytes, polynomials {} bytes",
            g.d[0].record_bytes(),
            table(&g.tab),
            32 * g.gamma.iter().flatten().map(|x| x.len()).sum::<usize>()
        );
        visits(1000, |i| {
            let (s, n) = g.sign(0, 1, &[i; 4]).unwrap();
            assert_eq!(count(|| s.check(p.l, TY_DIRECT, &ak, &[i; 4])), (true, 97));
            n.to_vec()
        });
        let mut h = Group::new(&Fw { p: Params { g: 0, ..p }, ..fw }, &Ctx::one([0; 3]), r, |_, _, _, _| {}).unwrap();
        println!("the same at g = 0, one digest per response {:?}", h.sign(0, 1, &Z).unwrap().1);
    }
    for n0 in [3, 4] {
        println!("# 3-of-5, Construction 2, {}", ["triangle", "square"][n0 - 3]);
        let mut q = Quorum::new(&fw, &Ctx::two(3, 5, n0, [0; 3]), r).unwrap();
        setup(&q.setup);
        let ak = q.ak();
        println!("enrollment, compressions per signer {:?}\nrecord {} bytes", q.enroll, q.s[0].record_bytes());
        visits(1000, |i| {
            let (s, n) = q.sign(0b00111, &[i; 4]).unwrap();
            assert!(s.check(p.l, TY_DIRECT, &ak, &[i; 4]));
            n
        });
    }
    println!(
        "# toy 2-of-3, (L, h, w, g) = (14, 1, 3, 0), 12 paths opened, 200 keys: corrupt device | bound of Corollary 3 | rate of forgery, hits/trials"
    );
    let fw = Fw { p: Params { l: 14, h: 1, w: 3, g: 0, ty: TY_DIRECT }, delta: 15, q0: 15, rules: ALL };
    let (p, c) = (fw.p, Ctx::one([0; 3]));
    for z in 0..3 {
        let (mut hits, tr) = (0u64, 40_000);
        for _ in 0..200 {
            let mut g = Group::new(&fw, &c, r, |_, _, _, _| {}).unwrap();
            let (ak, mut seen) = (g.ak(), Seen::default());
            for i in (0..=p.lp()).filter(|i| i % 3 != z) {
                let k = term_keys(&c, &g.d[z].s[i % 3]);
                for n in 0..p.insts() {
                    for v in 0..p.layer(i) {
                        seen.0.insert((n, i, v), node_secret(&p, &k, n, i, v));
                    }
                }
            }
            for i in 0..12 {
                let m = [i as u64; 4];
                let s = g.sign(i % 3, (i + 1) % 3, &m).unwrap().0;
                seen.add(&p, &digest(&s.r, &ak, &m), &s.rows);
            }
            for t in 0..tr {
                if let Some(s) = seen.forge(&g.tab, &ak, &[t, 1, 1, 1], &[!0; 4]) {
                    assert!(s.check(p.l, TY_DIRECT, &ak, &[!0; 4]));
                    hits += 1;
                }
            }
        }
        println!(
            "{z} | {:.2e} | {:.2e} {hits}/{}",
            bound(&p, 12, |i| i % 3 == z),
            hits as f64 / (200 * tr) as f64,
            200 * tr
        );
    }
}
