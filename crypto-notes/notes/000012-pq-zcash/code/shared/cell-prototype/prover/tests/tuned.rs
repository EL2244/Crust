//! The tuned kernels give the same bytes as the plain routines.
mod sample;
use prover::{circuit::*, fast::Pv, field::*, hash::*, prove::*, tuned::{self, Union}, verify::*};

fn load(c: &mut Cx, n: usize) {
    let (mut x, k, z) = (c.digest(&[1, 2, 3, 4]), c.cd(&[5, 6, 7, 8]), Kv::default());
    let mut e = Fv::pack(&x[..3]);
    for i in 0..n {
        let b = c.bit(x[0].v() & 1 == 1);
        let y = c.node2k(&z, &k, &x, &b, &[i as u64, 9, 1, 2]);
        let f = Fv::pack(&y[..3]);
        e = c.dot((0..1 + i % 8).map(|j| (if j % 2 == 0 { &e } else { &f }, &f)), &e);
        if i % 16 == 0 {
            c.less(&x, &y);
        }
        x = y;
    }
    for i in 0..4 {
        c.public(1 + i, &x[i]);
    }
}

fn same(ci: &Circuit, witness: impl Fn() -> Witness, tape: bool) {
    let sh = &ci.sh;
    let p = [false, true].map(|on| {
        tuned::set(on);
        let mut d = Dbg::default();
        if tape {
            let mut t = prg(&[7; 4], 0, tape_len(sh));
            let g = t.split_off(t.len() - (3 << sh.m(0)));
            let z = t.split_off(t.len() - sh.zb() * sh.stride());
            (d.tape, d.rnd) = (t, Some((z, g.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect())));
        }
        prove_dbg(ci, &ci.vk, witness(), &[3; 4], false, &mut d).unwrap()
    });
    assert!(p[0] == p[1] && verify(ci, &witness().x, &p[1]).0, "{sh:?}");
}

#[test]
fn same_bytes() {
    // short and long messages, low and high rates, domains up to 2^20 points, partly filled circuits
    for (s, fill) in [
        ("8,25,1,1,8,1,200,5,12,35,4,3,11,17,4/38,325,3@1", 100),
        ("10,50,1,1,8,1,224,6,12,41,4,4,11,17,4/43,351,4@2", 37),
        ("10,53,2,1,8,1,108,6,10,8,0,5,7,4,0@3", 100),
        ("11,52,1,0,0,1,448,6,14,63,4,4,13,16,4/93,781,4@4", 100),
        ("12,52,1,0,0,1,432,6,9,68,4,5,12,17,4/82,690,4@5", 61),
        ("12,52,1,1,8,1,304,6,13,43,4,5,13,15,4/70,550,4@6", 100),
        ("12,64,1,0,0,1,192,6,10,8,0,5,6,4,0@7", 90),
        ("8,16,1,1,8,1,129,4,7,40,2,4,8,8,0@8", 100),
        ("6,13,2,0,0,1,50,4,7,20,0,4,6,3,0@9", 37),
        ("9,64,2,1,8,1,99,6,16,16,0,4,13,2,0@10", 1),
        ("10,26,1,1,8,0,336,5,13,40,4,4,13,15,4/74,590,4@1", 80),
        ("12,52,1,0,0,0,432,6,9,68,4,5,12,17,4/82,690,4@5", 61),
        ("10,53,2,1,8,2,108,6,10,8,0,5,7,4,0@3", 100),
    ] {
        let sh = Shape::parse(s);
        let run = |m: Mode| {
            let mut c = Cx::new(m, &sh);
            load(&mut c, (sh.cap() - sh.zb() - 1) * fill / 100);
            c.finish()
        };
        let ci = run(Mode::Setup).1.unwrap();
        same(&ci, || run(Mode::Witness).0, false);
        if sh.zk {
            same(&ci, || run(Mode::Witness).0, true);
        }
    }
    // with a region of bit rows and the product lane
    for s in ["8,52,1,1,8,1,64,6,7,46,2,4,4,25,2@9", "9,52,1,1,8,1,128,6,7,46,2,4,8,8,2/4,200,2@9"] {
        let sh = Shape::parse(s);
        let r = sample::sample(&sh, true);
        let run = |m: Mode| {
            let mut c = Cx::new(m, &sh);
            c.region(&r, &sample::words(&r, 4));
            load(&mut c, 50);
            c.finish()
        };
        same(&run(Mode::Setup).1.unwrap(), || run(Mode::Witness).0, false);
    }
}

/// The value of the table follows the circuits that it holds, also when one is replaced by another of the same size.
#[test]
fn tables_follow_the_circuits() {
    let sh = Shape::parse("8,25,1,1,8,1,200,5,12,35,4,3,11,17,4/38,325,3@1");
    let circuit = |k: u64| {
        let mut c = Cx::new(Mode::Setup, &sh);
        load(&mut c, 20);
        let mut ci = c.finish().1.unwrap();
        let m = ci.top.iter_mut().find(|m| !m.ent.is_empty()).unwrap();
        m.ent[0].1 = F::k(k);
        ci
    };
    let p: Vec<F> = prg(&[9; 4], 0, 3 * 37).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect();
    let (row, blk, word, sel) = (&p[..14], &p[14..22], &p[22..30], &p[30..]);
    let mut t = vec![None, Some(circuit(2)), Some(circuit(2)), None];
    for k in 3..40 {
        let tuned = Union::all(&t, 4).map(|_| Pv::at(row, word, blk).value(row, &t, sel));
        let plain = (1..3).fold(Pv::at(row, word, blk).value(row, &vec![None; 4], sel), |s, i| s + glue(t[i].as_ref().unwrap(), i, row, blk, word, sel));
        assert!(tuned.is_none_or(|x| x == plain), "{k}");
        t[2] = Some(circuit(k));
    }
}
/// One circuit's share of the table, entry by entry.
fn glue(c: &Circuit, id: usize, row: &[F], blk: &[F], word: &[F], sel: &[F]) -> F {
    let e = |p: &[F]| eq_table(p, F::ONE);
    Mv::glue(c, &e(word), &e(blk)).dot(&e(sel)[NS * id..], &e(row))
}
