//! assign DIR: writes honest assignments for the circuits that `export` writes, as NAME.w0, NAME.w1: a count, then 256 words a block.
//! The cells are those of one transaction that spends two notes of a 3-of-4 account, so that its quorum crosses the link.
//! The merge circuit's file holds the words of its first slot, without those that the wide prover derives from a block's inputs.
//! The file `wide` holds 80 random blocks v, each followed by A v, B v and C v for the matrices of the wide block.
use base::*;
use cell::{kit::*, ledger::*, objects::*, proofs::*, relation::*, signature::Sigs, tx::*};
use exclusion::{gadget::Cleared, Trie, Tw};
use prover::{block::*, circuit::*, export::copy_len};
use stamp::{recursion::*, *};

const SHARD: usize = 5;

fn write(path: String, blocks: impl Iterator<Item = Vec<u64>>) {
    let w: Vec<u64> = blocks.flat_map(|mut b| { b.resize(256, 0); b }).collect();
    std::fs::write(path, bytes(&[&[w.len() as u64][..], &w].concat())).unwrap();
}

/// Runs a narrow circuit on a witness and fills in the trace of each block, as the prover does.
fn narrow(path: String, sh: &Shape, f: impl FnOnce(&mut Cx)) {
    let mut c = Cx::new(Mode::Witness, sh);
    c.id = 1;
    f(&mut c);
    let mut w = c.finish().0;
    assert!(w.ok);
    let blocks = w.w.chunks_mut(sh.stride()).take(sh.cap()).enumerate();
    write(path, blocks.map(|(b, z)| { if b >= sh.zb() { trace(z, &mut [0; RW], &mut [0; RW]); } z.to_vec() }));
}

fn transaction(p: &Params) -> Vec<Wit> {
    let mut ps = Ideal::new(p);
    ps.sg = Sigs::new("ap");
    let mut w = World::new(&ps, NfSet::default(), 1);
    let (a, b) = (Acct::new(&ps.sg, 1, 3, 4), Acct::new(&ps.sg, 2, 1, 1));
    let h = w.mint(&[(&a, 1_000_000), (&a, 700_000)]);
    let acts = [(&a, Some(h[0]), &a, 300_000), (&a, None, &b, 900_000), (&a, Some(h[1]), &b, 500_000), (&a, None, &a, 0)];
    let mut d = w.draft(X::default(), &acts);
    w.make(&mut d, &[(0, 3, vec![(&a, vec![0, 1, 3])])])
}

/// A trie of 300 keys in the shard of nf, and the path of nf in it.
fn absent(nf: &Dg, r: &mut Rng) -> (Dg, exclusion::QPath) {
    let top = !0u64 << (64 - 3 * SHARD);
    let keys: Vec<Dg> = (0..300).map(|_| { let mut k = r.dg(); k[3] = k[3] & !top | nf[3] & top; k }).collect();
    let t = Trie::of(&Tw::new(), SHARD, &keys);
    (t.root, t.path(nf))
}

fn wide_rows(path: String) {
    let mut r = Rng::new(3);
    write(path, (0..80).flat_map(|_| {
        let v: Vec<u64> = (0..64).flat_map(|_| r.dg()).collect();
        let rows = prover::wide::apply2(|y| v[y & 255] >> (y >> 8) & 1, |a, b| a ^ b);
        let pack = |m: &Vec<u64>| m.chunks(64).map(|c| c.iter().rev().fold(0, |s, b| s << 1 | b)).collect::<Vec<u64>>();
        [v.clone(), pack(&rows[0]), pack(&rows[1]), pack(&rows[2])]
    }));
}

fn main() {
    let dir = &std::env::args().nth(1).unwrap();
    wide_rows(format!("{dir}/wide"));
    let sg = Sigs::new("ap");
    for (large, shape) in [(false, SHAPE_SMALL), (true, SHAPE_LARGE)] {
        let p = Params::new(1, large);
        for (i, w) in transaction(&p).iter().enumerate() {
            narrow(format!("{dir}/cell{}.w{i}", p.depth()), &Shape::parse(shape), |c| { cell(c, &p, &sg, w); });
        }
    }
    let p = Params::new(1, false);
    let t = Tower::new_x(vec![vec![setup(&p, &sg, &Shape::parse(SHAPE_SMALL)).0]], Profile::Throughput, Some(SHARD));
    let w = &transaction(&p)[0];
    let (x, proof) = prove_raw(&p, &sg, t.circuit(0), w, &[1; 4], false).unwrap();
    let (nf, mut r) = (w.x.nf, Rng::new(2));
    let [(r0, p0), (r1, p1)] = nf.map(|n| absent(&n, &mut r));
    let child = t.leaf(0, x[1..5].try_into().unwrap(), proof).with_paths(Cleared { nf, rt: [r0, r1], p: [p0, p1] });
    let id = t.ids.wl[0];
    let (nd, ci) = (&t.r.node[id].as_ref().unwrap().0, t.r.c[id].as_ref().unwrap());
    let mut c = Cx::compact(&nd.sh, vec![]);
    build(&mut c, &t.r, true, id, &vec![&child.agg; nd.k], &Hints { height: nd.lv.0, ..Default::default() });
    let w = c.finish().0;
    assert!(w.ok);
    let blocks = w.w.chunks(nd.sh.words() - J_IO).take(ci.tb + copy_len(ci));
    write(format!("{dir}/clearing.w0"), blocks.map(|z| [&[0; J_IO][..], z].concat()));
}
