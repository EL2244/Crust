//! assign FILE: writes an honest assignment for the circuit P that `export DIR sealed15` writes: a count, then 256 words a block.
//! The cell spends two notes worth 1,000 each, makes notes worth 1,491 and 500, and gives up 9.
use authority::Wallet;
use base::{bytes, Rng};
use prover::{block::*, circuit::*};
use step::{Cheat, System};
use tower::Layout;
use values::{sample, signature::Scheme};

fn main() {
    let wallet = Wallet::new(15, Scheme::Ap);
    let r = Layout::sealed().registry(wallet.entries(), System::StandIn);
    let mut g = Rng::new(1);
    let policies = [[g.dg(), g.dg()]];
    let cell = sample::cells(&wallet.value, &mut g, &policies, 9).remove(0);
    let (id, mut c) = (r.id("P"), Cx::new(Mode::Witness, &r.entry(r.id("P")).shape));
    r.assign(&mut c, id, 0, &[], &cell, &Cheat::default());
    let (sh, mut w) = (&r.entry(id).shape, c.finish().0);
    assert!(w.ok);
    let words: Vec<u64> = w.w.chunks_mut(sh.stride()).take(sh.cap()).enumerate().flat_map(|(b, z)| {
        if b >= sh.zb() { trace(z, &mut [0; RW], &mut [0; RW]); }
        let mut z = z.to_vec();
        z.resize(256, 0);
        z
    }).collect();
    std::fs::write(std::env::args().nth(1).unwrap(), bytes(&[&[words.len() as u64][..], &words].concat())).unwrap();
}
