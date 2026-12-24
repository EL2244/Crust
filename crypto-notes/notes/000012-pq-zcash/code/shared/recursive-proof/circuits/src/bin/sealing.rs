//! sealing DIR: the check of Lemma W of notes/short-proofs/seal-completeness.md on the seal's circuit, and seals of unusual tables.
//! sealing CIRCUIT KEY ASSIGNMENT..: the same for another circuit of the seal's shape, from files of its words 166 to
//! 207. There the proof is checked on the table's public words, and the accumulator, which does not change, is not.
use circuits::{
    host::{setting, System},
    trial::*,
};
use prover::cx::{Cx, CTL, J_AND, J_C, J_CO, J_CUR, J_LF, J_OUT, J_T, J_X};
use prover::fold::Folder;
use prover::hash::{prg, words_from, Dg};
use prover::matrix::{Circuit, Table, NS};
use prover::node::{Asking, Object, Pass};
use prover::{registry::Registry, shape::Shape, verify::verify};
use std::collections::HashSet;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() > 2 {
        let read = |p: &String| words_from(&std::fs::read(p).unwrap());
        let (sh, key) = (Shape::seal(), read(&a[2]).try_into().unwrap());
        let seal = Circuit::load(&sh, &a[1]).unwrap();
        let reg = Registry::new(&[&seal]);
        let load = |p| {
            let (mut t, w) = (Table::new(&sh), read(p));
            w.chunks(sh.words() - J_T)
                .take(sh.cap())
                .enumerate()
                .for_each(|(u, b)| t.block_mut(u)[J_T..sh.words()].copy_from_slice(b));
            (t, Object::default())
        };
        let tables: Vec<_> = a[3..].iter().map(load).collect();
        return trials(&seal, &key, &tables, &|t, a| {
            let mut c = Cx::native();
            let (k, x) = (c.cd(&key), t.statement(&sh).map(|w| c.ck(w)));
            let mut hints = Asking { oracle: &mut Folder::new(&reg), id: seal.id, claims: vec![], rings: vec![] };
            verify(&mut c, &sh, &k, &x, &a.proof, &mut hints);
            c.ok
        });
    }
    let (net, frames) = setting(&a[1]);
    let system = System::load(&net, &a[1], frames);
    let (frames, key, reg) = (&system.proofs.frames, &system.proofs.key, &system.proofs.registry);
    let seal = circuits(frames, &a[1]).into_iter().find(|c| c.id == 65).unwrap();
    let honest = |child: &Object| {
        let (t, a, _) = table(frames, key, 65, &[child], child.out, &Pass, &mut Folder::new(reg));
        (t, a)
    };
    let tables: Vec<_> =
        steps(&system, &net, 0).iter().map(|s| &s.object).filter(|a| matches!(a.id, 7 | 11)).map(honest).collect();
    trials(&seal, key, &tables, &|_, a| frames.check(key, a, &mut Folder::new(reg)));
}

fn trials(seal: &Circuit, key: &Dg, tables: &[(Table, Object)], check: &dyn Fn(&Table, &Object) -> bool) {
    let mut used = HashSet::new();
    (0..NS).for_each(|s| seal.entries(s, |_, c, _| _ = used.insert(c as usize)));
    let reads = |u: usize, j: usize| used.contains(&(256 * u + j));
    let (blocks, words) = (seal.sh.cap(), seal.sh.words());
    println!("last block used: {}", used.iter().max().unwrap() / 256);
    println!(
        "outputs read only in blocks with a call: {}",
        (0..blocks).all(|u| reads(u, J_LF) || (J_OUT..J_X).all(|j| !reads(u, j)))
    );
    println!(
        "blocks whose carries or AND are read: {:?}",
        (0..blocks).filter(|&u| (J_C..=J_AND).any(|j| reads(u, j))).collect::<Vec<_>>()
    );
    println!("block 0 leaves words 166, 167 and 176 to 187: {}", [J_T, J_LF].into_iter().chain(176..188).all(|j| !reads(0, j)));

    let (mut valid, mut broken, mut free, mut roots) = ([0; 2], [0; 3], 0, HashSet::new());
    for i in 0..60u64 {
        let (mut t, a) = tables[i as usize % tables.len()].clone();
        // every word that is not read, is no input of a call and is not determined by its block is drawn at random; so are the control bits that
        // switch nothing on, and the carry in
        let r = prg(&[i; 4], 1, blocks * 64);
        free = 0;
        for (u, j) in (0..blocks).flat_map(|u| (J_T..words).map(move |j| (u, j))).filter(|&(u, j)| !reads(u, j)) {
            let (x, shown) = (r[64 * u + j - J_T], t.block(u)[J_LF] >> 63 == 1);
            let v = match j {
                J_T..J_CUR if reads(u, J_LF) => continue,
                J_LF => x & ((2 << CTL) - 1),
                J_CO => x & 2,
                J_CUR..J_OUT if shown => continue,
                J_OUT..J_X | J_C | J_AND => continue,
                _ => x,
            };
            t.block_mut(u)[j] = v;
            free += 1;
        }
        let sealed = attach(seal, key, &t, &a, false);
        valid = [valid[0] + 1, valid[1] + sealed.as_ref().is_some_and(|a| check(&t, a)) as usize];
        roots.extend(sealed.map(|a| a.proof[..4].to_vec()));
        // one word that the circuit reads is changed; outputs and carries are left, as the prover recomputes them
        let mut pick =
            used.iter().copied().filter(|c| !matches!(c % 256, J_OUT..J_X | J_C..=J_AND) && c / 256 > 0).collect::<Vec<_>>();
        pick.sort();
        let c = pick[r[0] as usize % pick.len()] as u32;
        t.set(c, t.get(c) ^ 1 << (r[1] % 56));
        let refused = attach(seal, key, &t, &a, false).is_none();
        broken = [
            broken[0] + 1,
            broken[1] + refused as usize,
            broken[2] + !attach(seal, key, &t, &a, true).is_some_and(|a| check(&t, &a)) as usize,
        ];
    }
    println!(
        "valid tables with {free} unread words at random: {} sealed, {} accepted, {} first roots",
        valid[0],
        valid[1],
        roots.len()
    );
    println!(
        "broken tables: {}, of which the prover refused {}, and the verifier {} when the prover was forced on",
        broken[0], broken[1], broken[2]
    );
}
