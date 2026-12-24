//! Merges of real wallet proofs and seal proofs, in the tower of shared/blake3-proof/stamp.
use circuits::{relation::*, sample::*, seal, shapes::*, *};
use prover::{circuit::*, prove::prove};
use stamp::*;
use std::time::Instant;

fn timed<T>(reps: usize, mut f: impl FnMut() -> T) -> (T, f64) {
    let mut v: Vec<(T, f64)> = (0..reps)
        .map(|_| {
            let t = Instant::now();
            let o = f();
            (o, t.elapsed().as_secs_f64())
        })
        .collect();
    v.sort_by(|a, b| a.1.total_cmp(&b.1));
    v.swap_remove(reps / 2)
}
fn main() {
    for (p, small) in [(LOW, LEAF_1951), (HIGH, LEAF_2175)] {
        let (cases, sealed) = (payments(p, work_steps(&p)), sealing(&[payments(p, 20)[2].2.x.clone()]));
        let build = |i: usize, c: &mut Cx| {
            if i == 2 {
                seal::seal(c, &sealed);
            } else {
                let (_, s, w) = &cases[[2, 7][i]];
                relation(c, &p, *s, w);
            }
        };
        let shapes = [small, LEAF_3711, LEAF_1951];
        let tower = Tower::new(
            (0..3)
                .map(|i| {
                    vec![setup(shapes[i], |c| {
                        c.id = i as u64 + 1;
                        build(i, c)
                    })
                    .unwrap()]
                })
                .collect(),
            Profile::ThirdWrap,
        );
        let stamp = |i: usize, seed: u64| {
            (0..)
                .find_map(|k| {
                    let circuit = tower.circuit(i);
                    let mut c = Cx::new(Mode::Witness, &circuit.sh);
                    c.id = circuit.id;
                    build(i, &mut c);
                    let w = c.finish().0;
                    let d = w.x[1..5].try_into().unwrap();
                    prove(circuit, &circuit.vk, w, &[seed, k, 1, 1], false).map(|proof| tower.leaf(i, d, proof))
                })
                .unwrap()
        };
        let show = |name: &str, id: usize, children: &[&Stamp], level: u64| {
            let (o, proving) = timed(3, || tower.step_from(id, children, level).unwrap());
            let (bytes, active, shape) = (o.encode(), o.active(), &tower.r.c[id].as_ref().unwrap().sh);
            let checking = timed(7, || assert!(tower.verify_bytes(&bytes, &active))).1;
            println!(
                "{} {name}: {} calls of {}, prove {proving:.2} s, check {:.0} ms, {:.1} kB",
                p.name,
                tower.r.n[id].hash,
                shape.cap() - 1,
                1e3 * checking,
                bytes.len() as f64 / 1e3
            );
            o
        };
        let mut merged = vec![];
        for (i, name) in ["pay", "work", "seal"].iter().enumerate() {
            let s: Vec<Stamp> = (0..16).map(|k| stamp(i, k)).collect();
            merged.push(show(&format!("merge of 16 {name} proofs"), tower.ids.wl[i], &s.iter().collect::<Vec<_>>(), 1));
        }
        let upper = show("merge of 8 merges", tower.ids.wm, &[&merged[0]; 8], 2);
        let wrap = show("wrap", tower.ids.wrap, &[&upper], 8);
        let block = show("final wrap", tower.ids.tm, &[&wrap], 10);
        show("merge of 8 final wraps", tower.ids.cl[0], &[&block; 8], 11);
        show("final wrap after one more wrap", tower.ids.td, &[&show("further wrap", tower.ids.deep, &[&wrap], 9)], 10);
    }
}
