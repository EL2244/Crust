//! inner_faults: honest proofs, false statements, altered tables and altered proofs, for H and Sv.
use inner::format::*;
use inner::relation::satisfied;
use inner::toy::{chain, quads, reads};
use inner::tree::{nullifier, trail_step};
use inner::{prove, verify, Format, Table};

fn accepted(f: &Format, t: &Table) -> bool {
    verify(f, &t.statement, &prove(f, t).unwrap())
}
fn main() {
    let pk = [5, 6, 7, 8];
    let keys = quads(1, 3);
    let trees = chain(&pk, 40, 300, &[(30, nullifier(&keys[1], 30))]);
    let hist = trees[39].record;
    for (name, f) in [("H", Format::history(pk)), ("Sv", Format::service(pk))] {
        let sv = f.service_kind();
        // a run for the nullifiers of key k from epoch 39 down to lo; the read of a present value takes the gap below it
        let run = |t: &mut Table, port: usize, k: usize, lo: u64| {
            let epochs = || (lo..40).rev();
            let r = epochs().map(|e| {
                let g = nullifier(&keys[k], e);
                trees[e as usize]
                    .read(&g)
                    .unwrap_or_else(|| trees[e as usize].read(&[g[0].wrapping_sub(1), g[1], g[2], g[3]]).unwrap())
            });
            let r: Vec<_> = r.collect();
            if sv {
                let end = t.service_run(&f, port, &epochs().map(|e| nullifier(&keys[k], e)).collect::<Vec<_>>(), &r);
                assert_eq!(end, epochs().fold(K0, |c, e| trail_step(&c, &nullifier(&keys[k], e), e)));
            } else {
                t.key_run(&f, port, keys[k], &r);
            }
        };
        let table = |k: usize, lo: u64| {
            let mut t = Table::new(&f, hist);
            run(&mut t, 5, 2, 37);
            run(&mut t, 2, k, lo);
            run(&mut t, 0, 2, 38);
            t
        };
        let case = |what: &str, t: &Table, want: bool| {
            let got = accepted(&f, t);
            assert_eq!((got, satisfied(&f, t)), (want, want), "{name} {what}");
            println!("{name}: {what}: {}", if got { "accepted" } else { "refused" });
        };
        assert!(reads(&trees, 20, |e| nullifier(&keys[1], e)).is_none());
        case("honest", &table(0, 20), true);
        case("honest, back to epoch 0", &table(0, 0), true);
        case("honest, note born after a spend under its key", &table(1, 31), true);
        case("no lines", &Table::new(&f, hist), true);
        case("a value that is in its tree", &table(1, 20), false);
        let edit = |what: &str, k: usize, lo: u64, g: &dyn Fn(&mut Table)| {
            let mut t = table(k, lo);
            g(&mut t);
            case(what, &t, false);
        };
        edit("  with the last borrow set", 1, 20, &|t| t.line(12)[BORROWS + 7] |= 1 << 63);
        edit("  on a dead line", 1, 20, &|t| t.line(12)[FL] ^= 1 << LIVE);
        edit("  skipped", 1, 20, &|t| {
            let w = t.width;
            t.words.drain(12 * w..13 * w);
            t.words.extend(vec![0; w]);
        });
        edit("a port that claims an earlier epoch", 1, 31, &|t| t.statement.ports[2].lo = 20);
        edit("a port with another key or trail", 0, 20, &|t| t.statement.ports[2].chi[3] ^= 1);
        edit("a port in use without a run", 0, 20, &|t| t.statement.ports[7] = t.statement.ports[2]);
        edit("another history", 0, 20, &|t| t.statement.hist = trees[38].record);
        edit("a run without an end", 0, 20, &|t| t.line(22)[EN] = 0);
        // one bit of each word of a line in the middle of a run
        let base = table(0, 20);
        let (mut refused, mut free) = (0, vec![]);
        for w in 0..f.words() {
            let mut t = base.clone();
            t.line(10)[w] ^= 1 << (quads(w as u64, 1)[0][0] % 64);
            let ok = accepted(&f, &t);
            assert_eq!(ok, satisfied(&f, &t), "word {w}");
            if ok {
                free.push(w)
            } else {
                refused += 1
            }
        }
        println!(
            "{name}: one bit flipped in each word of a line: {refused} refused, {} accepted and still meeting the constraints",
            free.len()
        );
        let p = prove(&f, &base).unwrap();
        let passed = (0..p.len()).filter(|&i| {
            let mut q = p.clone();
            q[i] ^= 1 << (i * 7 % 64);
            verify(&f, &base.statement, &q)
        });
        println!("{name}: one bit flipped in each of the proof's {} words: {} accepted", p.len(), passed.count());
        println!(
            "{name}: a word more or less: {}",
            verify(&f, &base.statement, &p[..p.len() - 1]) | verify(&f, &base.statement, &[&p[..], &[0]].concat())
        );
    }
}
