//! Random chains against a plain set: against_set [BLOCKS] [SEED].
//! A holder, a pruned check and a BTreeSet with its own hashing must agree on every block.
use base::Rng;
use sc_trie::*;
use std::collections::BTreeSet;

type Bytes = [u8; 32];

/// Big-endian bytes, so that the order of the set is the order of paths.
fn be(k: &Dg) -> Bytes {
    let mut b: Bytes = base::bytes(k).try_into().unwrap();
    b.reverse();
    b
}

/// The definition of R, on the blake3 crate.
fn reference(keys: &[Bytes], d: usize, key: &Bytes) -> Bytes {
    match keys {
        [] => [0; 32],
        [k] => {
            let mut le = *k;
            le.reverse();
            *blake3::keyed_hash(key, &le).as_bytes()
        }
        _ => {
            let m = keys.partition_point(|k| k[d / 8] >> (7 - d % 8) & 1 == 0);
            let both = [reference(&keys[..m], d + 1, key), reference(&keys[m..], d + 1, key)].concat();
            *blake3::keyed_hash(key, &both).as_bytes()
        }
    }
}

/// A fresh key, often sharing a prefix of random length with a known one.
fn draw(g: &mut Rng, known: &[Dg]) -> Dg {
    let mut k = g.dg();
    if !known.is_empty() && g.below(3) == 0 {
        let (o, len) = (known[g.below(known.len() as u64) as usize], g.below(256) as usize);
        for i in 0..=len {
            let (w, m) = (3 - i / 64, 1u64 << (63 - i % 64));
            k[w] = k[w] & !m | (o[w] ^ if i == len { m } else { 0 }) & m;
        }
    }
    k
}

fn junk(g: &mut Rng, w: &Witness) -> Witness {
    let mut x = w.clone();
    let n = x.parts.len() + x.top.is_some() as usize;
    let i = g.below(n as u64) as usize;
    let kind = g.below(5);
    if kind == 2 && i < x.parts.len() {
        x.parts.remove(i);
        return x;
    }
    let f = if i < x.parts.len() { &mut x.parts[i] } else { x.top.as_mut().unwrap() };
    match kind {
        0 => f.truncate(g.below(f.len() as u64) as usize),
        1 => f.extend(base::bytes(&g.dg())),
        _ => {
            let j = g.below(8 * f.len() as u64) as usize;
            f[j / 8] ^= 1 << (j % 8)
        }
    }
    x
}

fn main() {
    let arg = |i: usize, d: u64| std::env::args().nth(i).map_or(d, |s| s.parse().unwrap());
    let (blocks, mut g) = (arg(1, 140_000), Rng::new(arg(2, 1)));
    let key = blake3::derive_key("pq shielded testnr", b"");
    let (mut valid, mut invalid, mut reorgs, mut deepest, mut junks, mut stales, mut below) = (0, 0, 0, 0, 0, 0, 0);
    let mut prefixes = [false; 256];
    let mut done = 0;
    while done < blocks {
        // One chain: at most 400 blocks, with a page size of its own.
        let mut h = Holder::new([2, 3, 8, 64][g.below(4) as usize]);
        let (mut set, mut chain, mut roots) = (BTreeSet::new(), Vec::<Vec<Dg>>::new(), vec![Z]);
        let (mut known, mut last) = (Vec::<Dg>::new(), None::<Witness>);
        for _ in 0..400.min(blocks - done) {
            done += 1;
            if g.below(25) == 0 && !chain.is_empty() {
                let cap = if g.below(8) == 0 { 137 } else { 4 };
                let depth = 1 + g.below(cap.min(chain.len() as u64)) as usize;
                for b in chain.drain(chain.len() - depth..).rev() {
                    h.undo(&b);
                    b.iter().for_each(|k| assert!(set.remove(&be(k))));
                }
                roots.truncate(chain.len() + 1);
                (reorgs, deepest) = (reorgs + 1, deepest.max(depth));
                assert_eq!(h.root(), *roots.last().unwrap());
            }
            let n = if g.below(40) == 0 { 60 + g.below(90) } else { g.below(5) };
            let mut keys = vec![];
            for _ in 0..n {
                let k = draw(&mut g, &known);
                known.push(k);
                keys.push(k);
            }
            // Keys of undone blocks come back, and filed keys are tried again.
            if !known.is_empty() && g.below(4) == 0 {
                keys.push(known[g.below(known.len() as u64) as usize]);
            }
            for k in &keys {
                if g.below(2) == 0 {
                    assert_eq!(h.enter(k), !set.contains(&be(k)));
                }
            }
            let mut next = set.clone();
            let fresh = keys.iter().fold(true, |ok, k| next.insert(be(k)) && ok);
            let all: Vec<Bytes> = next.iter().copied().collect();
            let truth: Dg = base::words(&reference(&all, 0, &key)).try_into().unwrap();
            let claimed = if g.below(12) == 0 { [g.dg(), h.root(), Z][g.below(3) as usize] } else { truth };
            let good = fresh && claimed == truth;
            let (old, w) = (h.root(), h.witness(&keys));
            let distinct = sorted(&keys).windows(2).all(|p| p[0] != p[1]);
            assert_eq!(check(&old, &claimed, &keys, &w), if good { Verdict::Valid } else { Verdict::Invalid });
            assert_eq!(h.root_after(&keys), fresh.then_some(truth));
            if distinct && !keys.is_empty() {
                let x = junk(&mut g, &w);
                assert_eq!(check(&old, &claimed, &keys, &x), Verdict::Junk);
                junks += 1;
                if let Some(s) = last.as_ref().filter(|s| **s != w) {
                    assert_eq!(check(&old, &claimed, &keys, s), Verdict::Junk);
                    stales += 1;
                }
                if g.below(10) == 0 && !chain.is_empty() {
                    let at = chain.len() - 1 - g.below(chain.len().min(128) as u64) as usize;
                    let x = h.witness_below(&chain[at..], &keys);
                    let mut c = Check::new(&roots[at], &keys);
                    assert!(x.top.as_ref().is_none_or(|t| c.top(t)) && x.parts.iter().all(|p| c.part(p)));
                    assert_eq!(h.root(), old);
                    below += 1;
                }
            }
            if good {
                assert!(h.apply(&keys));
                all.windows(2).for_each(|p| prefixes[(0..256).find(|d| (p[0][d / 8] ^ p[1][d / 8]) >> (7 - d % 8) & 1 == 1).unwrap()] = true);
                (set, valid) = (next, valid + 1);
                chain.push(keys);
                roots.push(truth);
            } else {
                assert!(fresh || !h.apply(&keys));
                invalid += 1;
            }
            assert_eq!((h.root(), h.len()), (*roots.last().unwrap(), set.len()));
            last = Some(w);
        }
    }
    println!("blocks {done}: valid {valid}, invalid {invalid}, no disagreement");
    println!("reorganizations {reorgs}, deepest {deepest}");
    println!("junk witnesses {junks}, stale witnesses {stales}, witnesses for a parent below the tip {below}");
    println!("lengths of a shared prefix that occurred: {} of 256", prefixes.iter().filter(|x| **x).count());
}
