//! files DIR [NAME..] : writes the circuit files, or the named ones, and prints their sizes. For the Lean check it also writes the columns, slots and hints of each circuit, the start words and both block triples.
use crate::{circuits::*, gadgets::*, hash::*, registry::*};
use prover::hash::{start, Use};
use prover::{block, wide::triple as wide};
use std::fmt::Write;

pub fn read(path: &str) -> Vec<u64> {
    std::fs::read(path).expect(path).chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}
fn list<T: ToString>(v: impl IntoIterator<Item = T>) -> String {
    v.into_iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")
}
/// Our names for the tags, in the order of the Lean model.
const LEAN: &str = "idle hd pk cm pad fb mk nf sp ou rk fm fcw dg fee au af ak c c0 msg pol kl kn as aw ch nd list jn bn s0 sq st ep bk bt zeta z2 rl rn wd hv cg on ys yf yl em ez zb";
/// For each row, the rows of A, B and C as masks of 2^14 bits; place 256 i + j is bit i of word j of the block.
fn triple(apply: impl Fn(usize) -> [Vec<u64>; 3]) -> Vec<u64> {
    let mut m = vec![0; 3 * 256 << 14];
    for w in 0..256 {
        for (k, v) in apply(w).iter().enumerate() {
            for (r, x) in v.iter().enumerate() {
                for i in (0..64).filter(|i| x >> i & 1 == 1) {
                    m[256 * (3 * r + k) + 4 * i + w / 64] |= 1 << (w % 64);
                }
            }
        }
    }
    m
}
pub fn main() {
    let dir = std::env::args().nth(2).expect("DIR");
    std::fs::create_dir_all(&dir).unwrap();
    let put = |f: &str, b: &[u8]| std::fs::write(format!("{dir}/{f}"), b).unwrap();
    let (g, names) = (cfg(), std::env::args().skip(3).collect::<Vec<_>>());
    let some: Vec<_> = g.specs.iter().filter(|s| names.is_empty() || names.iter().any(|n| n == s.name)).cloned().collect();
    let (mut lines, mut total, mut rows, mut starts) = (String::new(), 0, [0; 2], vec![Z; 128]);
    for (s, (ci, w)) in some.iter().zip(lay_some(&g, &some)) {
        let (im, sh) = (image(&ci), &s.shape);
        put(&format!("{}.bin", s.name), by(&im));
        total += 8 * im.len();
        // runs of rows that express the relation
        let (mut runs, mut at, mut all) = (vec![], 0, [0; 3]);
        for (m, from) in std::iter::repeat_n((&ci.rep, w.frame[0]), 1 << ci.kb).chain([(&ci.top, w.frame[1])]) {
            for (k, s) in [3, 0, S_DC].into_iter().enumerate() {
                let n = m[s].ptr.len();
                runs.extend([at + from[k], n - from[k]]);
                (at, all[k]) = (at + n, all[k] + n);
                rows[0] += n - from[k];
            }
        }
        rows[1] += at;
        let ports = w
            .ports
            .iter()
            .zip(&s.slots)
            .map(|(p, n)| format!("{} {} {}", list(p), g.get(n[0]).id, list(n.iter().map(|n| g.get(n).id))))
            .collect::<Vec<_>>()
            .join(",");
        writeln!(
            lines,
            "{}|{}|{}|{}|{}|{ports}|{at}|{}|{}",
            s.name,
            s.id,
            list(&w.kid),
            list(&w.out),
            list(&w.marks),
            list(&runs),
            list(&w.calls)
        )
        .unwrap();
        starts[66 + s.id as usize] = start(Use::Step, 1, 0, &sh.digest());
        println!(
            "{}: id {}, {} of {} blocks ({} in the relation), {} linear, {} product and {} dot rows of {}, file {} bytes",
            s.name,
            s.id,
            w.blocks,
            sh.cap() - sh.zb() - 1,
            w.calls.len(),
            all[0],
            all[1],
            all[2],
            1 << sh.ng(),
            8 * im.len()
        )
    }
    for (i, t) in LEAN.split(' ').enumerate() {
        starts[i] = cv(t)
    }
    (starts[64], starts[65]) = (start(Use::Header, 0, 0, &Z), IVW);
    put("lines.txt", lines.as_bytes());
    put("starts.txt", format!("{}\n{}\n", list(crate::signer192::id()), list(starts.concat())).as_bytes());
    if !names.is_empty() {
        return;
    }
    let bits = |w: usize| move |y: usize| ((y & 255 == w) as u64) << (y >> 8);
    put("narrow.mat", by(&triple(|w| block::apply(bits(w), |a, b| a ^ b))));
    put("wide.mat", by(&triple(|w| wide::apply(bits(w), |a, b| a ^ b))));
    println!("files {:.0} MiB; {} of {} glue rows express the relations", total as f64 / 1048576., rows[0], rows[1])
}
#[cfg(test)]
mod tests {
    /// Every tag of the Lean model starts from the word of the design's tag of that name.
    #[test]
    fn tags_are_those_of_the_lean_model() {
        let text = include_str!("../../../../../lean/systems/prime-lean-checks/LinkStatement/CallFraming.lean");
        let list = text.split("def tags : List Tag := [").nth(1).unwrap().split(']').next().unwrap();
        let renamed = [("kd", "idle"), ("sg", "as"), ("wk", "aw")];
        let names = list.split(',').map(|t| t.trim().trim_start_matches('.'));
        assert!(names.map(|t| renamed.iter().find(|r| r.0 == t).map_or(t, |r| r.1)).eq(super::LEAN.split(' ')));
        let words: std::collections::HashSet<_> = super::LEAN.split(' ').map(crate::gadgets::cv).collect();
        assert_eq!(words.len(), super::LEAN.split(' ').count());
    }
}
