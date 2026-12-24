//! Each layer of the product trees needs a map of its own: a cheat that one map for two layers would pass.
#![cfg(feature = "gf128")]
include!("kit/name.rs");

use flat_verify::e::{E, eq_eval, mle};
use flat_verify::link::tree::{Level, dense};
use flat_verify::transcript::{Map, Reader, down};
use flat_verify::{Check, Refusal};

/// Zero nonces. A failed nonce shows only at the end of a proof, which these tests do not reach.
const NONCES: [u64; 8] = [0; 8];

fn reader(proof: &[u64]) -> Reader<'_> {
    Reader::over(198, &[1], 64 * NONCES.len(), proof).unwrap()
}
/// The products of A tables, entry by entry.
fn products(children: &[Vec<E>]) -> Vec<E> {
    (0..children[0].len()).map(|x| children.iter().map(|f| f[x]).product()).collect()
}
/// A prover that draws as the verifier does.
struct Prover<'a>(Reader<'a>, Vec<u64>);
impl Prover<'_> {
    fn send(&mut self, words: &[u64]) {
        self.0.absorb(words);
        self.1.extend(words)
    }
    /// The true rounds of a layer under a map, on a point of three row coordinates and then the position. Gives the
    /// claim after them, and the children at the new point.
    fn rounds(&mut self, map: Map, children: &[Vec<E>], point: &mut [E], value: E) -> (E, Vec<E>) {
        let (mut claim, mut open) = (map.of(value), Vec::from_iter((3..point.len()).chain([2, 1, 0])));
        while !open.is_empty() {
            let k = open.remove(0);
            let mut sum = vec![E::ZERO; children.len() + 1];
            for x in 0..1 << open.len() {
                let mut at = point.to_vec();
                open.iter().enumerate().for_each(|(j, i)| at[*i] = E::from_k(x >> j & 1));
                let mut term = vec![open.iter().map(|i| eq_eval(&[point[*i]], &[at[*i]])).product()];
                for f in children {
                    let [low, high] = [E::ZERO, E::ONE].map(|end| {
                        at[k] = end;
                        mle(f, &at)
                    });
                    term.push(E::ZERO);
                    for d in (0..term.len()).rev() {
                        term[d] = term[d] * low + if d > 0 { term[d - 1] * (low + high) } else { E::ZERO }
                    }
                }
                sum.iter_mut().zip(term).for_each(|(s, t)| *s += t)
            }
            let sum = Vec::from_iter(sum.into_iter().map(|c| map.of(c)));
            self.send(&Vec::from_iter(sum[1..].iter().flat_map(|c| down(*c))));
            let r = self.0.draw_e();
            claim += sum[1..].iter().rev().fold(E::ZERO, |v, c| (v + *c) * r)
                + point[k] * sum[1..].iter().copied().sum();
            point[k] = r
        }
        (claim, children.iter().map(|f| mle(f, point)).collect())
    }
    /// Sends the children, and gives the next point and claim.
    fn join(&mut self, children: &[E], point: &[E]) -> (Vec<E>, E) {
        self.send(&Vec::from_iter(children.iter().flat_map(|c| c.0)));
        let join = self.0.draw_es(children.len() / 2);
        ([&point[..3], &join, &point[3..]].concat(), mle(children, &join))
    }
}
/// Eight trees of height 3, with a root claim that is off by the gap. The prover moves the gap into the kernel of the
/// first map. Gives whether both layers hold under the maps that it used, and the verdict of the verifier.
fn run(gap: E, again: bool) -> (bool, Result<(), Refusal>) {
    let value = |i: u64| E([i, i * i + 1, 7 * i, i ^ 0x55]).pow(5);
    let leaves = Vec::from_iter((0..4).map(|b| Vec::from_iter((0..16).map(|x| value(16 * b + x + 2)))));
    let middle = Vec::from_iter(products(&leaves).chunks(8).map(<[E]>::to_vec));
    let mut p = Prover(reader(&NONCES), NONCES.to_vec());
    let row = p.0.draw_es(3);
    let root = mle(&products(&middle), &row) + gap;
    let (first, mut point) = (p.0.draw_map(), row.clone());
    let (claim, mut two) = p.rounds(first, &middle, &mut point, root);
    let kernel = value(1) + first.of(value(1));
    two[0] = two[0] + kernel * first.of(gap) * first.of(kernel * two[1]).inv();
    let holds = first.of(two[0] * two[1]) == claim;
    let (mut point, next) = p.join(&two, &point);
    let fresh = p.0.draw_map();
    let second = if again { first } else { fresh };
    let (claim, four) = p.rounds(second, &leaves, &mut point, next);
    let holds = holds && second.of(four.iter().copied().product()) == claim;
    let (point, end) = p.join(&four, &point);
    let mut tr = reader(&p.1);
    let row = tr.draw_es(3);
    let verdict = dense(&mut tr, 3, Level { row, position: vec![], value: root }).map(|level| {
        assert_eq!(([level.row, level.position].concat(), level.value), (point, end));
    });
    (holds, verdict)
}

#[test]
fn a_gap_in_the_kernel_of_one_map_meets_the_next() {
    assert_eq!(run(E::ZERO, false), (true, Ok(())));
    let gap = E([3, 1, 4, 1]);
    assert_eq!(run(gap, true), (true, Err(Refusal(Check::Layer))));
    assert_eq!(run(gap, false), (false, Err(Refusal(Check::Layer))));
}
