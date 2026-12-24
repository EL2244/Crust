//! The rounds and tables of the opening against plain forms on scalars.
use super::kernels::tests::*;
use super::*;
use crate::boolean::tests::words;

fn prover() -> Prover {
    Prover::salted(1, &crate::outer::hash::cleared(words(1, 7).try_into().unwrap()))
}
/// Rounds on the top variables of the sum of the products of these pairs of tables. It gives the challenges.
fn rounds(pairs: &mut [(Vec<E>, Vec<E>)], count: usize, tr: &mut Prover) -> Vec<E> {
    let mut round = |_| {
        let each: Vec<(E, E)> = pairs.iter().map(|(w, f)| message(w, f)).collect();
        tr.write(each.iter().map(|x| x.0).sum());
        tr.write(each.iter().map(|x| x.1).sum());
        let r = tr.challenge();
        pairs.iter_mut().for_each(|(w, f)| (*w, *f) = (bound(w, r), bound(f, r)));
        r
    };
    (0..count).map(&mut round).collect()
}
/// A group of two oracles on five of eight column numbers, with its words.
fn group(log_msg: usize) -> (Group, Vec<u64>) {
    let oracles = vec![vec![0, 1, 2], vec![6, 4]];
    (Group { kappa: 3, log_msg, log_inv_rate: 1, queries: 1, level: 1, oracles }, words(2, 5 << log_msg))
}
/// Three claims, of which the second has no weight on column 1.
fn claims(log_msg: usize) -> Vec<Claim> {
    let mut table = drawn(3, 8);
    table[1] = E::ZERO;
    let cols = [Weights::Eq(drawn(4, 3)), Weights::Table(table), Weights::Eq(drawn(5, 3))];
    let bits = [Weights::Table(drawn(6, 64)), Weights::Eq(drawn(7, 6)), Weights::Eq(drawn(8, 6))];
    let claim = |(t, (w_col, w_bit))| Claim { w_col, w_bit, p_row: drawn(9u8 + t, log_msg), value: E::ZERO };
    (0u8..).zip(cols.into_iter().zip(bits)).map(claim).collect()
}
fn data<'a>(words: &'a [u64], claims: &'a [Claim]) -> GroupData<'a> {
    let cols: Vec<&[u64]> = words.chunks(words.len() / 5).collect();
    let cols = vec![cols[..3].to_vec(), cols[3..].to_vec()];
    GroupData { oracles: vec![], cols, claims, tables: vec![None; claims.len()] }
}

#[test]
fn top_rounds_are_those_of_the_plain_sumcheck() {
    on_pools(|| {
        for (m, count) in [(3, 2), (4, 1), (4, 4), (5, 2), (7, 3), (7, 7), (13, 2)] {
            let (w, f) = (drawn(20, 1 << m), drawn(21, 1 << m));
            let (mut plain, mut tables) = (prover(), [(w.clone(), f.clone())]);
            rounds(&mut tables, count, &mut plain);
            for first in [None, (m > 3).then_some(message(&w, &f))] {
                let (mut a, mut b, mut tr) = (blocks(&w), blocks(&f), prover());
                bind_top(&mut a, &mut b, 1 << (m - 3), count, first, &mut tr);
                assert_eq!(tr.proof, plain.proof, "{m} {count}");
                if m - count >= 3 {
                    let left = |x: &[E8]| to_scalars(&x[..1 << (m - count - 3)]);
                    assert_eq!((left(&a), left(&b)), tables[0], "{m} {count}");
                }
            }
        }
    })
}
#[test]
fn row_rounds_are_those_of_the_plain_sumcheck() {
    on_pools(|| {
        for m in [6, 8] {
            let ((g, words), claims, mu) = (group(m), claims(m), drawn(22, 3));
            let d = data(&words, &claims);
            let pair = |(c, mu): (&Claim, &E)| {
                let (cols, bits) = (c.w_col.table(), c.w_bit.table());
                let all = || g.oracles.iter().flatten().zip(d.cols.iter().flatten());
                let entry = |k: usize| all().map(|(i, x)| cols[*i] * at_bits(&x[k..=k], &bits)).sum();
                ((0..1 << m).map(|k| *mu * eq_at(&c.p_row, k)).collect(), (0..1 << m).map(entry).collect())
            };
            let (mut plain, mut tr) = (prover(), prover());
            let mut point = rounds(&mut claims.iter().zip(&mu).map(pair).collect::<Vec<_>>(), m, &mut plain);
            point.reverse();
            assert_eq!(row_rounds(&g, &d, &mu, &mut tr), point);
            assert_eq!(tr.proof, plain.proof);
        }
    })
}
#[test]
fn tables_are_completed_and_contracted() {
    let m = 7;
    let ((g, words), claims) = (group(m), claims(m));
    let table = |c: &Claim| {
        let mut t = vec![E::ZERO; 64 << g.kappa];
        for (i, x) in g.oracles.iter().flatten().zip(words.chunks(1 << m)) {
            for (k, s) in (0..1 << m).flat_map(|k| (0..64).map(move |s| (k, s))) {
                if x[k] >> s & 1 == 1 {
                    t[64 * i + s] += eq_at(&c.p_row, k)
                }
            }
        }
        t
    };
    let mut plain: Vec<Vec<E>> = claims.iter().map(table).collect();
    let mut d = data(&words, &claims);
    assert_eq!(complete_tables(&g, &mut d), plain);
    // A given part is taken as it is.
    let given = drawn(23, 128);
    plain[1][64..192].copy_from_slice(&given);
    d.tables[1] = Some((1, given));
    assert_eq!(complete_tables(&g, &mut d), plain);
    let a = drawn(24, 8);
    let sums: Vec<E> = (0..64).map(|s| (0..8).map(|c| a[c] * plain[0][64 * c + s]).sum()).collect();
    assert_eq!(col_contract(&plain[0], &a), sums);
}
