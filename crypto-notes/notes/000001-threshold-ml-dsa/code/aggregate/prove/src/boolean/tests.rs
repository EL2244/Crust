//! Tests of the kernels against plain definitions.
use super::circuit::*;
use super::commit::*;
use super::field::*;
use super::merkle::*;
use super::ntt::encode_slow;
use super::partial::*;
use super::tables::*;
use super::transcript::Prover;
use super::witness::fill_units;

/// Words of SHAKE128 under a seed.
pub(super) fn words(seed: u8, n: usize) -> Vec<u64> {
    let mut bytes = vec![0; 8 * n];
    mldsa::Xof::shake128().with(&[seed]).finish().squeeze(&mut bytes);
    bytes.as_chunks().0.iter().map(|x| u64::from_le_bytes(*x)).collect()
}
/// Two units of three rounds, on free input words at steps 6 and 7 of each lane.
pub(super) fn two_units() -> Circuit {
    let unit = |p: usize| Unit {
        t0: 3 * p,
        rc: super::keccak::RC[21..].to_vec(),
        input: core::array::from_fn(|l| WordExpr::word((l << 3) + 6 + p)),
    };
    let used = (0..25).map(|l| (l << 3, (l << 3) + 8)).collect();
    Circuit { tl: 3, units: vec![unit(0), unit(1)], gen_rows: vec![], used }
}
/// A witness of 2^n slots for two_units, of which the first 'active' hold inputs and the others zeros.
pub(super) fn filled(c: &Circuit, n: usize, active: usize) -> Witness {
    let mut w = Witness::new(n, c.log_words());
    w.active = active;
    for (k, x) in words(1, 50 * active).chunks(active).enumerate() {
        w.data[c.word(k / 2, 6 + k % 2) << n..][..active].copy_from_slice(x)
    }
    fill_units(c, 0..2, &mut w);
    w
}

#[test]
fn units_are_filled_with_keccak_rounds() {
    let c = two_units();
    let w = filled(&c, 7, 100);
    for (slot, unit) in [(0, 0), (63, 1), (99, 0)] {
        let mut state = core::array::from_fn(|l| w.get(c.word(l, 6 + unit), slot));
        mldsa::keccak::keccak_p(&mut state, 3);
        assert_eq!(state, core::array::from_fn(|l| w.get(c.word(l, 3 * unit + 2), slot)));
    }
    assert!((0..25).all(|l| w.get(c.word(l, 2), 100) == 0));
}
#[test]
#[should_panic(expected = "fewer than the circuit's")]
fn a_witness_smaller_than_its_circuit_is_refused() {
    fill_units(&two_units(), 0..2, &mut Witness::new(6, 3));
}
#[test]
fn the_partial_evaluation_sums_bits_over_slots() {
    let c = two_units();
    let w = filled(&c, 7, 128);
    let point: Vec<E> = words(2, 7 * ED).as_chunks().0.iter().map(|x| E(*x)).collect();
    let (table, eq) = (partial_eval_ranges(&w, &c.used, &point), eq_table(&point));
    for (j, s) in [(0, 0), (9, 63), (199, 17)] {
        let sum: E = (0..128).filter(|i| w.get(j, *i) >> s & 1 == 1).map(|i| eq[i]).sum();
        assert_eq!(table[64 * j + s], sum);
    }
}
pub(super) fn drawn(seed: u8, n: usize) -> Vec<E> {
    words(seed, n * ED).as_chunks().0.iter().map(|x| E(*x)).collect()
}
/// The sums of the weights on each of the 64 bits of the words.
fn by_bit(column: &[u64], eq: &[E]) -> Vec<E> {
    (0..64).map(|s| column.iter().zip(eq).filter(|(x, _)| *x >> s & 1 == 1).map(|(_, e)| *e).sum()).collect()
}
#[test]
fn a_contraction_serves_each_point_and_column() {
    for (m, count, points) in [(4, 1, 1), (7, 70, 2), (12, 3, 3), (13, 1, 2)] {
        let (data, at) = (words(5, count << m), drawn(6, points * m));
        let (cols, at) = (Vec::from_iter(data.chunks(1 << m)), Vec::from_iter(at.chunks(m)));
        let plain = |p: &&[E]| Vec::from_iter(cols.iter().flat_map(|c| by_bit(c, &eq_table(p))));
        assert!(contract(&cols, &at) == Vec::from_iter(at.iter().map(plain)), "{m} {count} {points}");
    }
}
#[test]
fn a_uniform_tail_counts_with_the_sum_of_its_weights() {
    for (n, head) in [(7, 0), (7, 64), (12, 2048), (12, 2112), (12, 4096)] {
        let (mut w, point) = (Witness::new(n, 3), drawn(7, n));
        w.data[..8 << n].copy_from_slice(&words(8, 8 << n));
        for column in w.data[..8 << n].chunks_mut(1 << n) {
            let last = column[(1 << n) - 1];
            column[head..].fill(last)
        }
        let mut table = vec![E::ONE; 64 << 3];
        partial_eval_ranges_into_head(&w, &[(5, 8), (1, 3)], &point, head, &mut table);
        for (j, found) in table.chunks(64).enumerate() {
            let due =
                if [0, 3, 4].contains(&j) { vec![E::ONE; 64] } else { by_bit(w.col(j), &eq_table(&point)) };
            assert!(found == due, "{n} {head} {j}");
        }
    }
}
#[test]
fn tables_on_all_threads_are_the_plain_ones() {
    for m in [0, 5, 6, 9, 13] {
        let (point, mut v) = (drawn(9, m), drawn(10, 1 << m));
        let eq = eq_table(&point);
        assert!(
            par_eq_table(&point) == eq && mle(&v, &point) == v.iter().zip(&eq).map(|(a, b)| *a * *b).sum()
        );
        let before = v.clone();
        batch_inv(&mut v);
        assert!(v.iter().zip(before).all(|(a, b)| *a * b == E::ONE));
    }
}
/// Each way to commit gives the tree over the rows of the plain encoder, and opens its rows and paths.
#[test]
fn commitments_are_trees_over_the_plain_code() {
    let salt = crate::outer::hash::cleared(words(3, 7).try_into().unwrap());
    let tag = Tag { level: 1, salt, start: None };
    for (ncols, log_msg, log_inv_rate) in [(3, 6, 2), (5, 12, 1), (63, 10, 2), (39, 12, 2)] {
        let shape = OracleShape { ncols, log_msg, log_inv_rate, level: 1 };
        let message = words(4, ncols << log_msg);
        let cols: Vec<&[u64]> = message.chunks(1 << log_msg).collect();
        let code: Vec<Vec<u64>> = cols.iter().map(|x| encode_slow(x, log_inv_rate)).collect();
        let rows: Vec<Vec<u64>> =
            (0..1 << shape.log_len()).map(|m| code.iter().map(|x| x[m]).collect()).collect();
        let mut levels =
            vec![hash_many_salted(leaf_tag(1), &salt, &rows.iter().map(|x| &x[..]).collect::<Vec<_>>())];
        for h in 1..=shape.log_len() - 2 {
            let up = levels[h - 1].chunks(2).enumerate().map(|(i, x)| node_at(tag, h, i, &x.concat()));
            levels.push(up.collect())
        }
        let at = [0, 77, (1 << shape.log_len()) - 1];
        let path = |m: usize| (0..shape.log_len() - 2).flat_map(|h| levels[h][(m >> h) ^ 1]).collect();
        let opened: Vec<u64> = at.iter().flat_map(|m| [rows[*m].clone(), path(*m)].concat()).collect();
        for way in [commit, commit_banded] {
            let oracle = way(&cols, Salted(shape, salt, None));
            assert_eq!(oracle.cap(2), levels.last().unwrap().concat());
            let mut tr = Prover::salted(1, &salt);
            oracle.open_paths(&at, 2, &mut tr);
            assert_eq!(tr.proof, opened);
        }
    }
}
#[test]
#[should_panic(expected = "log_msg at least 6")]
fn a_column_of_fewer_than_64_words_is_refused() {
    let shape = OracleShape { ncols: 1, log_msg: 5, log_inv_rate: 1, level: 1 };
    commit(&[&[0; 32]], Salted(shape, [0; 7], None));
}
/// From 2^20 rows on, a plan looks for zero rows at the ends of chunks and then takes larger chunks. From 16
/// threads on, it works on two bands at once.
#[test]
fn long_columns_give_one_tree_with_and_without_zero_rows() {
    let shape = OracleShape { ncols: 33, log_msg: 20, log_inv_rate: 1, level: 1 };
    let mut message = words(11, 33 << 20);
    for zeros in [false, true] {
        if zeros {
            message.chunks_mut(1 << 10).for_each(|chunk| chunk[768..].fill(0))
        }
        let cols: Vec<&[u64]> = message.chunks(1 << 20).collect();
        let opened = |way: fn(&[&[u64]], Salted) -> ProverOracle, threads| {
            rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap().install(|| {
                let (oracle, mut tr) = (way(&cols, Salted(shape, [0; 7], None)), Prover::salted(1, &[0; 7]));
                oracle.open_paths(&[0, 1000, (1 << 21) - 1], 2, &mut tr);
                (oracle.cap(2), tr.proof)
            })
        };
        let want = opened(commit_banded, 8);
        assert!(opened(commit, 8) == want && opened(commit, 16) == want, "zeros {zeros}")
    }
}
