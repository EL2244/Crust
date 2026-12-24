//! Derive (flat 8): tree 0, the header and the identifier of a list of keys.
use crate::class::{Category, registered_n};
use crate::hash::{Node, Trees, family, identifier};
use crate::keys::{Key, check_list, name};
use crate::mldsa::ntt;
use crate::prime::{P, Q, mul_mod, pow_mod};
use crate::{Checked, bytes_of};

/// The points of position 8,192 k + y, modulo q and modulo p.
pub fn points(position: u64) -> [u64; 2] {
    let (k, y) = (position / 8192, (position % 8192).reverse_bits() >> 51);
    [pow_mod(10, k + 1023 * y, Q), pow_mod(3, k + y * ((P - 1) / 8192), P)]
}

/// Eight columns side by side.
pub type Eight = [u64; 8];

/// A constant w modulo M with floor(2^64 w / M), which give a product modulo M with no division.
#[derive(Clone, Copy)]
pub struct Factor<const M: u64>(u64, u64);

impl<const M: u64> Factor<M> {
    fn new(w: u64) -> Self {
        Factor(w, ((u128::from(w) << 64) / u128::from(M)) as u64)
    }
    /// w^i for i < n.
    pub fn powers(w: u64, n: usize) -> Vec<Self> {
        core::iter::successors(Some(1), |&x| Some(mul_mod(x, w, M))).take(n).map(Self::new).collect()
    }
    /// w a modulo M. The quotient is short by at most 1.
    fn times(self, a: u64) -> u64 {
        let quotient = ((u128::from(a) * u128::from(self.1)) >> 64) as u64;
        least::<M>(a.wrapping_mul(self.0).wrapping_sub(quotient.wrapping_mul(M)))
    }
}

/// x modulo M for x < 2 M.
fn least<const M: u64>(x: u64) -> u64 {
    x.min(x.wrapping_sub(M))
}

/// The values of eight columns at the 8,192 points c w^brv13(y), where w has order 8,192 and roots lists w^i.
pub fn evaluate<const M: u64>(columns: &[Eight], c: u64, roots: &[Factor<M>]) -> Vec<Eight> {
    // x^8192 is c^8192 at all these points.
    let (mut v, wrap) = (vec![[0; 8]; 8192], Factor::<M>::new(pow_mod(c, 8192, M)));
    for block in columns.chunks(8192).rev() {
        for (sum, next) in v.iter_mut().zip(block) {
            *sum = core::array::from_fn(|i| least::<M>(wrap.times(sum[i]) + next[i]));
        }
    }
    for (entry, power) in v.iter_mut().zip(Factor::<M>::powers(c, columns.len().min(8192))) {
        *entry = entry.map(|x| power.times(x));
    }
    // A transform that leaves its output in the order of reversed bits.
    let mut half = 4096;
    while half >= 1 {
        for block in v.chunks_mut(2 * half) {
            let (low, high) = block.split_at_mut(half);
            for ((a, b), root) in low.iter_mut().zip(high).zip(roots.iter().step_by(4096 / half)) {
                for i in 0..8 {
                    (a[i], b[i]) = (least::<M>(a[i] + b[i]), root.times(a[i] + M - b[i]));
                }
            }
        }
        half /= 2;
    }
    v
}

/// The columns of a list: 148 modulo q and 128 modulo p, in groups of eight.
struct Columns {
    over_q: Vec<Vec<Eight>>,
    over_p: Vec<Vec<Eight>>,
}

impl Columns {
    /// Enters the rows of index i. An index with no key or a short matrix is absent.
    fn enter(&mut self, i: usize, key: Option<&Key>) {
        let present = key.and_then(|k| Some((k, k.matrix.as_ref()?)));
        let nibble = |u: usize| present.map_or(16, |(k, _)| u64::from(k.tr[u / 2] >> (4 * (u % 2)) & 15));
        let tr = ntt(core::array::from_fn(|u| if u < 128 { nibble(u) } else { 0 }));
        let put = |groups: &mut [Vec<Eight>], column: usize, values: &[u64]| {
            for l in 0..64 {
                groups[column / 8][l + 64 * i][column % 8] = values[l];
            }
        };
        for h in 0..4 {
            put(&mut self.over_q, 4 * 36 + h, &tr[64 * h..]);
        }
        let Some((key, [a, b])) = present else { return };
        for column in 0..4 * 36 {
            put(&mut self.over_q, column, &key.rows[column / 4][64 * (column % 4)..]);
        }
        for h in 0..64 {
            put(&mut self.over_p, h, &a[64 * h..]);
            put(&mut self.over_p, 64 + h, &b[64 * h..]);
        }
    }
    /// The rows at the positions 8,192 k + y, for y < 8,192. A row has one more word, which stays zero.
    fn rows(&self, k: u64, roots: &(Vec<Factor<Q>>, Vec<Factor<P>>)) -> Vec<[u64; 137]> {
        let mut rows = vec![[0; 137]; 8192];
        let mut place = |values: Vec<Eight>, at: usize, width: usize| {
            for (row, eight) in rows.iter_mut().zip(values) {
                for (i, value) in eight.into_iter().enumerate() {
                    let (bit, value) = (at + width * i, u128::from(value));
                    row[bit / 64] |= (value << (bit % 64)) as u64;
                    row[bit / 64 + 1] |= (value << (bit % 64) >> 64) as u64;
                }
            }
        };
        if k < 1023 {
            let [x, x_prime] = points(8192 * k);
            // The last four columns of the last group modulo q are zero.
            for (g, group) in self.over_q.iter().enumerate() {
                place(evaluate(group, x, &roots.0), 23 * 8 * g, 23);
            }
            for (g, group) in self.over_p.iter().enumerate() {
                place(evaluate(group, x_prime, &roots.1), 23 * 148 + 41 * 8 * g, 41);
            }
        }
        rows
    }
}

/// The node above a run of digests of this height, whose count is a power of two and whose first has this index.
fn top(trees: &Trees, mut level: Vec<Node>, height: usize, first: u64) -> Node {
    for up in 1..=level.len().ilog2() as usize {
        let node = |(j, pair): (usize, &[Node])| {
            trees.node(0, height + up, (first >> up) + j as u64, &pair[0], &pair[1])
        };
        level = level.chunks(2).enumerate().map(node).collect();
    }
    level[0]
}

/// rg. The 1,024 subtrees of height 13 are spread over the machine's threads.
fn root(trees: &Trees, columns: &Columns) -> Node {
    let order = |generator, m: u64| pow_mod(generator, (m - 1) / 8192, m);
    let roots = (Factor::powers(order(10, Q), 4096), Factor::powers(order(3, P), 4096));
    let subtree = |k: u64| {
        let hash = |(y, row): (usize, &[u64; 137])| trees.row(0, 8192 * k + y as u64, &row[..136]);
        top(trees, columns.rows(k, &roots).iter().enumerate().map(hash).collect(), 0, 8192 * k)
    };
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    let mut tops = vec![[0; 6]; 1024];
    let (each, subtree) = (tops.len().div_ceil(threads), &subtree);
    std::thread::scope(|scope| {
        for (part, nodes) in tops.chunks_mut(each).enumerate() {
            let fill = move |(i, node): (usize, &mut Node)| *node = subtree((part * each + i) as u64);
            scope.spawn(move || nodes.iter_mut().enumerate().for_each(fill));
        }
    });
    top(trees, tops, 13, 0)
}

/// The labels' words, if some label is not its own index.
fn labels(trs: &[[u8; 64]], n: usize) -> Option<Vec<u64>> {
    let mut first = std::collections::BTreeMap::new();
    let labels: Vec<usize> = (0..trs.len()).map(|i| *first.entry(&trs[i][..8]).or_insert(i)).collect();
    let mut words = vec![0; (n * trs.len()).div_ceil(64)];
    for bit in 0..n * trs.len() {
        words[bit / 64] |= (labels[bit / n] as u64 >> (bit % n) & 1) << (bit % 64);
    }
    (first.len() < trs.len()).then_some(words)
}

/// Derive(keys). It returns the identifier and the header cb.
pub fn derive(category: Category, keys: &[&[u8]]) -> Checked<(Vec<u8>, Vec<u8>)> {
    check_list(keys, 16_384)?;
    let (n, mut trs) = (registered_n(keys.len()), Vec::new());
    let zeros = |groups| vec![vec![[0; 8]; 64 << n]; groups];
    let mut columns = Columns { over_q: zeros(19), over_p: zeros(16) };
    for i in 0..1 << n {
        let key = keys.get(i).map(|k| Key::expand(k)).transpose()?;
        columns.enter(i, key.as_ref());
        trs.extend(key.map(|k| k.tr));
    }
    let (name, (labelled, list)) = (name(&trs), family(category));
    let rg = root(&Trees::new(list, &name, labelled.digest_words), &columns);
    let labels = labels(&trs, n);
    let first = keys.len() as u64 + (u64::from(labels.is_some()) << 32);
    let cb = [&[first], &name[..], &rg[..labelled.digest_words], &labels.unwrap_or_default()].concat();
    Ok((bytes_of(&identifier(&cb)), bytes_of(&cb)))
}
