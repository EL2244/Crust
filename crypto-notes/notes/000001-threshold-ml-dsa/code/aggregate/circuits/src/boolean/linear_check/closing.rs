//! Evaluates the table `T` and its constants `Kc` (specs/aggregate-inner-proof.md, section 8).
//! `table_at` gives the value that the first claim leaving the closing rounds must have (section 10).
//! `selector` gives `sel`, the sum of `eq(r, j)` over the slots `j < s`.
//! A row point is `(b', c, idx)`, lowest first, where `c = 0` names expression `e` of generic row `g`
//! at `idx = 8 g + e`, and `c = 1` names input `l` of unit `u` at `idx = 32 u + l`.
//! A column point is `(p_j, p_s)`: the word coordinates, then the six bit coordinates.
use super::*;
/// The count of `idx` coordinates, enough for `8 g + e` over the generic rows and `32 u + l` over the units.
pub fn bits(c: &Circuit) -> usize {
    let lg = |n: usize| n.max(1).next_power_of_two().trailing_zeros() as usize;
    (3 + lg(c.gen_rows.len())).max(5 + lg(c.units.len()))
}
/// Returns `sel`, the sum of `eq(r, j)` over `j < s`, or one when `s` is at least 2 to the power `r.len()`.
pub fn selector(r: &[E], s: usize) -> E {
    if s >> r.len() != 0 {
        return E::ONE;
    }
    let (mut p, mut a) = (E::ONE, E::ZERO);
    for k in (0..r.len()).rev() {
        if s >> k & 1 == 1 {
            a += p * (E::ONE + r[k]);
            p *= r[k]
        } else {
            p *= E::ONE + r[k]
        }
    }
    a
}
/// Lists each expression that has a term or a constant, with its row index `c + 2 idx`.
/// The flag is set where the expression's position is public, so its constant belongs to the message table.
fn exprs<'a>(c: &'a Circuit, public: &[(usize, usize)]) -> Vec<(usize, &'a WordExpr, bool)> {
    let nu = c.units.len();
    let g = c.gen_rows.iter().enumerate().flat_map(|(g, r)| {
        [&r.a1, &r.b1, &r.c1, &r.a2, &r.b2, &r.c2]
            .into_iter()
            .enumerate()
            .map(move |(e, x)| (2 * (8 * g + e), x, (nu + g, e)))
    });
    let u =
        c.units.iter().enumerate().flat_map(|(u, x)| {
            x.input.iter().enumerate().map(move |(l, x)| (1 + 2 * (32 * u + l), x, (u, l)))
        });
    g.chain(u)
        .filter(|x| x.1.konst != 0 || !x.1.terms.is_empty())
        .map(|(i, x, p)| (i, x, public.contains(&p)))
        .collect()
}
/// Calls `f` on the index of each set bit of `m`, lowest first.
fn each_bit(mut m: u64, mut f: impl FnMut(usize)) {
    while m != 0 {
        f(m.trailing_zeros() as usize);
        m &= m - 1
    }
}
/// The `eq` tables of a column point: `es` over the bit coordinates and `ej` over the word coordinates.
struct At {
    es: Vec<E>,
    ej: Vec<E>,
}
impl At {
    fn new(p_s: &[E], p_j: &[E]) -> Self {
        Self { es: eq_table(p_s), ej: eq_table(p_j) }
    }
}
/// For each expression, gives its row index, `T`, `Kc` and its public constant, with `b'` bound to `rs`.
/// The column is bound to `at`. A public constant goes to the last value and leaves `Kc` zero.
fn bound(ex: &[(usize, &WordExpr, bool)], at: &At, rs: &[E]) -> Vec<(usize, E, E, E)> {
    let q = eq_table(rs);
    let bs = BitSum::new(&q);
    let mut rot: HashMap<(u64, u8), E> = HashMap::default();
    ex.iter()
        .map(|(i, x, public)| {
            let mut a = EAcc::default();
            for t in &x.terms {
                match *t {
                    // A rotation puts bit s of the word on b' = (s + r) mod 64; its sum depends only on the
                    // mask and r.
                    Term::Rot { word, mask, rot: r } => a.add_prod(
                        at.ej[word as usize],
                        *rot.entry((mask, r)).or_insert_with(|| {
                            let mut d = EAcc::default();
                            each_bit(mask, |s| d.add_prod(at.es[s], q[(s + r as usize) & 63]));
                            d.reduce()
                        }),
                    ),
                    // A spread puts the one named bit of the word on each b' in the mask.
                    Term::Spread { word, bit, mask } => {
                        a.add_prod(at.ej[word as usize] * at.es[bit as usize], bs.get(mask))
                    }
                }
            }
            let k = bs.get(x.konst);
            if *public { (*i, a.reduce(), E::ZERO, k) } else { (*i, a.reduce(), k, E::ZERO) }
        })
        .collect()
}
/// Returns `(1 + lambda) T~(row, col) + lambda eq(col, 0) Kc~(row)`, the value of the first leaving claim.
/// `row` is `(b', c, idx)` and `col` is `(p_j, p_s)`. It panics if their lengths do not fit the circuit.
pub fn table_at(c: &Circuit, public: &[(usize, usize)], row: &[E], col: &[E], lambda: E) -> E {
    let lj = c.log_words();
    assert!(row.len() == 7 + bits(c) && col.len() == lj + 6);
    // The row index of an expression is c + 2 idx, so c is the lowest of these coordinates.
    let q = eq_table(&row[6..]);
    let (mut t, mut k) = (EAcc::default(), EAcc::default());
    for (i, a, b, _) in bound(&exprs(c, public), &At::new(&col[lj..], &col[..lj]), &row[..6]) {
        t.add_prod(q[i], a);
        k.add_prod(q[i], b);
    }
    (E::ONE + lambda) * t.reduce() + lambda * col.iter().map(|x| E::ONE + *x).product::<E>() * k.reduce()
}
