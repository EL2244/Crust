//! Sums and dot products, over the integers and modulo a number.

use super::super::spec::kernels::dot;
use super::super::spec::sum;
use super::bits::lemma_sum_ext;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// Terms that are zero add nothing.
pub(crate) proof fn lemma_sum_zero_tail(d: nat, n: nat, f: spec_fn(int) -> int)
    requires
        d <= n,
        forall|k: int| d <= k < n ==> #[trigger] f(k) == 0,
    ensures
        sum(n, f) == sum(d, f),
    decreases n,
{
    if d < n {
        lemma_sum_zero_tail(d, (n - 1) as nat, f);
    }
}

/// A sum of `n` terms that are 0 or 1 is from 0 to `n`.
pub(crate) proof fn lemma_sum_count(n: nat, f: spec_fn(int) -> int)
    requires
        forall|k: int| 0 <= k < n ==> 0 <= #[trigger] f(k) <= 1,
    ensures
        0 <= sum(n, f) <= n,
    decreases n,
{
    if n > 0 {
        lemma_sum_count((n - 1) as nat, f);
    }
}

/// The sum of `f + g`.
pub(crate) proof fn lemma_sum_add(n: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int, h: spec_fn(int) -> int)
    requires
        forall|k: int| 0 <= k < n ==> #[trigger] h(k) == f(k) + g(k),
    ensures
        sum(n, h) == sum(n, f) + sum(n, g),
    decreases n,
{
    if n > 0 {
        lemma_sum_add((n - 1) as nat, f, g, h);
    }
}

/// The sum of `c f`.
pub(crate) proof fn lemma_sum_scale(n: nat, c: int, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires
        forall|k: int| 0 <= k < n ==> #[trigger] g(k) == c * f(k),
    ensures
        sum(n, g) == c * sum(n, f),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_sum_scale(m, c, f, g);
        let (x, y) = (sum(m, f), f(m as int));
        assert(c * (x + y) == c * x + c * y) by (nonlinear_arith);
    } else {
        assert(c * 0 == 0);
    }
}

/// Sums and differences of numbers that agree modulo `m` agree modulo `m`.
pub(crate) proof fn lemma_add_cong(a: int, a2: int, b: int, b2: int, m: int)
    requires
        0 < m,
        a % m == a2 % m,
        b % m == b2 % m,
    ensures
        (a + b) % m == (a2 + b2) % m,
        (a - b) % m == (a2 - b2) % m,
{
    lemma_add_mod_noop(a, b, m);
    lemma_add_mod_noop(a2, b2, m);
    lemma_sub_mod_noop(a, b, m);
    lemma_sub_mod_noop(a2, b2, m);
}

/// Products of numbers that agree modulo `m` agree modulo `m`.
pub(crate) proof fn lemma_mul_cong(a: int, a2: int, b: int, b2: int, m: int)
    requires
        0 < m,
        a % m == a2 % m,
        b % m == b2 % m,
    ensures
        (a * b) % m == (a2 * b2) % m,
{
    lemma_mul_mod_noop(a, b, m);
    lemma_mul_mod_noop(a2, b2, m);
}

/// Sums of terms that agree modulo `m` agree modulo `m`.
pub(crate) proof fn lemma_sum_cong(n: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int, m: int)
    requires
        0 < m,
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) % m == g(k) % m,
    ensures
        sum(n, f) % m == sum(n, g) % m,
    decreases n,
{
    if n > 0 {
        let j = (n - 1) as nat;
        lemma_sum_cong(j, f, g, m);
        lemma_add_cong(sum(j, f), sum(j, g), f(j as int), g(j as int), m);
    }
}

/// Dot products of vectors that agree modulo `m` agree modulo `m`.
pub(crate) proof fn lemma_dot_cong(
    n: nat,
    x: spec_fn(int) -> int,
    x2: spec_fn(int) -> int,
    y: spec_fn(int) -> int,
    y2: spec_fn(int) -> int,
    m: int,
)
    requires
        0 < m,
        forall|k: int| 0 <= k < n ==> #[trigger] x(k) % m == x2(k) % m,
        forall|k: int| 0 <= k < n ==> #[trigger] y(k) % m == y2(k) % m,
    ensures
        dot(n, x, y) % m == dot(n, x2, y2) % m,
{
    let f = |k: int| x(k) * y(k);
    let g = |k: int| x2(k) * y2(k);
    assert forall|k: int| 0 <= k < n implies #[trigger] f(k) % m == g(k) % m by {
        lemma_mul_cong(x(k), x2(k), y(k), y2(k), m);
    }
    lemma_sum_cong(n, f, g, m);
}

/// The dot product is symmetric.
pub(crate) proof fn lemma_dot_comm(n: nat, x: spec_fn(int) -> int, y: spec_fn(int) -> int)
    ensures
        dot(n, x, y) == dot(n, y, x),
{
    let f = |k: int| x(k) * y(k);
    let g = |k: int| y(k) * x(k);
    assert forall|k: int| 0 <= k < n implies #[trigger] f(k) == g(k) by {
        let (a, b) = (x(k), y(k));
        assert(a * b == b * a) by (nonlinear_arith);
    }
    lemma_sum_ext(n, f, g);
}

/// The dot product with `y + z`.
pub(crate) proof fn lemma_dot_add(
    n: nat,
    x: spec_fn(int) -> int,
    y: spec_fn(int) -> int,
    z: spec_fn(int) -> int,
    w: spec_fn(int) -> int,
)
    requires
        forall|k: int| 0 <= k < n ==> #[trigger] w(k) == y(k) + z(k),
    ensures
        dot(n, x, w) == dot(n, x, y) + dot(n, x, z),
{
    let f = |k: int| x(k) * y(k);
    let g = |k: int| x(k) * z(k);
    let h = |k: int| x(k) * w(k);
    assert forall|k: int| 0 <= k < n implies #[trigger] h(k) == f(k) + g(k) by {
        let (a, b, c) = (x(k), y(k), z(k));
        assert(a * (b + c) == a * b + a * c) by (nonlinear_arith);
    }
    lemma_sum_add(n, f, g, h);
}

/// `A t`, for `A` of `m` columns.
pub(crate) open spec fn times_column(m: nat, a: spec_fn(int, int) -> int, t: spec_fn(int) -> int) -> spec_fn(int) -> int {
    |k: int| dot(m, |l: int| a(k, l), t)
}

/// `s A`, for `A` of `n` rows.
pub(crate) open spec fn row_times(n: nat, s: spec_fn(int) -> int, a: spec_fn(int, int) -> int) -> spec_fn(int) -> int {
    |l: int| dot(n, s, |k: int| a(k, l))
}

/// The last term of a dot product, and the empty one.
proof fn lemma_dot_step(n: nat, x: spec_fn(int) -> int, y: spec_fn(int) -> int)
    ensures
        dot(n + 1, x, y) == dot(n, x, y) + x(n as int) * y(n as int),
        dot(0, x, y) == 0,
{
}

/// `s (A t) = (s A) t`.
pub(crate) proof fn lemma_dot_assoc(n: nat, m: nat, s: spec_fn(int) -> int, a: spec_fn(int, int) -> int, t: spec_fn(int) -> int)
    ensures
        dot(n, s, times_column(m, a, t)) == dot(m, t, row_times(n, s, a)),
    decreases n,
{
    if n == 0 {
        let f = |l: int| t(l) * row_times(0, s, a)(l);
        assert forall|l: int| 0 <= l < m implies #[trigger] f(l) == 0 by {
            lemma_dot_step(0, s, |k: int| a(k, l));
            assert(t(l) * 0 == 0);
        }
        lemma_sum_zero_tail(0, m, f);
        lemma_dot_step(0, s, times_column(m, a, t));
        assert(dot(m, t, row_times(0, s, a)) == sum(m, f)) by {
            let r = row_times(0, s, a);
            lemma_sum_ext(m, |k: int| t(k) * r(k), f);
        }
    } else {
        let j = (n - 1) as nat;
        lemma_dot_assoc(j, m, s, a, t);
        lemma_dot_step(j, s, times_column(m, a, t));
        let c = s(j as int);
        let row = |l: int| a(j as int, l);
        let last = |l: int| c * row(l);
        assert forall|l: int| 0 <= l < m implies #[trigger] row_times(n, s, a)(l) == row_times(j, s, a)(l) + last(l) by {
            lemma_dot_step(j, s, |k: int| a(k, l));
        }
        lemma_dot_add(m, t, row_times(j, s, a), last, row_times(n, s, a));
        let f = |k: int| row(k) * t(k);
        let g = |k: int| t(k) * last(k);
        assert forall|k: int| 0 <= k < m implies #[trigger] g(k) == c * f(k) by {
            let (x, y) = (row(k), t(k));
            assert(y * (c * x) == c * (x * y)) by (nonlinear_arith);
        }
        lemma_sum_scale(m, c, f, g);
        assert(times_column(m, a, t)(j as int) == dot(m, row, t));
    }
}

/// With `b = A t + e` and `b1 = s A + e1` modulo `m`, `s b - b1 t = s e - e1 t` modulo `m`.
pub(crate) proof fn lemma_products_cancel(
    n: nat,
    m: int,
    s: spec_fn(int) -> int,
    a: spec_fn(int, int) -> int,
    t: spec_fn(int) -> int,
    e: spec_fn(int) -> int,
    e1: spec_fn(int) -> int,
    b: spec_fn(int) -> int,
    b1: spec_fn(int) -> int,
)
    requires
        0 < m,
        forall|k: int| 0 <= k < n ==> #[trigger] b(k) % m == (times_column(n, a, t)(k) + e(k)) % m,
        forall|l: int| 0 <= l < n ==> #[trigger] b1(l) % m == (row_times(n, s, a)(l) + e1(l)) % m,
    ensures
        (dot(n, s, b) - dot(n, b1, t)) % m == (dot(n, s, e) - dot(n, e1, t)) % m,
{
    let (at, sa) = (times_column(n, a, t), row_times(n, s, a));
    let x = |k: int| at(k) + e(k);
    let y = |l: int| sa(l) + e1(l);
    lemma_dot_cong(n, s, s, b, x, m);
    lemma_dot_cong(n, b1, y, t, t, m);
    lemma_dot_add(n, s, at, e, x);
    lemma_dot_add(n, t, sa, e1, y);
    lemma_dot_comm(n, y, t);
    lemma_dot_comm(n, e1, t);
    lemma_dot_assoc(n, n, s, a, t);
    lemma_add_cong(dot(n, s, b), dot(n, s, x), dot(n, b1, t), dot(n, y, t), m);
    assert(dot(n, s, x) - dot(n, y, t) == dot(n, s, e) - dot(n, e1, t));
}

/// Reducing modulo `2^16` first, or taking `2^16` away, changes nothing modulo `2^15` or `2^16`.
pub(crate) proof fn lemma_mod_word(x: int, m: int)
    requires
        m == 0x8000 || m == 0x1_0000,
    ensures
        (x % 0x1_0000) % m == x % m,
        (x - 0x1_0000) % m == x % m,
        (x % m) % m == x % m,
        0 <= x % m < m,
{
    let c = if m == 0x8000 { 2int } else { 1int };
    assert(m * c == 0x1_0000 && m * -c == -0x1_0000) by (nonlinear_arith)
        requires
            (m == 0x8000 && c == 2) || (m == 0x1_0000 && c == 1),
    ;
    lemma_mod_mod(x, m, c);
    lemma_mod_multiples_vanish(-c, x, m);
    lemma_mod_twice(x, m);
    lemma_mod_bound(x, m);
}

/// Entry `[i,j]` of a matrix stored row by row lies inside it.
pub(crate) proof fn lemma_index(i: int, j: int, n1: nat, n2: nat)
    requires
        0 <= i < n1,
        0 <= j < n2,
    ensures
        0 <= i * n2 + j < n1 * n2,
{
    assert(0 <= i * n2 + j < n1 * n2) by (nonlinear_arith)
        requires
            0 <= i < n1,
            0 <= j < n2,
    ;
}

/// The row and the column of a place.
pub(crate) proof fn lemma_row_column(e: int, n1: nat, n2: nat)
    requires
        0 <= e < n1 * n2,
        0 < n2,
    ensures
        0 <= e / (n2 as int) < n1,
        0 <= e % (n2 as int) < n2,
        (e / (n2 as int)) * n2 + e % (n2 as int) == e,
{
    let d = n2 as int;
    lemma_fundamental_div_mod(e, d);
    lemma_mod_bound(e, d);
    let (i, j) = (e / d, e % d);
    assert(0 <= i < n1 && i * d + j == e) by (nonlinear_arith)
        requires
            e == d * i + j,
            0 <= j < d,
            0 <= e < n1 * d,
    ;
}

} // verus!
