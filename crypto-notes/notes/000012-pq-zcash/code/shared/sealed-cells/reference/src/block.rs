//! The narrow block as bit matrices, built from section 2 and Appendix B of the self-verifying proof format.
use crate::blake::{G_WORDS, IV, PERMUTATION};
use std::collections::BTreeSet;
use std::sync::OnceLock;

/// A linear form: the set of bits that it XORs. Bit i of word j has index 256 i + j.
pub type Form = BTreeSet<u16>;
pub fn index(word: usize, bit: usize) -> usize { 256 * bit + word }
pub const COUNTER: usize = 166;
pub const CONTROL: usize = 167;
pub const MESSAGE: usize = 168;
pub const CV: usize = 176;
pub const CUR: usize = 180;
pub const OUT: usize = 184;
pub const ADD_X: usize = 188;
pub const ADD_Y: usize = 189;
pub const CARRY: usize = 190;
pub const CARRY_IO: usize = 191;
pub const AND: usize = 192;

fn xor(a: &Form, b: &Form) -> Form { a ^ b }
fn xors(a: &[Form], b: &[Form]) -> Vec<Form> { a.iter().zip(b).map(|(x, y)| xor(x, y)).collect() }
fn bit(word: usize, i: usize) -> Form { Form::from([index(word, i) as u16]) }
fn half(n: usize) -> Vec<Form> { (0..32).map(|i| bit(n / 2, 32 * (n % 2) + i)).collect() }
fn word(j: usize) -> Vec<Form> { (0..64).map(|i| bit(j, i)).collect() }
fn rotate_right(v: Vec<Form>, n: usize) -> Vec<Form> { (0..32).map(|i| v[(i + n) % 32].clone()).collect() }
/// Where value n is stored.
fn stored(n: usize) -> Vec<Form> { half(if n >= 312 { n - (n - 312) / 6 } else { n }) }

/// Constraint r says rows[r][0] AND rows[r][1] = rows[r][2].
pub fn constraints() -> &'static Vec<[Form; 3]> {
    static M: OnceLock<Vec<[Form; 3]>> = OnceLock::new();
    M.get_or_init(|| {
        let mut rows: Vec<[Form; 3]> = vec![Default::default(); 1 << 14];
        let none = Form::new;
        let at_half = |n: usize, i: usize| index(n / 2, 32 * (n % 2) + i);
        let one = bit(CONTROL, 56);
        let mut v: Vec<Vec<Form>> = (0..8).map(|i| half(2 * CV + i)).collect();
        v.extend((0..4).map(|i| (0..32).map(|b| if IV[i] >> b & 1 == 1 { one.clone() } else { none() }).collect()));
        v.extend([half(2 * COUNTER), half(2 * COUNTER + 1)]);
        v.extend([0, 32].map(|o| (0..32).map(|b| if b < 8 { bit(CONTROL, o + b) } else { none() }).collect()));
        let mut m: Vec<Vec<Form>> = (0..16).map(|i| half(2 * MESSAGE + i)).collect();
        // o = s + y, with carries c = s + y + o
        let sum = |rows: &mut Vec<[Form; 3]>, n: usize, s: &[Form], y: &[Form], o: &[Form]| {
            let c = xors(&xors(s, y), o);
            for i in 0..31 { rows[at_half(n, i)] = [xor(&s[i], &c[i]), xor(&y[i], &c[i]), xor(&c[i], &c[i + 1])]; }
            rows[at_half(n, 31)] = [none(), none(), c[0].clone()];
        };
        let mut n = 0;
        for _ in 0..7 {
            for (g, [a, b, c, d]) in G_WORDS.into_iter().enumerate() {
                for (x, r1, r2) in [(&m[2 * g], 16, 12), (&m[2 * g + 1], 8, 7)] {
                    let maj = stored(n);
                    for i in 0..32 { rows[at_half(n, i)] = [xor(&v[a][i], &x[i]), xor(&v[b][i], &x[i]), xor(&maj[i], &x[i])]; }
                    let twice: Vec<Form> = (0..32).map(|i| if i == 0 { none() } else { maj[i - 1].clone() }).collect();
                    let o = stored(n + 1);
                    sum(&mut rows, n + 1, &xors(&xors(&v[a], &v[b]), x), &twice, &o);
                    v[a] = o;
                    v[d] = rotate_right(xors(&v[d], &v[a]), r1);
                    let last = n + 2 >= 312 && (n + 2) % 6 == 5;
                    let o = if last { xors(&half(2 * OUT + c - 8), &stored(316 + 6 * (c - 8))) } else { stored(n + 2) };
                    sum(&mut rows, n + 2, &v[c], &v[d], &o);
                    v[c] = o;
                    v[b] = rotate_right(xors(&v[b], &v[c]), r2);
                    n += 3;
                }
            }
            m = PERMUTATION.iter().map(|i| m[*i].clone()).collect();
        }
        for w in 0..12 {
            let input = if w < 4 { CV + w } else { MESSAGE + w - 4 };
            for i in 0..64 { rows[index(168 + w, i)] = [bit(CONTROL, 57 + w / 2), xor(&bit(input, i), &bit(CUR + w % 4, i)), none()]; }
        }
        for h in 0..8 {
            for i in 0..32 {
                rows[at_half(2 * 180 + h, i)] = [none(), none(), xor(&half(2 * OUT + h)[i], &xor(&v[h][i], &v[h + 8][i]))];
                let upper = xor(&half(2 * CV + h)[i], &v[h + 8][i]);
                rows[at_half(2 * 187 + h, i)] = [bit(CONTROL, 63), xor(&half(2 * CUR + h)[i], &upper), none()];
            }
        }
        let (x, y, c) = (word(ADD_X), word(ADD_Y), word(CARRY));
        for i in 0..64 {
            let next = if i < 63 { c[i + 1].clone() } else { bit(CARRY_IO, 0) };
            rows[index(184, i)] = [xor(&x[i], &c[i]), xor(&y[i], &c[i]), xor(&c[i], &next)];
            let zero = match i { 0 => none(), 1 => xor(&c[0], &bit(CARRY_IO, 1)), _ => bit(CARRY_IO, i) };
            rows[index(185, i)] = [none(), none(), zero];
            rows[index(186, i)] = [x[i].clone(), y[i].clone(), bit(AND, i)];
        }
        rows
    })
}
/// The constraints that a block of words breaks.
pub fn broken(z: &[u64]) -> Vec<usize> {
    let value = |f: &Form| f.iter().fold(0, |s, y| s ^ z[*y as usize % 256] >> (*y / 256) & 1);
    constraints().iter().enumerate().filter(|(_, r)| value(&r[0]) & value(&r[1]) != value(&r[2])).map(|x| x.0).collect()
}
/// Unit propagation from the known bits: a constraint whose sides have one unknown bit left, and in which that bit is
/// forced, fixes it. Returns the words and the mask of bits fixed.
pub fn propagate(z: &[u64; 256], known: &[u64; 256]) -> ([u64; 256], [u64; 256]) {
    let (mut z, mut known) = (*z, *known);
    loop {
        let mut moved = false;
        for r in constraints() {
            let mut unknown: Form = Form::new();
            for f in r { unknown.extend(f.iter().filter(|y| known[**y as usize % 256] >> (**y / 256) & 1 == 0)); }
            if unknown.len() != 1 { continue; }
            let u = *unknown.first().unwrap();
            let holds = |b: u64| {
                let value = |f: &Form| f.iter().fold(0, |s, y| s ^ if *y == u { b } else { z[*y as usize % 256] >> (*y / 256) & 1 });
                value(&r[0]) & value(&r[1]) == value(&r[2])
            };
            let (w, i) = (u as usize % 256, u / 256);
            if holds(0) != holds(1) {
                z[w] = z[w] & !(1 << i) | (holds(1) as u64) << i;
                known[w] |= 1 << i;
                moved = true;
            }
        }
        if !moved { return (z, known); }
    }
}
