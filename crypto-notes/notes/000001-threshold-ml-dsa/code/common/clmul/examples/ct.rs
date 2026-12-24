//! Each call on secret inputs, for ct.sh.
use clmul::{Words, soft};

#[derive(Clone, Copy)]
struct Element(Words);

impl AsRef<Words> for Element {
    fn as_ref(&self) -> &Words {
        &self.0
    }
}

impl AsMut<Words> for Element {
    fn as_mut(&mut self) -> &mut Words {
        &mut self.0
    }
}

fn main() {
    let draw = |i| {
        let s: [u8; 32] = harness::seed::fixed("clmul", i);
        Element(ct::secret(core::array::from_fn(|w| {
            u64::from_le_bytes(s[8 * w..8 * w + 8].try_into().unwrap())
        })))
    };
    let (a, b): (Vec<Element>, Vec<Element>) = ((0..19).map(draw).collect(), (19..38).map(draw).collect());
    let (mut x, mut y) = (a.clone(), a.clone());
    clmul::times_into(&mut x, &a, &b);
    clmul::times_each(&mut x, &b);
    clmul::scale_add(&mut x, &a, &clmul::square(&clmul::times(&a[0].0, &b[0].0)));
    clmul::mix(&mut x, &b[..3], 7, 5);
    clmul::square_into(&mut y, &x);
    let first = clmul::reduce(&clmul::product(&clmul::inner(&y, &a), &clmul::reduce(&clmul::dot(&x, &b))));
    soft::times_into(&mut x, &a, &b);
    soft::times_each(&mut x, &b);
    soft::scale_add(&mut x, &a, &soft::square(&soft::times(&a[0].0, &b[0].0)));
    soft::mix(&mut x, &b[..3], 7, 5);
    soft::square_into(&mut y, &x);
    let second = clmul::reduce(&soft::product(&soft::inner(&y, &a), &clmul::reduce(&soft::dot(&x, &b))));
    assert_eq!(ct::open(first), ct::open(second));
}
