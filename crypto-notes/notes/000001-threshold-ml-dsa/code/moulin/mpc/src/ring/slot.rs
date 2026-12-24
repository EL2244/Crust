//! The slots of an element modulo P.
use super::ntt::{Ntt, less, reversed};
use super::prime::power;
use super::{FIELD, N};
use crate::field::{Fp, P};
use crate::secret::Secret;

/// A root of unity of order 2N mod P. Slot c of an element is its value at the power 2c + 1.
pub(super) const ZETA: u64 = power(7, (P - 1) / (2 * N as u64), P);

#[allow(long_running_const_eval)]
static SLOTS: Ntt = Ntt::new(P, ZETA);

/// The slots of an element mod P, for coefficients of any size.
pub fn slots(x: &[i64]) -> Secret<Vec<Fp>> {
    assert!(x.len() == N, "an element has N coefficients");
    let mut values = Secret::new(vec![0; N]);
    for i in 0..N {
        values[i] = FIELD.of(x[i]);
    }
    SLOTS.forward(&mut values, N);
    let mut slots = Secret::new(vec![Fp::ZERO; N]);
    for i in 0..N {
        slots[reversed(i)] = Fp::reduce(values[i]);
    }
    slots
}

/// The element whose slots are N times these, with coefficients centred mod P.
pub fn from_slots(slots: &[Fp]) -> Secret<Vec<i64>> {
    assert!(slots.len() == N, "an element has N slots");
    let mut values = Secret::new(vec![0; N]);
    for i in 0..N {
        values[i] = slots[reversed(i)].value();
    }
    SLOTS.backward(&mut values);
    let mut x = Secret::new(vec![0; N]);
    for i in 0..N {
        x[i] = FIELD.centre(less(values[i], P));
    }
    x
}
