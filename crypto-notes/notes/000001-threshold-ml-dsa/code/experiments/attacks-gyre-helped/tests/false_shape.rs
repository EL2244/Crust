//! A false shape under the true kid (specification, section 12), in setting B at 2 of 3 with three helpers. Helper 2
//! and the coordinator are corrupt. The hosts of both honest helpers pass them data with h = 0, and the signers keep
//! the true data. A batch then runs on constant polynomials, so the point of helper 2 is the nonce. All steps are real.
#[path = "support/store.rs"]
mod store;
use attacks_gyre_helped::algebra::from_two;
use attacks_gyre_helped::judge::{NO_KEY, key, report};
use attacks_gyre_helped::world::Keys;
use gyre_helped::field::add;
use gyre_helped::hand_off::width;
use gyre_helped::hash::values;
use gyre_helped::key::{N1, Public};
use gyre_helped::keygen::Committee;
use gyre_helped::wire::Reader;
use store::{nothing, prepare, two_rounds};

/// One attempt, with the bound h that each helper is told.
fn play(told: [usize; 3]) -> String {
    let keys = Keys::generate(&Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap(), "false shape");
    let (public, mut signers) = (&keys.public, keys.signers());
    let told =
        told.map(|h| Public::new(public.rho(), public.t(), &public.kid(), [3, 2, 3, h, 1, 1]).unwrap());
    let record = match prepare((&keys.helpers, &told.each_ref()), (&mut signers, public), &[0, 1], [1; 32]) {
        Ok(record) => record,
        Err(why) => return why,
    };
    let opened = two_rounds(public, &record.handed, 0, &mut signers, nothing).unwrap();
    let mut xi = Reader::new(&record.sent[2]).values(width(2)).unwrap();
    for j in 0..2 {
        let [from, to, group] = [2, j as u32, 0].map(u32::to_le_bytes);
        let parts: [&[u8]; 5] = [&keys.helpers[2].holders()[j], &from, &to, &record.handed.label, &group];
        let mask = values(b"gyre-helped/hand-off", &parts, N1);
        (0..N1).for_each(|c| xi[c] = add(xi[c], mask[c]));
    }
    key(public.pk(), &from_two(&opened.psi, &opened.c_hat, &xi[..N1], &[0; 256]).unwrap()).into()
}

// Where one honest helper keeps the true bound, the relay is honest, and the dealt lists differ in length.
#[test]
fn a_false_bound_on_helpers() {
    report("both honest helpers told h = 0", &play([0, 0, 0]), "a key refuses the data");
    report("one honest helper told h = 0", &play([0, 1, 0]), "a key refuses the data");
    report("all told h = 1", &play([1, 1, 1]), NO_KEY);
}
