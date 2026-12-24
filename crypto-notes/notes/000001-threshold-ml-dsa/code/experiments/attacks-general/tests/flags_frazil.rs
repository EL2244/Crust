//! A mark that is tested too weakly, in Frazil (crate frazil) at 3 of 4, in three rounds and in two.
//! A holder takes the commitments of a batch once. The loop over the attempts skips each one that no longer waits for
//! its commitment. In the variant it skips only those that are free, so a second message frees an attempt that was answered.
//! The coordinator acts alone, with three honest signers, on batches from an ideal dealer. The fourth holder takes no part.
//! It lets a list pass and holds its Show back, sends the commitments again, and lists the attempt on other approved messages until a response opens.
//! Two responses on one nonce give s1, which the judge compares with the true one.
#[path = "../../../frazil/tests/common/hand.rs"]
#[allow(dead_code)]
mod hand;
use attacks_general::report;
use frazil::profile::Form;
use hand::Hand;
use seed_engine::wire;

const SIGNERS: u32 = 0b1110;

/// The values of s1 that the move finds, or None if the signers refuse the second list.
fn found(form: Form, seed: u8) -> Option<usize> {
    let mut h = Hand::among_four(form, 0, seed);
    let first = loop {
        let positions = h.prepare(1);
        let (run, out) = h.play(SIGNERS, b"first", &positions, 1).expect("a list");
        if out[0] == Some(true) {
            break run;
        }
        h.close(&run);
    };
    let name = first.positions[0].0;
    let mut again = name.batch[..8].to_vec();
    wire::put_values(&mut again, &h.attempt(&name).w.iter().map(|&x| x.into()).collect::<Vec<u32>>(), 14);
    for text in 0..40 {
        h.parties[1..].iter_mut().for_each(|p| p.take(&again).expect("the message has its form"));
        let kit = if form == Form::Two { name } else { h.prepare(1)[0].1 };
        let (second, _) = h.play(SIGNERS, &[text], &[(name, kit)], 1)?;
        let z = second.z[0].clone().or(h.response(&second, 0, &first.keys[0]));
        if z.is_some() {
            return Some(h.key_from((&first, 0, first.z[0].as_ref()), (&second, 0, z.as_ref())));
        }
    }
    Some(0)
}

#[test]
fn commitments_sent_twice() {
    for form in [Form::Three, Form::Two] {
        let runs = [1, 2, 3].map(|seed| found(form, seed));
        let count = |end| runs.iter().filter(|&&run| run == end).count();
        let (keys, refused) = (count(Some(1280)), count(None));
        report(
            &format!("Frazil, form {form:?}, commitments sent twice"),
            keys > 0,
            false,
            &format!("s1 in {keys} of 3 runs, the second list refused in {refused}"),
        );
    }
}
