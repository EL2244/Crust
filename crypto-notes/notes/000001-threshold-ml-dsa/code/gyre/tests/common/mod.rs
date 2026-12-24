//! The black box in the clear: a share is its value. It hides nothing, and serves tests alone.
#![allow(dead_code)]
use gyre::circuit::{ATTEMPT_ROUNDS, Attempt, Form, KEY_VALUES, Keygen, Ready, Round, attempt_values};
use gyre::field::Shares;
use gyre::finish::{self, Key};
use mldsa::ring::{Q, mul, sub};
use mldsa::{Set, Xof, sample};

/// Uniform values from a label and a number.
pub fn tape(label: &str, number: u64, len: usize) -> Vec<u32> {
    let mut stream = Xof::shake128().with(label.as_bytes()).with(&number.to_le_bytes()).finish();
    let mut out = Vec::with_capacity(len + 256);
    while out.len() < len {
        out.extend_from_slice(&sample::uniform(&mut stream));
    }
    out.truncate(len);
    out
}

pub fn open(round: &Round) -> Vec<u32> {
    let products = (0..round.x.0.len()).map(|i| sub(mul(round.x.0[i], round.y.0[i]), round.l.0[i]));
    products.chain(round.plain.0.iter().copied()).collect()
}

/// A key in the clear, with s1 and s2, and all that was opened.
pub fn keygen(tape: Vec<u32>, opened: &mut Vec<Vec<u32>>) -> Option<(Key, Vec<u32>, Vec<u32>)> {
    assert_eq!(tape.len(), KEY_VALUES);
    let mut run = Keygen::new(Shares(tape));
    for done in 0..2 {
        opened.push(open(&run.ask()));
        assert_eq!(opened.last().unwrap().len(), Keygen::opens(done));
        run.take(opened.last().unwrap()).then_some(())?;
    }
    let fresh = run.ready();
    let rho = finish::seed_of(&fresh.rho.0);
    let t = finish::public_vector(&sample::expand_a(Set::MlDsa65, &rho), &fresh.s1.0, &fresh.s2.0);
    Some((Key::new(&rho, &t.0)?, fresh.s1.0.clone(), fresh.s2.0.clone()))
}

pub const ATTEMPT_VALUES: usize = 137_077;
pub const WIDE_VALUES: usize = 155_759;

/// The form follows from the length of the tape.
pub fn prepare(key: &Key, tape: Vec<u32>, opened: &mut Vec<Vec<u32>>) -> Option<Ready> {
    let form = if tape.len() == WIDE_VALUES { Form::Wide } else { Form::Short };
    assert_eq!(tape.len(), attempt_values(form));
    let mut run = Attempt::new(form, Shares(tape));
    for done in 0..ATTEMPT_ROUNDS {
        opened.push(open(&run.ask()));
        assert_eq!(opened.last().unwrap().len(), Attempt::opens(form, done));
        run.take(&key.stock().a, opened.last().unwrap()).then_some(())?;
    }
    Some(run.ready())
}

/// The signature, or None for a rejected attempt.
pub fn sign(
    key: &Key,
    s1: &[u32],
    ready: &Ready,
    message: &[u8],
    opened: &mut Vec<Vec<u32>>,
) -> Option<Vec<u8>> {
    let mu = key.mu(b"", message).unwrap();
    let digits = finish::digits(ready).0.clone();
    let challenge = finish::challenge(&mu, &ready.d, &digits);
    let psi = finish::responses(&finish::transformed(key, s1).0, ready, &challenge).0.clone();
    opened.extend([digits, psi.clone()]);
    if !finish::accepts(key, &challenge, &psi) {
        return None;
    }
    let mask = finish::mask(ready).0.clone();
    opened.push(mask.clone());
    Some(finish::signature(key, &challenge, &psi, &mask).expect("an accepted attempt signs"))
}

/// The same in the wide form.
pub fn sign_wide(
    key: &Key,
    s1: &[u32],
    ready: &Ready,
    message: &[u8],
    opened: &mut Vec<Vec<u32>>,
) -> Option<Vec<u8>> {
    let mu = key.mu(b"", message).unwrap();
    let digits = finish::digits(ready).0.clone();
    let challenge = finish::challenge(&mu, &ready.d, &digits);
    let mut psi = finish::responses(&finish::transformed(key, s1).0, ready, &challenge).0.clone();
    gyre::band::masked(&mut psi, &ready.m.0, &ready.m2.0);
    let doubt = finish::Doubt::new(key, &challenge, &ready.d, &psi);
    opened.extend([digits, psi]);
    doubt.goes_on().then_some(())?;
    opened.push(doubt.masks(ready).0.clone());
    doubt.accepts(opened.last().unwrap()).then_some(())?;
    opened.push(ready.m.0.clone());
    Some(doubt.signature(key, &challenge, &ready.m.0).expect("an accepted attempt signs"))
}

pub fn signed(x: u32) -> i64 {
    if x > Q / 2 { x as i64 - Q as i64 } else { x as i64 }
}
