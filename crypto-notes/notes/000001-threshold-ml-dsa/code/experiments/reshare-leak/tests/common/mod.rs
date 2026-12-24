//! The experiments that the tests assert and the demo prints. All draw from fixed seeds.
#![allow(dead_code)]
use reshare_leak::attack::{aimed_word, guess_is_even, pad_less_half_key, rushing_line};
use reshare_leak::receive::{Form, receive};
use reshare_leak::refresh::{
    DEALERS, Dealer, Line, Verdict, honest_run, honest_sum, simulated_verdict, verdict,
};
use reshare_leak::{HALF, P, Q, add, mul, sub};

pub const FORMS: [Form; 3] = [Form::Faulty, Form::LateRefusal, Form::Fixed];

/// The number of whole multiples of q below P.
pub const MULTIPLES: u64 = (P - 1) / Q;

/// Ten words from a fixed seed.
fn words(label: &str, index: u64) -> [u64; 10] {
    let seed: [u8; 80] = harness::seed::fixed(label, index);
    std::array::from_fn(|i| u64::from_le_bytes(seed[8 * i..8 * i + 8].try_into().unwrap()))
}

/// One coefficient of the key, in [-4, 4] as in ML-DSA-65, and the two dealers of one run. A twin's key is in this range
/// too.
#[derive(Clone, Copy)]
pub struct World {
    pub key: i64,
    pub first: Dealer,
    pub second: Dealer,
}

fn residue(key: i64) -> u64 {
    key.rem_euclid(Q as i64) as u64
}

/// The key and its old sharing follow from one index, and the lines and pads from another.
pub fn world(label: &str, key_index: u64, run_index: u64) -> World {
    let k = words(&format!("{label}/key"), key_index);
    let r = words(&format!("{label}/run"), run_index).map(|w| w % Q);
    let key = (k[0] % 9) as i64 - 4;
    let old = Line { constant: residue(key), slope: k[1] % Q };
    let dealer = |index: u64, r: &[u64]| Dealer {
        index,
        share: old.at(index),
        line: Line { constant: r[0], slope: r[1] },
        pad_to_dealer: r[2],
        pad_to_third: r[3],
    };
    World { key, first: dealer(1, &r[..4]), second: dealer(2, &r[4..8]) }
}

/// A world with a neighbouring key, in which the coordinator and party 2 see the same words, point and offset. The key
/// is one more, or 3 when it is 4, so that it stays in [-4, 4] and its parity differs.
pub fn twin(w: &World) -> World {
    let key = if w.key == 4 { 3 } else { w.key + 1 };
    let share = mul(HALF, add(residue(key), w.second.share));
    let constant = sub(add(share, share), w.first.offset());
    let line = Line { constant, slope: mul(HALF, sub(w.first.line.at(2), constant)) };
    let pad_to_third = sub(w.first.word_to_third(), line.at(3));
    let first = Dealer { index: 1, share, line, pad_to_dealer: w.first.pad_to_dealer, pad_to_third };
    World { key, first, second: w.second }
}

/// All that the adversary sees of party 1 in a run that passes.
pub fn view(w: &World) -> [u64; 4] {
    [w.first.word_to_third(), w.first.word_to_dealer(), w.first.line.at(2), w.first.offset()]
}

/// The number of honest runs after which each pair of new shares gives the key.
pub fn honest_runs(form: Form, runs: u64) -> u64 {
    let right = |i: &u64| {
        let w = world("reshare-leak/honest", *i, *i);
        let Some([a, b, c]) = honest_run(form, &w.first, &w.second) else { return false };
        let key = residue(w.key);
        sub(add(a, a), b) == key && sub(mul(3, b), add(c, c)) == key && mul(HALF, sub(mul(3, a), c)) == key
    };
    (0..runs).filter(right).count() as u64
}

/// One run of the attack, aimed at an edge, or with the honest sum if there is none.
/// It gives the verdict, and whether the guess of the parity would be right.
fn attack_run(form: Form, edge: Option<u64>, mut w: World) -> (Verdict, bool) {
    let seen = w.first.word_to_third();
    let x = match edge {
        Some(edge) => {
            w.second.line = rushing_line(edge, seen, w.second.line.slope);
            aimed_word(edge, w.second.pad_to_third)
        }
        None => honest_sum(&w.first, &w.second),
    };
    let b = pad_less_half_key(seen, w.first.line.at(2), w.first.offset(), w.second.share);
    (verdict(form, &w.first, &w.second, x), guess_is_even(b) == (w.key % 2 == 0))
}

/// Passed runs, and those among them in which the parity was guessed rightly.
pub fn attack(form: Form, edge: Option<u64>, runs: u64) -> (u64, u64) {
    let (mut passed, mut right) = (0, 0);
    for i in 0..runs {
        if let (Verdict::Passed, hit) = attack_run(form, edge, world("reshare-leak/attack", i, i)) {
            passed += 1;
            right += hit as u64;
        }
    }
    (passed, right)
}

/// Parities learned rightly and wrongly over many approvals. Each allows 64 runs that shift five coefficients at
/// once, and the first run that passes on all five ends it.
pub fn approvals(form: Form, edge: u64, count: u64) -> (u64, u64) {
    let (mut right, mut wrong) = (0, 0);
    for approval in 0..count {
        for run in 0..64 {
            let at = |c: u64| world("reshare-leak/approval", 5 * approval + c, 5 * (64 * approval + run) + c);
            let outcome: Vec<_> = (0..5).map(|c| attack_run(form, Some(edge), at(c))).collect();
            if outcome.iter().all(|o| o.0 == Verdict::Passed) {
                right += outcome.iter().filter(|o| o.1).count() as u64;
                wrong += outcome.iter().filter(|o| !o.1).count() as u64;
                break;
            }
        }
    }
    (right, wrong)
}

/// The weak test: a sum shifted by a multiple of q must give the honest point or a refusal.
/// It counts refusals, honest points and other points over six shifts of 200 runs.
pub fn weak_test(form: Form) -> [u64; 3] {
    let mut counts = [0; 3];
    for i in 0..200 {
        let w = world("reshare-leak/weak", i, i);
        for m in [1, 2, MULTIPLES / 4, MULTIPLES / 2, MULTIPLES / 2 + 1, MULTIPLES - 2] {
            match verdict(form, &w.first, &w.second, honest_sum(&w.first, &w.second) + m * Q) {
                Verdict::Refused => counts[0] += 1,
                Verdict::Passed => counts[1] += 1,
                Verdict::Failed => counts[2] += 1,
            }
        }
    }
    counts
}

/// The strong test, on 3,000 words of which half lie below 4q and half anywhere below P. It counts the words whose
/// result does not move with the word, and those whose refusal changes with the pads.
pub fn strong_test(form: Form) -> (u64, u64) {
    let (mut not_affine, mut secret_refusal) = (0, 0);
    for i in 0..3000 {
        let w = world("reshare-leak/strong", i, i);
        let r = words("reshare-leak/strong/word", i);
        let x = r[0] % if i % 2 == 0 { 4 * Q } else { P };
        let (honest, pads) = (honest_sum(&w.first, &w.second), w.first.pad_to_third + w.second.pad_to_third);
        let (at_honest, at_x) = (receive(form, honest, pads, DEALERS), receive(form, x, pads, DEALERS));
        if let (Some(a), Some(b)) = (at_honest, at_x) {
            not_affine += (sub(b, a) != sub(x, honest)) as u64;
        }
        secret_refusal += (at_x.is_some() != receive(form, x, r[1] % Q + r[2] % Q, DEALERS).is_some()) as u64;
    }
    (not_affine, secret_refusal)
}

/// The words that a two-world test delivers.
#[derive(Clone, Copy)]
pub enum Script {
    /// The ends of each range, and the neighbours of the honest sum.
    Edges,
    /// Every word below P - 1 that equals the honest sum modulo q: (P - 1)/q = 1,966,080 words.
    Multiples,
}

fn script(script: Script, honest: u64) -> Box<dyn Iterator<Item = u64>> {
    match script {
        Script::Edges => {
            let ends = [0, 1, Q - 1, Q, Q + 1, 2 * Q - 1, 2 * Q, 2 * Q + 1, P / 2, P / 2 + 1, P - 2, P - 1];
            Box::new(ends.into_iter().chain([honest.saturating_sub(1), honest, honest + 1]))
        }
        Script::Multiples => Box::new((0..MULTIPLES).map(move |m| honest % Q + m * Q)),
    }
}

/// The two-world test on 32 pairs of worlds with equal views. It counts the pairs that some word parts, and the
/// words that part a pair.
pub fn two_worlds(form: Form, played: Script) -> (u64, u64) {
    let (mut pairs, mut parting) = (0, 0);
    for i in 0..32 {
        let a = world("reshare-leak/two-worlds", i, i);
        let b = twin(&a);
        let parts =
            |x: &u64| verdict(form, &a.first, &a.second, *x) != verdict(form, &b.first, &b.second, *x);
        let n = script(played, honest_sum(&a.first, &a.second)).filter(parts).count() as u64;
        pairs += (n > 0) as u64;
        parting += n;
    }
    (pairs, parting)
}

/// The number of worlds among 8 in which some word of either script gets another verdict than the simulator's.
pub fn worlds_off_the_simulator(form: Form) -> u64 {
    let off = |i: &u64| {
        let w = world("reshare-leak/simulator", *i, *i);
        let honest = honest_sum(&w.first, &w.second);
        let mut all = script(Script::Edges, honest).chain(script(Script::Multiples, honest));
        all.any(|x| verdict(form, &w.first, &w.second, x) != simulated_verdict(honest, x))
    };
    (0..8).filter(off).count() as u64
}
