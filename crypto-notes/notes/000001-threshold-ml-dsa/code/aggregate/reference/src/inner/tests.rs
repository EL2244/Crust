//! Tests that no bytes reach through check_inner: changed tables, planted challenges and counts out of range.
use super::*;
use crate::plant::{Record, under};
use aggregate_verify::prover::{pins_module, plain_terms};

/// The stored inner proof at nu = 8, with its header, tables and message.
struct Stored {
    h: Header,
    t: Tables,
    p: Inner,
    m: Vec<u8>,
    bytes: Vec<u8>,
    bitmap: Vec<u64>,
    /// com, the digest words and the proof.
    parts: [Vec<u64>; 3],
    signers: usize,
}
/// How a run ends: the failed test, the claim, and the count of proof words read.
struct End {
    test: Option<&'static str>,
    claim: E4,
    read: usize,
}
fn test_of<T>(verdict: Checked<T>) -> Option<&'static str> {
    match verdict {
        Ok(_) => None,
        Err(Refusal::Proof(test)) => Some(test),
        Err(other) => panic!("{other:?}"),
    }
}

impl Stored {
    fn new() -> Self {
        let file = |kind, name| aggregate_vectors::file("two-layer", kind, name);
        let h =
            crate::register::open(&file("header", "253"), &file("id", "253").try_into().unwrap()).unwrap();
        let (m, bytes) = ([b"\0\x05cases", &[0x5e; 32][..]].concat(), file("inner", "253"));
        let list = plain_terms(&pins_module().iter().find(|p| p.class == 16).unwrap().pin).unwrap();
        let t = Tables::load(&file("kw0", "8"), &file("kw1", "8"), &file("clear-at", "8"), &list).unwrap();
        let (bitmap, w) = (words_of(&bytes[1..33]), words_of(&bytes[33..]));
        let parts = [&w[..113], &w[113..113 + DIGEST_WORDS], &w[113 + DIGEST_WORDS..]].map(|x| x.to_vec());
        let signers = bitmap.iter().map(|x| x.count_ones() as usize).sum();
        Stored { h, t, p: inner(8).unwrap(), m, bytes, bitmap, parts, signers }
    }
    /// Runs steps on these proof words, with these first draws and this many messages.
    fn steps<T>(
        &self,
        (proof, given, signers): (&[u64], &[u64], usize),
        steps: impl FnOnce(&mut Run, &SaltWords, &Statement) -> Checked<T>,
    ) -> (End, Record) {
        let (salt, messages) = (self.h.inner_salt(), vec![&self.m[..]; signers]);
        let (com, digest) = (&self.parts[0], &self.parts[1]);
        let st = Statement { com, bitmap: &self.bitmap, messages: &messages, digest };
        let mut run = Run { tr: Transcript::new(&salt, TAG_INNER, proof), claim: E4::ZERO };
        let (verdict, record) = under(given, || steps(&mut run, &salt, &st));
        (End { test: test_of(verdict), claim: run.claim, read: run.tr.proof.at }, record)
    }
    fn run(&self, proof: &[u64], given: &[u64], signers: usize) -> (End, Record) {
        self.steps((proof, given, signers), |run, salt, st| inner_verifier(run, &self.p, &self.t, salt, st))
    }
}

/// Each table is read: a change after load, which no caller can make, fails the test that reads the table.
#[test]
fn each_table_is_read() {
    let mut x = Stored::new();
    let test = |x: &Stored| {
        let pairs: Vec<(usize, &[u8])> = (0..x.h.n).map(|i| (i, &x.m[..])).collect();
        test_of(check_inner(&x.h, &pairs, &x.bytes, &x.t))
    };
    assert_eq!(test(&x), None, "the twin");
    for table in 8..14 {
        let at = x.t.terms.terms.iter().position(|term| term.tab == table).unwrap();
        x.t.terms.terms[at].r0 ^= 1;
        assert_eq!(test(&x), Some("a claim on a table"), "table {table}");
        x.t.terms.terms[at].r0 ^= 1;
    }
    for half in 0..2 {
        x.t.kw[half][1] ^= 1;
        assert_eq!(test(&x), Some("the claims of group 1"));
        x.t.kw[half][1] ^= 1;
    }
    x.t.clear_at.swap(20, 21);
    assert_eq!(test(&x), Some("the claims of group 1"));
    x.t.clear_at.swap(20, 21);
    // No single changed word reaches R6's table claim first, but a verifier with a narrower KP fails there.
    assert_eq!(x.run(&x.parts[2], &[], x.signers).0.test, None, "the twin");
    x.p.kb -= 1;
    assert_eq!(x.run(&x.parts[2], &[], x.signers).0.test, Some("R6, the table claim"));
}

/// The element at a place of a list of words.
fn element(words: &[u64], at: usize) -> E4 {
    E4::from_words(&words[at..at + 4])
}
/// The words with another element at a place.
fn with(words: &[u64], at: usize, e: E4) -> Vec<u64> {
    [&words[..at], &e.words(), &words[at + 4..]].concat()
}

/// Each run takes the draws of the honest run with one challenge changed, so that the steps before it pass.
#[test]
fn unlucky_challenges_are_refused() {
    let x = Stored::new();
    let (proof, (zero, one)) = (&x.parts[2], (E4::ZERO, E4::ONE));
    let (end, honest) = x.run(proof, &[], x.signers);
    assert_eq!((end.test, x.run(proof, &honest.drawn, x.signers).0.test), (None, None), "the twins");
    let planted = |at: usize, e: E4| x.run(proof, &with(&honest.drawn, at, e), x.signers).0;

    // R0 draws 14 elements: no eta_i is 0, and chi is not 1.
    let r0 = honest.before("R0")[0] - 4 * 14;
    for i in 0..11 {
        let refused = [zero, one].map(|e| planted(r0 + 4 * i, e).test == Some("R0"));
        assert_eq!(refused, [i < 9, i == 9], "draw {i}")
    }

    // The opening: no challenge of a level's rounds is 0, and the first one at the join is not 1.
    let (levels, each) = (honest.before("the challenge of the join"), honest.before("a zero challenge"));
    let rounds = |l: usize| each.iter().filter(|&&n| n == levels[l]).count();
    for l in 0..3 {
        for i in 1..=rounds(l) {
            assert_eq!(planted(levels[l] - 4 * i, zero).test, Some("a zero challenge"), "level {l}");
            let join = planted(levels[l] - 4 * i, one).test == Some("the challenge of the join");
            assert_eq!(join, l == 1 && i == rounds(1), "level {l}")
        }
    }
    // The last table follows level 1's rounds. With zeros there and the claim 0, the last equation holds.
    let (fin, c0) = (planted(levels[1] - 4, zero).read, proof.len() - 8);
    let mut void = with(proof, c0, element(proof, c0) + end.claim);
    void[fin..fin + (4 << rounds(2))].fill(0);
    let last = x.run(&void, &honest.drawn, x.signers).0;
    assert_eq!((last.test, last.claim), (Some("the last test of the opening"), zero));

    // The link: tp_0 and tp_1 are the last draws before the nu + 10 rounds of Bottom, and rt_0 and rt_1 lead the last
    // three. A new tp_k moves the claim, which the constant term of the last round moves back.
    let bottom = honest.before("Bottom, step 2")[0];
    for k in 0..2 {
        let (tp, rt) = (bottom - 4 * (8 + 10 + 2 - k), element(&honest.drawn, bottom - 4 * (3 - k)));
        for (e, test) in [(one + rt, "link, step 8: a zero divisor"), (rt, "link, step 8: the product")] {
            let (drawn, stop) = (with(&honest.drawn, tp, e), planted(tp, e));
            assert_eq!(stop.test, Some("Bottom, step 2"));
            let wanted = element(proof, stop.read - 8) * element(proof, stop.read - 4);
            let mended = with(proof, stop.read - 16, element(proof, stop.read - 16) + stop.claim + wanted);
            assert_eq!(x.run(&mended, &drawn, x.signers).0.test, Some(test), "coordinate {k}")
        }
    }
}

/// check_inner counts s from the bitmap. Here the steps take other counts.
#[test]
fn counts_of_slots_out_of_range_are_refused() {
    let x = Stored::new();
    let proof = &x.parts[2];
    let drawn = x.run(proof, &[], x.signers).1.drawn;
    let r7 = [x.signers - 1, x.signers + 1, 192, 193].map(|n| x.run(proof, &drawn, n).0.test.unwrap());
    assert_eq!(r7, ["R7, the weight", "R7, the weight", "R7, the weight", "R7, the bits of s"]);
    // Section 8 alone takes another count.
    let closing = |other: usize| {
        let (p, s) = (&x.p, 64 + x.signers as u64);
        let steps = |run: &mut Run, salt: &SaltWords, st: &Statement| {
            let words = start(run, p, st, s, &message::digest(salt, st.messages))?.1;
            let items = ring::ring_check(run, p, salt, st.com, s)?.0;
            let pr = arithmetic::arithmetic(run, p, st.bitmap, s, &clear_words(p, &x.t, &items))?;
            let links = [&pr.link.plane, &link::link_one(run, 8, st.digest)?];
            boolean::boolean(run, links, &pr.link.plane_bit, &words, other, &message::table(8, st.messages))
        };
        x.steps((proof, &[], x.signers), steps).0.test
    };
    let (count, later) = (Some("section 8, the count of slots"), Some("section 8, the closing test"));
    assert_eq!([0, 1, 64 + x.signers, 256, 257].map(closing), [count, later, None, later, count]);
}

/// check_inner fixes the length of a proof, and no step draws more than 32 blocks in a row.
#[test]
fn a_run_keeps_its_lengths() {
    let x = Stored::new();
    assert_eq!(x.run(&[&x.parts[2][..], &[0]].concat(), &[], x.signers).0.test, Some("words left"));
    let mut tr = Transcript::new(&[0; 7], TAG_INNER, &[]);
    assert!((0..32 * 7).all(|_| tr.chal_w().is_ok()));
    assert_eq!(test_of(tr.chal_w()), Some("a transcript drew too long"))
}
