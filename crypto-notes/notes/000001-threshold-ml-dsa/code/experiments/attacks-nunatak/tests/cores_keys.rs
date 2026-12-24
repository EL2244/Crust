//! Nunatak on cores, plain form: repeats in set-up and key generation, and later reads of retired keys.
#![cfg(feature = "cores")]
use attacks_nunatak::cores::{
    Generation, Holders, OWNER, Record, SetUp, again, count, residues, set, strings, sum,
};
use attacks_nunatak::ring::{SET, minus, plus, quotient, scaled, solve_rows};
use attacks_nunatak::{judge, report};
use harness::seed::fixed;
use mldsa::{Poly, ring};
use nunatak_cores::import;
use nunatak_cores::profile::{Form, Profile};
use seed_engine::keys::{self, Keys};
use seed_engine::setup::{self, Setup};
use seed_engine::{fq, hash, rule};

/// The false rho.
const OTHER: [u8; 32] = [9; 32];

/// The part of t that holder j sent in the recorded run, and the one that a new process on these bytes sends after
/// the reply rho'.
fn parts_of_t(g: &Generation, keys: &Keys, bytes: &[u8; 96]) -> Result<[Vec<u32>; 2], String> {
    let ((plan, l), j) = (g.host.layout(), keys.me);
    let (rho, t) = (plan.place_of_public(l.rho), plan.place_of_public(l.t.1));
    let change = |step: usize, reply: &mut Vec<u8>| {
        if step == plan.round(rho) + 1 {
            reply[plan.reply_at(rho, j)].copy_from_slice(&OTHER);
        }
    };
    let again =
        g.replay(keys, bytes, plan.round(rho) + 1, change).map_err(|why| format!("refused ({why:?})"))?;
    Ok([&g.sent[plan.round(t) + 1][j], &again].map(|m| residues(&m[plan.sent_at(t, j)], 1536)))
}

/// The x with (A' - A) x = y.
fn through_the_gap(g: &Generation, y: &[u32]) -> Vec<u32> {
    let mut gap = mldsa::sample::expand_a(SET, &OTHER);
    for (row, true_row) in gap.rows.iter_mut().zip(&g.shares[0].group().matrix().rows) {
        row.iter_mut().zip(true_row).for_each(|(x, y)| ring::sub_assign(x, y));
    }
    solve_rows(&gap, y, [0, 1, 2, 3, 4]).unwrap()
}

/// Holders 0 to f open t. The first f cheat, and holder f runs again on a false rho. Then t' - t is (A' - A) s1.
fn false_rho(p: &Profile, new_salt: bool, label: &str) -> String {
    let up = SetUp::new(p, label);
    let (g, mut y) = (Generation::new(p, &up, label), vec![0; 1536]);
    for j in 0..=p.f {
        let bytes = if new_salt && j == p.f { fixed("new salt", 0) } else { g.bytes[j] };
        match parts_of_t(&g, &up.keys[j], &bytes) {
            Ok([old, new]) => y = plus(&y, &minus(&new, &old)),
            Err(why) => return why,
        }
    }
    judge::key(g.pk(), Some(&through_the_gap(&g, &y))).into()
}

#[test]
fn the_salt_of_key_generation_repeats() {
    for (form, f, n) in
        [(Form::Coarse, 1, 3), (Form::Coarse, 2, 5), (Form::Exact, 2, 7), (Form::Coarse, 4, 9)]
    {
        let p = Profile::row(form, f, n, 3).unwrap();
        let each = |new| count(&["one", "two"].map(|label| false_rho(&p, new, label)));
        report(
            &format!("{form:?}, f = {f} of {n}"),
            &format!("old salt: {}; new salt: {}", each(false), each(true)),
            "old salt: key in 2 of 2 runs; new salt: refused (Order)",
        );
    }
}

/// Holder 0 is good, holder 1 is hit and holder 2 cheats. The two parts of holder 1 differ by (A' - A) times its point
/// of s1, under its pads with holder 0, which read the view.
#[test]
fn a_good_holder_among_those_that_open_t() {
    let p = Profile::row(Form::Coarse, 1, 3, 3).unwrap();
    let up = SetUp::new(&p, "good");
    let with = |without: u64| {
        let g = Generation::without(&p, &up, "good", without);
        let [old, new] = parts_of_t(&g, &up.keys[1], &g.bytes[1]).unwrap();
        let weight = ring::mul(fq::lagrange(0b110, 1), fq::inverse(fq::lagrange(0b11, 1)));
        let mut own = g.shares[2].opened().0.to_vec();
        own.iter_mut().for_each(ring::intt);
        let theirs = scaled(&through_the_gap(&g, &minus(&new, &old)), weight);
        judge::key(g.pk(), Some(&plus(&theirs, &scaled(own.as_flattened(), fq::lagrange(0b110, 2)))))
    };
    let outcome = format!("{}; with pads that read no view: {}", with(0), with(rule::ROUND_VIEW));
    report("a good holder in the panel", &outcome, "no key; with pads that read no view: key");
}

#[test]
fn a_whole_repeat_gives_the_same_set_up_and_key() {
    let p = Profile::row(Form::Coarse, 2, 5, 3).unwrap();
    let run = |label: &str| {
        let up = SetUp::among(&p, SetUp::new(&p, "whole").seeds, None, label).unwrap();
        (
            up.keys.iter().map(|k| k.encode()).collect::<Vec<_>>(),
            Generation::new(&p, &up, label).pk().to_vec(),
        )
    };
    let same = |a: &str, b: &str| if run(a) == run(b) { "the same stores and key" } else { "not the same" };
    let outcome = format!("old bytes: {}; new bytes: {}", same("one", "one"), same("one", "two"));
    report("all holders repeat", &outcome, "old bytes: the same stores and key; new bytes: not the same");
}

/// A cheater's keys with another seed for a set.
fn with_seed(k: &Keys, u: u32, seed: &[u8; 32]) -> Keys {
    let (mut b, sets) = (k.encode().to_vec(), keys::sets(k.terms.n, k.terms.f, 1 << k.me));
    let at = 132 + 32 * (k.terms.n - 1) + 32 * sets.iter().position(|&x| x == u).unwrap();
    b[at..at + 32].copy_from_slice(seed);
    Keys::forged(&b)
}

/// The MAC of the echo from a cheater to j, on the cheater's keys.
fn echo(k: &Keys, j: usize) -> [u8; 32] {
    let mut both = mldsa::Xof::labelled(b"seed-engine/setup-both");
    for u in keys::sets(k.terms.n, k.terms.f, 1 << k.me | 1 << j) {
        both.absorb(&hash::digest(
            "seed-engine/setup-seed",
            &[&k.seed(u).unwrap(), &k.name, &u.to_le_bytes()],
        ));
    }
    let (both, mut out) = (both.digest64(), [0; 32]);
    k.pair_stream(j, "seed-engine/setup-echo", &[&[k.me as u8, j as u8], &both[..]]).squeeze(&mut out);
    out
}

/// A copy of j in the set-up stores another value of a seed that only j and the f cheaters hold, and that j receives
/// from its maker. The salt of key generation then repeats on this store, and the two messages of round 1 lie under the same pads.
fn two_stores(f: usize, new_salt: bool, label: &str) -> String {
    let n = 2 * f + 1;
    let p = Profile::row(Form::Coarse, f, n, 3).unwrap();
    let up = SetUp::new(&p, label);
    let g = Generation::new(&p, &up, label);
    let sent_to = |j: usize, u: u32| setup::makers(n, u).0 != j && setup::makers(n, u).1 != j;
    let pick = |u: u32| (0..n).find(|&j| u >> j & 1 == 0 && sent_to(j, u)).map(|j| (u, j));
    let (u, j) = keys::sets(n, f, 0).into_iter().find_map(pick).unwrap();
    let corrupt: Vec<usize> = (0..n).filter(|&l| u >> l & 1 == 0 && l != j).collect();
    let mut seed = up.keys[corrupt[0]].seed(u).unwrap();
    seed[0] ^= 1;
    let bent: Vec<Keys> = corrupt.iter().map(|&l| with_seed(&up.keys[l], u, &seed)).collect();
    let mut order: Vec<(usize, u32)> = keys::sets(n, f, 1 << j)
        .into_iter()
        .filter(|&x| sent_to(j, x))
        .map(|x| (setup::makers(n, x).0, x))
        .collect();
    order.sort();
    let mut replies: Vec<Vec<u8>> = up.replies.iter().map(|r| r[j].clone()).collect();
    replies[2][32 * order.iter().position(|x| x.1 == u).unwrap()] ^= 1;
    for k in &bent {
        let at = 32 * (k.me - usize::from(k.me > j));
        replies[3][at..at + 32].copy_from_slice(&echo(k, j));
    }
    let (mut copy, _) = Setup::new(&up.terms, j, &up.kems, &up.seeds[j], &up.bytes[j]).unwrap();
    for reply in &replies[..3] {
        copy = copy.step(reply).unwrap().0;
    }
    let second = copy.finish(&replies[3]).unwrap();
    assert!(second.name == up.keys[j].name && second.encode() != up.keys[j].encode());
    let bytes = if new_salt { fixed("new salt", 0) } else { g.bytes[j] };
    let message = match g.replay(&second, &bytes, 1, |_, _| ()) {
        Ok(m) => m,
        Err(why) => return format!("refused ({why:?})"),
    };
    let (plan, l) = g.host.layout();
    let (squares, lanes) = (plan.place_of(l.trits.1), plan.count(l.trits.0));
    let part = |m: &[u8]| residues(&m[plan.sent_at(squares, j)], lanes);
    let shown = minus(&part(&message), &part(&g.sent[2][j]));
    let mask = plan.parts_of(squares).0.unwrap();
    let read = |k: &Keys| {
        let run = g.run_on(k);
        (run.residues(l.trits.0).to_vec(), run.residues(mask).to_vec())
    };
    let (old, new) = (read(&up.keys[corrupt[0]]), read(&bent[0]));
    let ratio = ring::mul(fq::phi_at(u, j, 0), fq::inverse(fq::phi_at(u, corrupt[0], 0)));
    let (moved, moved_mask) = (scaled(&minus(&new.0, &old.0), ratio), scaled(&minus(&new.1, &old.1), ratio));
    // (x + d)^2 - x^2 gives the point x of j.
    let gap = plus(&scaled(&shown, fq::inverse(fq::lagrange((1 << n) - 1, j))), &moved_mask);
    let point = |i: usize| {
        let d = moved[i];
        ring::mul(ring::sub(gap[i], ring::mul(d, d)), fq::inverse(ring::add(d, d)))
    };
    let panel = set(&corrupt) | 1 << j;
    let mut a = scaled(&(0..lanes).map(point).collect::<Vec<u32>>(), fq::lagrange(panel, j));
    for &c in &corrupt {
        a = plus(&a, &scaled(&read(&up.keys[c]).0, fq::lagrange(panel, c)));
    }
    judge::key(g.pk(), g.s1_from(&a).as_deref()).into()
}

#[test]
fn two_stores_under_one_name_and_a_salt_that_repeats() {
    for f in [2, 4] {
        let each = |new| count(&["one", "two"].map(|label| two_stores(f, new, label)));
        report(
            &format!("two stores, f = {f}"),
            &format!("old salt: {}; new salt: {}", each(false), each(true)),
            "old salt: key in 2 of 2 runs; new salt: refused (Order)",
        );
    }
}

/// A generated key from stores of the set-up and the record.
fn from_stores(g: &Generation, stores: &[Keys]) -> &'static str {
    let (panel, a) = (set(&stores.iter().map(|k| k.me).collect::<Vec<_>>()), g.host.layout().1.trits.0);
    let point = |k: &Keys| scaled(g.run_on(k).residues(a), fq::lagrange(panel, k.me));
    let value = stores.iter().map(point).reduce(|x, y| plus(&x, &y)).unwrap();
    judge::key(g.pk(), g.s1_from(&value).as_deref())
}

/// The seed of the set u, from the record and the ML-KEM seeds of its maker m and of v.
fn seed_from(up: &SetUp, u: u32, v: usize, seed_of_v: &[u8; 64]) -> [u8; 32] {
    let (n, f, name) = (up.terms.n, up.terms.f, up.keys[0].name);
    let (m, next) = setup::makers(n, u);
    let open = |seed: &[u8; 64], from: usize, to: usize| {
        let ciphertext = &up.sent[1][from][1568 * (to - usize::from(to > from))..][..1568];
        *kem::decapsulate(kem::Set::MlKem1024, seed, ciphertext).unwrap()
    };
    let (from_m, from_v) = (open(seed_of_v, m, v), open(&up.seeds[m], v, m));
    let (ends, mut pair) = ([m.min(v) as u8, m.max(v) as u8], [0; 32]);
    let (x, y) = if m < v { (from_m, from_v) } else { (from_v, from_m) };
    hash::oracle("seed-engine/setup-pair", &[&name, &ends, &x, &y]).squeeze(&mut pair);
    if v == next {
        return hash::short(&pair, "seed-engine/setup-key", &[&name, &ends, &u.to_le_bytes()]);
    }
    let list = |w: usize| {
        let sent =
            move |z: &u32| setup::makers(n, *z).0 == m && setup::makers(n, *z).1 != w && z >> w & 1 == 0;
        keys::sets(n, f, 1 << m).into_iter().filter(sent)
    };
    let before: usize = (0..v).filter(|&w| w != m).map(|w| list(w).count()).sum();
    let at = list(v).position(|z| z == u).unwrap();
    let mut pads = vec![0; 32 * (at + 1)];
    hash::prf(&pair, "seed-engine/setup-send", &[&name, &ends, &[m as u8, v as u8]]).squeeze(&mut pads);
    std::array::from_fn(|i| up.sent[2][m][32 * (before + at) + i] ^ pads[32 * at + i])
}

/// A store for holder m with no pair key, from the seeds in the stores that were read and one more seed.
fn built(read: &[Keys], m: usize, u: u32, seed: &[u8; 32]) -> Keys {
    let terms = read[0].terms;
    let mut bytes = [&terms.encode()[..], &[m as u8], &read[0].name, &vec![0; 32 * (terms.n - 1)]].concat();
    for z in keys::sets(terms.n, terms.f, 1 << m) {
        bytes.extend(if z == u { *seed } else { read.iter().find_map(|k| k.seed(z)).unwrap() });
    }
    bytes.resize(read[0].encode().len(), 0);
    Keys::forged(&bytes)
}

#[test]
fn retired_stores_rebuild_a_generated_key() {
    for (f, n) in [(1, 3), (2, 5), (2, 7), (4, 9)] {
        let p = Profile::row(Form::Coarse, f, n, 3).unwrap();
        let up = SetUp::new(&p, "retired");
        let g = Generation::new(&p, &up, "retired");
        let last = |count: usize| up.keys[n - count..].iter().map(again).collect::<Vec<Keys>>();
        let (more, few) = (from_stores(&g, &last(f + 1)), from_stores(&g, &last(f)));
        let u = ((1 << f) - 1) << (n - f);
        let (m, next) = setup::makers(n, u);
        let with = |v: usize, seed: &[u8; 64]| {
            let mut stores = last(f);
            stores.push(built(&stores, m, u, &seed_from(&up, u, v, seed)));
            from_stores(&g, &stores)
        };
        let others: Vec<&str> = (0..n - f).filter(|&v| v != m).map(|v| with(v, &up.seeds[v])).collect();
        let keys = others.iter().filter(|&&x| x == "key").count();
        report(
            &format!("generated, f = {f} of {n}"),
            &format!(
                "f + 1 stores: {more}; f stores: {few}; f stores, the seeds of the maker and of one more: key in \
                 {keys} of {}; with this seed false: {}",
                others.len(),
                with(next, &[3; 64])
            ),
            &format!(
                "f + 1 stores: key; f stores: no key; f stores, the seeds of the maker and of one more: key in \
                 {0} of {0}; with this seed false: no key",
                n - f - 1
            ),
        );
    }
}

/// An imported key from count stores, the record of a batch and the opened nonce of attempt k.
fn from_an_opening(w: &Holders, r: &Record, k: usize, count: usize, psi: &[u32], c: &Poly) -> &'static str {
    let point = |j| scaled(&w.nonces_on(&w.key(j), r)[1280 * k..][..1280], fq::lagrange((1 << count) - 1, j));
    let xi = (0..count).map(point).reduce(|x, y| plus(&x, &y)).unwrap();
    judge::key(w.group.pk(), quotient(psi, &xi, 8, c, &[0; 256]).as_deref())
}

#[test]
fn retired_stores_and_one_opening_give_an_imported_key() {
    for f in [1, 2, 4] {
        let w = Holders::imported(&Profile::row(Form::Coarse, f, 2 * f + 1, 3).unwrap(), "retired import");
        let (r, mut parties) = w.batch(1, "retired import").unwrap();
        let (view, steps) = w.lead(&mut parties[f..], &r.seen, 0, b"approved", None).unwrap();
        let from = |count| from_an_opening(&w, &r, 0, count, &sum(&steps[4], 1280), &view.c);
        let outcome = format!("f + 1 stores: {}; f stores: {}", from(f + 1), from(f));
        report(&format!("imported, f = {f}"), &outcome, "f + 1 stores: key; f stores: no key");
    }
}

/// The dealer of a set-up can form all stores again. It reads the record of one batch and of one honest signing.
#[test]
fn a_dealt_set_up_gives_its_dealer_the_key_from_one_signing() {
    for form in [Form::Coarse, Form::Exact] {
        let p = Profile::row(form, 2, 5, 3).unwrap();
        let up = SetUp::new(&p, "dealt").dealt();
        let w = Holders::imported_on(&p, &up, "dealt");
        let (r, mut parties) = w.batch(32, "dealt").unwrap();
        let signed = |k| w.signed(&mut parties[2..], &r.seen, k, b"approved").map(|(_, view)| (k, view));
        let (k, view) = (0..32).find_map(signed).unwrap();
        let from = |count| from_an_opening(&w, &r, k, count, view.psi.as_flattened(), &view.c);
        let (pk, dealt) = strings(&p, &up, "dealt");
        let named = (&up.keys[0], None, &up.kems[..]);
        let other = import::take(&p, (&OWNER, &[]), named, &pk, &dealt[0], &[1; 32]).err().unwrap();
        let generated = from_stores(&Generation::new(&p, &up, "dealt"), &up.keys[..3]);
        report(
            &format!("a dealt set-up, {form:?}"),
            &format!(
                "the dealer: {}; f stores: {}; of a generated key: {generated}; named as an own run: refused ({other:?})",
                from(3),
                from(2)
            ),
            "the dealer: key; f stores: no key; of a generated key: key; named as an own run: refused (Order)",
        );
    }
}
