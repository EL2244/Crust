//! Nunatak on cores beside other lists of holders: later set-ups with strangers, reports, and an impostor's import.
#![cfg(feature = "cores")]
use attacks_nunatak::cores::{Generation, Holders, SetUp, set, slots, solve, strings, sum, take, zeros};
use attacks_nunatak::ring::{plus, polys, quotient, s1_from_s2, scaled};
use attacks_nunatak::{judge, linear, report};
use harness::seed::fixed;
use mldsa::{Q, ring};
use nunatak_cores::Approval;
use nunatak_cores::items::Name;
use nunatak_cores::key::{GROUP_BYTES, Share};
use nunatak_cores::profile::{Form, Profile};
use seed_engine::fq::{self, F};
use seed_engine::hash;
use seed_engine::keys::{Origin, Terms};
use seed_engine::setup::{self, Setup};

/// The true key on its set-up, with the lasting seeds of its holders.
fn committee(p: &Profile, imported: bool) -> (Holders, SetUp) {
    let w = if imported { Holders::imported(p, "true") } else { Holders::generated(p, "true") };
    (w, SetUp::new(p, "true"))
}

/// A later set-up on a list in which the holders in honest keep their seeds, and strangers fill the other numbers
/// with shares of zeros. The callers of the honest holders hand each its stored share with the new keys.
fn later(w: &Holders, seeds: Vec<[u8; 64]>, honest: &[usize], copied: bool) -> Result<Holders, String> {
    let kems: Vec<_> = seeds.iter().map(setup::kem_key).collect();
    let holders = if copied { w.terms.holders } else { setup::holders(&kems).unwrap() };
    let start =
        |&j: &usize| Setup::new(&Terms { holders, ..w.terms }, j, &kems, &seeds[j], &[1; 64]).map(|_| ());
    honest.iter().try_for_each(start).map_err(|why| format!("set-up refused ({why:?})"))?;
    let keys = SetUp::among(&w.p, seeds, Some(holders), "later").unwrap().keys;
    let share = |j: usize| if honest.contains(&j) { w.share(j) } else { zeros(&w.shares[0], &keys[j]) };
    let next = Holders::of(&(0..w.p.n).map(share).collect::<Vec<Share>>(), &keys);
    honest
        .iter()
        .try_for_each(|&j| next.party(j).map(|_| ()))
        .map_err(|why| format!("keys refused ({why:?})"))?;
    Ok(next)
}

/// The points of s2 at the honest holder j, from one approval on a set-up whose other lines the adversary plays.
fn point_of_s2(w: &Holders, up: &SetUp, j: usize, copied: bool) -> Result<Vec<u32>, String> {
    let seed = |l: usize| if l == j { up.seeds[j] } else { fixed("stranger", (16 * j + l) as u64) };
    let next = later(w, (0..w.p.n).map(seed).collect(), &[j], copied)?;
    let (r, mut parties) = next.batch(2, "later").unwrap();
    let k = r.seen.attempts.iter().position(|a| !a.0).unwrap();
    let mine: Vec<usize> = (0..w.p.n).filter(|&l| l != j).take(w.p.f + 1).collect();
    let item = |l: usize| &parties[l].item(&Name { batch: r.seen.digest, index: 2 * k + 1 }).unwrap().points;
    let core =
        mine.iter().fold(vec![0; 1536], |s, &l| plus(&s, &scaled(item(l), fq::lagrange(set(&mine), l))));
    let message = format!("approved by {j}");
    let (view, steps) = next.lead(&mut parties[w.p.f..], &r.seen, k, message.as_bytes(), None).unwrap();
    let factor = ring::mul(Q - 16, fq::lagrange(set(&w.signers()), j));
    Ok(quotient(&sum(&steps[1], 1536), &core, factor, &view.c, &[0; 256]).unwrap())
}

/// Nobody is corrupt. Each of f + 1 holders runs a set-up with strangers and approves one message.
#[test]
fn later_set_ups_with_strangers() {
    for (form, f, imported) in [
        (Form::Exact, 1, false),
        (Form::Coarse, 1, false),
        (Form::Exact, 1, true),
        (Form::Coarse, 1, true),
        (Form::Coarse, 2, false),
        (Form::Exact, 2, true),
    ] {
        let (w, up) = committee(&Profile::row(form, f, 2 * f + 1, 1).unwrap(), imported);
        let from = |holders: &[usize], copied: bool| -> Result<String, String> {
            let mut s2 = vec![0; 1536];
            for &j in holders {
                s2 = plus(&s2, &scaled(&point_of_s2(&w, &up, j, copied)?, fq::lagrange(set(holders), j)));
            }
            let s1 = s1_from_s2(w.group.matrix(), w.group.t().as_flattened(), &s2);
            Ok(judge::key(w.group.pk(), s1.as_deref()).into())
        };
        let [all, few, own] = [(0, true), (1, true), (0, false)]
            .map(|(less, copied)| from(&w.signers()[less..], copied).unwrap_or_else(|why| why));
        report(
            &format!("{form:?}, f = {f}, {}", if imported { "imported" } else { "generated" }),
            &format!("copied digest: {all}, from f holders {few}; own digest: {own}"),
            "copied digest: set-up refused (Order), from f holders set-up refused (Order); \
             own digest: keys refused (Order)",
        );
    }
}

/// Four holders with f = 1. The later list has holders 0 and 2 under their own keys, a stranger at number 1 and
/// another honest machine at number 3. The sum that the stranger tests is linear in the tag key of the true holder 1
/// and in two other vectors.
#[test]
fn one_foreign_line_shows_a_tag_key() {
    let (w, up) = committee(&Profile::row(Form::Coarse, 1, 4, 1).unwrap(), false);
    let seeds = vec![up.seeds[0], fixed("stranger", 1), up.seeds[2], fixed("another machine", 3)];
    let next = match later(&w, seeds, &[0, 2], true) {
        Ok(next) => next,
        Err(why) => return report("one foreign line", &why, "set-up refused (Order)"),
    };
    let batch = |b: usize| {
        let (r, mut parties) = next.batch(64, &format!("later {b}")).unwrap();
        let one = |k: usize| {
            let (zeta, shown) = parties[1].attempt(&r.seen.digest, k).map(|a| (a.zeta[0], a.shown.0))?;
            let own =
                |part| &parties[1].item(&Name { batch: r.seen.digest, index: 2 * k + part }).unwrap().points;
            let own = slots(own(0), own(1));
            let (view, steps) = next.lead(&mut parties[1..], &r.seen, k, b"approved", None).unwrap();
            let toward = next.toward(1, &r.seen, k, b"approved", &view, &steps);
            let tested = toward.plus(&zeta.scale(fq::lagrange(0b110, 1))).plus(&shown);
            let (opened, mut c) = (slots(&sum(&steps[2], 1280), &sum(&steps[1], 1536)), view.c);
            ring::ntt(&mut c);
            Some([opened, own, c.map(F::embed).to_vec(), vec![tested]].concat())
        };
        (0..64).filter_map(one).collect::<Vec<_>>()
    };
    let rows: Vec<Vec<F>> = linear::each(13, batch).concat();
    let truth = w.share(1).opened().2[2].to_vec();
    let from = |count: usize| match solve(rows[..count].to_vec(), 768) {
        Some(x) => format!("{} of 256 elements", x.iter().zip(&truth).filter(|(a, b)| a == b).count()),
        None => "too few equations".into(),
    };
    let outcome = format!("768 attempts: {}; 767 attempts: {}", from(768), from(767));
    report("one foreign line", &outcome, "set-up refused (Order)");
}

/// s1 from the shares of these holders.
fn from_shares(w: &Holders, holders: &[usize]) -> &'static str {
    let point = |&j: &usize| scaled(w.share(j).opened().0.as_flattened(), fq::lagrange(set(holders), j));
    let mut s1 = polys(&holders.iter().map(point).reduce(|x, y| plus(&x, &y)).unwrap());
    s1.iter_mut().for_each(ring::intt);
    judge::key(w.group.pk(), Some(s1.as_flattened()))
}

/// A reader wants a generated key of a list of five with f = 2, in which holders 3 and 4 cheat. Holders 0 to 2 report
/// truly on another key that they hold, and the cheaters repeat these reports. The crate forms reports, and their
/// test is the caller's, so it stands here. The play lists the tests that refuse each key.
#[test]
fn reports_on_a_weaker_key() {
    let row = |f, n| Profile::row(Form::Coarse, f, n, 3).unwrap();
    let (wanted, up) = (row(2, 5), SetUp::new(&row(2, 5), "true"));
    let refused_by = |w: &Holders| {
        let reports: Vec<_> = (0..3).map(|j| w.share(j).report(&w.key(j)).unwrap()).collect();
        let tests = [
            ("name and key", reports.iter().all(|r| r.kid == reports[0].kid && r.tr == *w.group.tr())),
            ("list", reports.iter().all(|r| r.holders == up.terms.holders)),
            ("profile", reports.iter().all(|r| r.profile == wanted.encode())),
            ("origins", reports.iter().all(|r| r.keys == Origin::Run && r.shares == Origin::Run)),
        ];
        let refusing: Vec<&str> = tests.iter().filter(|t| !t.1).map(|t| t.0).collect();
        if refusing.is_empty() { "no test".into() } else { refusing.join(" and ") }
    };
    let generated = |p: &Profile, up: &SetUp| Holders::of(&Generation::new(p, up, "weak").shares, &up.keys);
    let lower = SetUp::among(&row(1, 5), up.seeds.clone(), None, "lower").unwrap();
    let beside = |p: &Profile, kept: usize| {
        let seed = |l: usize| if l < kept { up.seeds[l] } else { fixed("stranger", l as u64) };
        generated(p, &SetUp::among(p, (0..p.n).map(seed).collect(), None, "beside").unwrap())
    };
    for (key, w, held, expected) in [
        ("the wanted key", generated(&wanted, &up), &[3, 4][..], ("no test", "no key")),
        ("f = 1 on the same list", generated(&row(1, 5), &lower), &[3, 4], ("profile", "key")),
        ("two strangers join, f = 3 of 7", beside(&row(3, 7), 5), &[3, 4, 5, 6], ("list and profile", "key")),
        ("two strangers at 3 and 4", beside(&wanted, 3), &[3, 4], ("list", "no key")),
        (
            "an import by a stranger",
            Holders::imported_on(&wanted, &up, "weak"),
            &[0, 1, 2, 3, 4],
            ("origins", "key"),
        ),
    ] {
        // The owner of an import has made all shares.
        let outcome = format!("refused by {}; the adversary: {}", refused_by(&w), from_shares(&w, held));
        report(key, &outcome, &format!("refused by {}; the adversary: {}", expected.0, expected.1));
    }
}

/// A false owner imports the public key of a generated key on its set-up. Each string has the vectors of another
/// split, so the points of the three holders lie on no common line. The callers take it although they hold a share under this public key.
#[test]
fn an_impostor_imports_the_public_key_on_the_true_set_up() {
    let p = Profile::row(Form::Coarse, 1, 3, 3).unwrap();
    let ((w, up), impostor) = (committee(&p, false), [6; 64]);
    let string = |j: usize, kid: Option<[u8; 64]>| {
        let own = strings(&p, &up, &format!("impostor {j}")).1.remove(j);
        let mut s =
            [&w.shares[j][..GROUP_BYTES + 1], &[5; 64], &own[GROUP_BYTES + 65..own.len() - 64]].concat();
        s[68..132].fill(0);
        let name =
            hash::digest("nunatak-cores/import", &[&impostor, &up.keys[0].name, &[5; 64], &s[..GROUP_BYTES]]);
        s[68..132].copy_from_slice(&kid.unwrap_or(name));
        hash::end("nunatak-cores/string", &mut s);
        take(&p, &impostor, (&up, j), w.group.pk(), &s)
    };
    let shares: Vec<Share> = (0..3).map(|j| string(j, None).unwrap()).collect();
    let fake = Holders::of(&shares, &up.keys);
    assert!(fake.group.tr() == w.group.tr() && fake.group.kid != w.group.kid);
    let signed = |w: &Holders| {
        let (r, mut parties) = w.batch(32, "impostor").unwrap();
        (0..32).filter(|&k| w.sign(&mut parties[1..], &r.seen, k, b"m").is_some()).count()
    };
    let crossed = w.party(1).unwrap().sign(&Approval::new(&fake.group, b"", b"m").unwrap(), &[]);
    report(
        "an impostor",
        &format!(
            "string under the true name refused ({:?}); a batch passes and gives {} signatures, against {} under the \
             true name; its approval refused at the true share ({:?})",
            string(0, Some(w.group.kid)).err().unwrap(),
            signed(&fake),
            signed(&w),
            crossed.unwrap_err()
        ),
        "string under the true name refused (Order); a batch passes and gives 0 signatures, against 5 under the true \
         name; its approval refused at the true share (Order)",
    );
}
