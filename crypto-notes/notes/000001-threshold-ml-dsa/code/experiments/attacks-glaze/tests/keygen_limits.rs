//! The limits of section 6 of proofs/glaze-keygen.md and of section 5 of the specification, played as in keygen.rs.
//! All rules of the crate hold in these plays. The part with no image gains only in variants/keygen-bound-on-u0.toml.
mod keygen_common;
use keygen_common::*;

const FOUR: [usize; 4] = [3, 4, 5, 6];
const HIDDEN: u32 = 0b111;

fn word(signs: bool) -> &'static str {
    if signs { "signs" } else { "does not sign" }
}

/// The strings of all parties under a record on which cheaters have changed their openings. Their own runs end on the
/// true openings, and they write these strings anew.
fn strings(g: &Rig, ring: &mut Ring, cheaters: &[usize], record: &[u8]) -> Vec<Vec<u8>> {
    ring.truly(4, cheaters).unwrap();
    let held = g.held(cheaters, 1, ring);
    let string = |i| {
        if cheaters.contains(&i) {
            g.plan.restring(&ring.end(i).string, record, &held)
        } else {
            ring.end(i).string.clone()
        }
    };
    (0..7).map(string).collect()
}

/// Limit 1. Cheaters add the image of a short vector e before they commit.
#[test]
fn veto_by_a_false_image() {
    for cheaters in [&[4, 5, 6][..], &[5, 6]] {
        let g = Rig::new(&[], false);
        let play = || {
            let (p, mut ring, e, set) = (&g.plan, g.ring(1), short(11), [0, 1, 2, 3, 4]);
            let by = p.image(&ring.until(3)?.names().rho, &residues(&e));
            let (record, cert) =
                committed(&g, &mut ring, cheaters, |c, op| shift(op, 0, &vanishing(&by, &[0, 1, 2, 3], c)))?;
            let strings = strings(&g, &mut ring, cheaters, &record);
            let signs = |mend: i64| {
                let mut keys = g.keys(&record, &cert, &set, |i| strings[i].clone());
                add(&mut keys[4].share, 6 * mend, &e);
                word(signs(&g.group(&record, &cert), keys, g.seeds))
            };
            // All seven stores, once the cheaters' machines are clean.
            let all: Held = strings.iter().flat_map(|s| p.stored(s)).collect();
            let whole = judged(p, &record, &cert, &p.pieces(&ring.names(), &all, |_| 1));
            Ok(format!(
                "a set {} on its shares and {} once a cheater adds c e; all pieces: {whole}",
                signs(0),
                signs(1)
            ))
        };
        let expected = if cheaters.len() == 3 {
            "a set does not sign on its shares and signs once a cheater adds c e; all pieces: certified, and no forgery"
        } else {
            "party 0 refuses in round 5 (Test)"
        };
        report(&format!("{} cheaters add an image", cheaters.len()), &told(play()), expected);
    }
}

/// Limit 1. One cheater adds (x, -A x) to its part of u_0, with x short.
#[test]
fn veto_by_a_part_with_no_image() {
    let g = Rig::new(&[], true);
    let play = || {
        let (p, mut ring) = (&g.plan, g.ring(1));
        let (rho, mut x) = (ring.until(3)?.names().rho, residues(&short(11)));
        x[5..].fill([0; 256]);
        let by = [&x[..5], &plus(&x[5..], -1, &p.image(&rho, &x))].concat();
        let (record, cert) = committed(&g, &mut ring, &[6], |_, op| shift(op, 0, &by))?;
        let signs = |mend: i64| {
            let keys = g.keys(&record, &cert, &[0, 1, 2, 3, 4], |i| ring.end(i).string.clone());
            let mut group = std::sync::Arc::into_inner(g.group(&record, &cert)).unwrap();
            *group.parts().centre = Some(centred(&plus(&p.opened(&record).0, -mend, &by)));
            word(signs(&group.into(), keys, g.seeds))
        };
        let moved = if p.key(&rho, ring.sent(4)).1 == p.opened(&record).1 { "stays" } else { "moves" };
        Ok(format!("t {moved}; an honest set {}, and {} for a coordinator that knows x", signs(0), signs(1)))
    };
    report("one cheater adds a part with no image", &told(play()), "party 0 refuses in round 5 (Test)");
}

/// Limit 2. Some honest runs are copied after round 3, and the copies open on the first list. With T points in hand
/// the cheaters commit again. With one point short they take the polynomial of lower degree.
#[test]
fn copies_open_on_a_side_list() {
    let plays = [
        (false, &FOUR[..], 1, "certified, and a forgery passes"),
        (true, &FOUR, 1, "certified, and a forgery passes"),
        (false, &[4, 5, 6], 2, "certified, and a forgery passes"),
        (false, &FOUR, 0, "certified, and no forgery"),
        (false, &[4, 5, 6], 1, "certified, and no forgery"),
        (false, &[5, 6], 3, "party 0 refuses in round 5 (Test)"),
    ];
    for (lab, cheaters, copies, expected) in plays {
        let g = Rig::new(&[], lab);
        let play = || {
            let (p, mut ring) = (&g.plan, g.ring(1));
            let rho = ring.until(3)?.names().rho;
            let side = |i: usize| {
                let replies: Vec<_> = (1..4).map(|round| reply(ring.sent(round), i)).collect();
                p.point(i, &p.copy(&g.machines[i], &g.starts(1)[i], &replies).unwrap().1.all)
            };
            let points: Vec<_> = (0..copies).chain(cheaters.iter().copied()).map(side).collect();
            let by = plus(&p.image(&rho, &residues(&short(11))), -1, &through(&points, 0));
            let honest = g.others(cheaters);
            let zeros = &honest[..honest.len().min(4)];
            if !lab {
                let (record, cert) =
                    committed(&g, &mut ring, cheaters, |c, op| shift(op, 0, &vanishing(&by, zeros, c)))?;
                return Ok(judged(p, &record, &cert, &short(11)));
            }
            // The value at zero becomes the image of the short vector, so the key is this vector less u_0.
            let (record, cert) =
                committed(&g, &mut ring, cheaters, |c, op| shift(op, 11, &vanishing(&by, zeros, c)))?;
            Ok(judged(p, &record, &cert, &centred(&plus(&residues(&short(11)), -1, &p.opened(&record).0))))
        };
        let name = format!("{} cheaters and {copies} copies, {}", cheaters.len(), g.class());
        report(&name, &told(play()), expected);
    }
}

/// Limit 2. A key is certified. Then machines start again on the old count and bytes, and cheaters who know the old
/// openings commit to others.
#[test]
fn runs_played_again() {
    let g = Rig::new(&[], false);
    let (p, mut first) = (&g.plan, g.ring(1));
    first.until(5).unwrap();
    let (mut again, t) = (g.ring(1), p.opened(&first.end(0).record).1);
    let same = again.until(5).unwrap().end(0).record == first.end(0).record;
    report("all parties repeat", if same { "the same record" } else { "another record" }, "the same record");
    let plant = |cheaters: &[usize], start: Option<Start>| {
        let mut starts = g.starts(1);
        starts[0] = start.unwrap_or(starts[0]);
        let mut ring = Ring::start(p, &g.machines, &starts)?;
        let by = plus(&p.image(&ring.until(3)?.names().rho, &residues(&short(11))), -1, &t);
        let zeros = &g.others(cheaters)[..4];
        committed(&g, &mut ring, cheaters, |c, op| shift(op, 0, &vanishing(&by, zeros, c)))
    };
    let judge =
        |made: Result<(Vec<u8>, Vec<u8>), Stop>| told(made.map(|(r, c)| judged(p, &r, &c, &short(11))));
    let three = [4, 5, 6];
    report(
        "all honest runs repeat, beside 3 cheaters",
        &judge(plant(&three, None)),
        "certified, and a forgery passes",
    );
    report("the same beside 2 cheaters", &judge(plant(&[5, 6], None)), "party 0 refuses in round 5 (Test)");
    let kept = plant(&three, None).map(|(record, mut cert)| {
        cert[..4627].copy_from_slice(&first.end(0).signature);
        (record, cert)
    });
    report("party 0 has signed the first record alone", &judge(kept), "no certificate");
    let (count, bytes) = (Start(2, g.starts(1)[0].1), Start(1, g.starts(2)[0].1));
    report("party 0 has new bytes", &judge(plant(&three, Some(bytes))), "certified, and no forgery");
    report("party 0 has the next count", &judge(plant(&three, Some(count))), "certified, and no forgery");
}

/// Limit 3. The adversary holds four stores and the recorded messages of round 1, and later reads a lasting seed.
#[test]
fn lasting_seed_and_a_recording() {
    let first = Rig::new(&[], false);
    let mut second = Rig::new(&[], false);
    second.plan = Plan::new(&[1], &[], false, &second.machines);
    for (g, name) in [(&first, "first"), (&second, "second")] {
        let (p, mut ring) = (&g.plan, g.ring(1));
        ring.until(5).unwrap();
        let stores: Held = FOUR.iter().flat_map(|&c| p.stored(&ring.end(c).string)).collect();
        for (i, role, expected) in [(1, "a holder", "a forgery passes"), (0, "the dealer", "no forgery")] {
            let opened = p.received(&g.machines[i], ring.sent(1));
            let right = opened.iter().filter(|(h, seed)| p.stored(&ring.end(i).string)[h] == **seed).count();
            let held: Held = opened.into_iter().chain(stores.clone()).collect();
            let end =
                judged(p, &ring.end(0).record, &listed(ring.sent(5)), &p.pieces(&ring.names(), &held, |_| 1));
            let dealt = p.dealt(i, i).len();
            report(
                &format!("the seed of {role} of the hidden seed, {name} description"),
                &format!("it opens {right} of 15 seeds, all but those that the party dealt; {end}"),
                &format!(
                    "it opens {} of 15 seeds, all but those that the party dealt; certified, and {expected}",
                    15 - dealt
                ),
            );
        }
    }
}

/// Limit 4. The coordinator alone ends each run once the coins or the openings show a value that it does not want.
#[test]
#[ignore = "2 minutes"]
fn restarts_set_bits() {
    let g = Rig::new(&[], false);
    let low = |ring: &mut Ring, of_t: bool| -> Result<u32, Stop> {
        let rho = ring.until(2)?.names().rho;
        Ok(if of_t { g.plan.key(&rho, ring.until(4)?.sent(4)).1[0][0] } else { rho[0].into() })
    };
    let mean = |bits: u32, of_t: bool| {
        let kept = |&run: &u32| {
            let mut ring = g.ring(run);
            low(&mut ring, of_t).is_ok_and(|x| x % (1 << bits) == 0)
                && ring.until(5).is_ok_and(|r| g.plan.verify(&r.end(0).record, &listed(r.sent(5))).is_some())
        };
        let from = (bits + 1) << 12;
        format!("{:.0}", f64::from((from + 1..).filter(kept).nth(11).unwrap() - from) / 12.0)
    };
    let outcome = [0, 2, 4, 6].map(|bits| mean(bits, false)).join(", ");
    report(
        "runs for a certified key with 0, 2, 4 and 6 chosen bits of rho, in the mean of 12",
        &outcome,
        "1, 4, 13, 62",
    );
    let outcome = [0, 2, 4].map(|bits| mean(bits, true)).join(", ");
    report("the same for 0, 2 and 4 bits of t", &outcome, "1, 5, 18");
    let refused = [0, 1].map(|over| g.plan.start(&g.machines[0], &Start((1 << 20) + over, [1; 64])).err());
    report("the counts 2^20 and 2^20 + 1", &format!("{refused:?}"), "[None, Some(Refused)]");
}

/// Limit 5. The key lists one set. Parties keep the seeds of their runs.
#[test]
fn any_t_parties_form_the_key() {
    let g = Rig::new(&[0b11111], false);
    let mut ring = g.ring(1);
    ring.until(5).unwrap();
    for (parties, expected) in [(&[2, 3, 4, 5, 6][..], "a forgery passes"), (&FOUR, "no forgery")] {
        let key = g.plan.pieces(&ring.names(), &g.held(parties, 1, &ring), |_| 1);
        let outcome = judged(&g.plan, &ring.end(0).record, &listed(ring.sent(5)), &key);
        report(
            &format!("parties {parties:?}, with one listed set 0 to 4"),
            &outcome,
            &format!("certified, and {expected}"),
        );
    }
}

/// Section 5. Four cheaters write a string for party 0 from the public record and seeds of their own.
#[test]
fn a_false_string_loads() {
    let g = Rig::new(&[0b11111, 0b1111001], false);
    let (p, mut ring) = (&g.plan, g.ring(1));
    ring.until(5).unwrap();
    let (record, cert, held) = (&ring.end(0).record, listed(ring.sent(5)), g.held(&FOUR, 1, &ring));
    // The entries are those of a cheater, and the pair keys with cheaters are the true ones.
    let (own, from) = (&ring.end(3).string, 2 + record.len());
    let key = |j: usize| {
        let at = if j < 3 {
            [j as u8; 32]
        } else {
            p.restring(&ring.end(j).string, record, &held)[from..from + 32].try_into().unwrap()
        };
        at.to_vec()
    };
    let body = [(1..7).flat_map(key).collect(), own[from + 192..own.len() - 32].to_vec()].concat();
    let string = p.string(record, 0, &body);
    let strings = |i: usize| if i == 0 { string.clone() } else { ring.end(i).string.clone() };
    let pool = |set: &[usize]| match release(&g, record, &cert, g.keys(record, &cert, set, strings)) {
        Ok(_) => "a release".into(),
        Err(e) => format!("the pool ends ({e:?})"),
    };
    let outcome = match p.load(record, 0, &string, &cert) {
        Err(e) => format!("the load refuses ({e:?})"),
        Ok(_) => format!(
            "it loads; beside honest signers {}, beside cheaters alone {}",
            pool(&[0, 1, 2, 3, 4]),
            pool(&[0, 3, 4, 5, 6])
        ),
    };
    let expected = "it loads; beside honest signers the pool ends (Nobody), beside cheaters alone a release";
    report("a string that cheaters wrote", &outcome, expected);
    let mut torn = string.clone();
    torn[from] ^= 1;
    let outcome = format!("{:?}", p.load(record, 0, &torn, &cert).err());
    report("the same with one bit of the body changed, with the old tag", &outcome, "Some(Test)");
}

/// Limit 2. A key is certified. Copies of party 0 take another seed for a set whose other holders are corrupt, beside the
/// recorded tags of parties 1 and 2, so name, salt and hidden seed stay. The dealer takes the best of some seeds, by
/// (K4) on the part of the rest that it knows in the set where the two other holders are idle. The play counts
/// refusals, and calc/security/randomness-glaze-keygen-replays.py estimates in a model what such refusals tell.
fn copies(g: &Rig, count: u64, best: u64, salted: bool) -> String {
    let (p, mut ring) = (&g.plan, g.ring(1));
    let names = ring.until(5).unwrap().names();
    let (held, guessed) =
        (g.held(&FOUR, 1, &ring), Names { salt: if salted { names.salt } else { [0; 64] }, ..names });
    let set = p.holders.iter().find(|h| h.0 & HIDDEN == 1 && h.1 != 0).unwrap().0;
    let [alone, idle, _] = p.weights()[..] else { panic!() };
    let d = glaze::params::derive(&glaze::list::row(101).unwrap());
    let wide =
        |j: usize| if j < 5 { d.var1.0 as f64 / d.var1.1 as f64 } else { d.var2.0 as f64 / d.var2.1 as f64 };
    let seeded =
        |x: u64| held.clone().into_iter().chain([(set, g.seeds.get("other", 0, x))]).collect::<Held>();
    let length = |other: &Held| {
        let mut part = vec![[0; 256]; 11];
        add(&mut part, (1 << 30) - i64::from(alone + 2 * idle), &p.draw(&guessed, set, other));
        members(set & !1)
            .iter()
            .for_each(|c| add(&mut part, -i64::from(idle), &p.draw(&guessed, 1 | 1 << c, other)));
        let mut gamma = [0.0; 128];
        for (j, x) in part.iter().enumerate() {
            let values = attacks_glaze::roots::ints_at_roots(x);
            (0..128).for_each(|z| gamma[z] += values[z].norm2() / wide(j));
        }
        let mean = gamma.iter().sum::<f64>() / 128.0;
        p.row.format.tau() as f64 * mean
            + p.row.format.spread_hundredths() as f64 / 100.0
                * (gamma.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / 128.0).sqrt()
    };
    let verdict = |x: u64| {
        let tries = (0..best).map(|y| seeded(best * x + y)).map(|other| (length(&other), other));
        let other = tries.max_by(|a, b| a.0.total_cmp(&b.0)).unwrap().1;
        fed(g, &ring, &FOUR, &other).err().map(|stop| stop.to_string())
    };
    let part = |w: u64| (0..count / 8).map(|x| verdict(8 * x + w)).collect::<Vec<_>>();
    let all = side_by_side((0..8).collect(), part).concat();
    let refused = all.iter().filter(|v| v.as_deref() == Some("party 0 refuses in round 3 (Own)")).count();
    format!("{} copies commit, and {refused} fail the key check", all.iter().filter(|v| v.is_none()).count())
}

/// A seed that an honest party holds too cannot change.
#[test]
fn verdicts_of_one_copy() {
    let g = Rig::new(&[], false);
    let mut ring = g.ring(1);
    ring.until(5).unwrap();
    let plays =
        [(1, "cheaters", "it commits"), (0b11, "party 1 and a cheater", "party 0 refuses in round 3 (Test)")];
    for (honest, holders, expected) in plays {
        let mut other = g.held(&FOUR, 1, &ring);
        other.insert(g.plan.holders.iter().find(|h| h.0 & HIDDEN == honest && h.1 > 2).unwrap().0, [7; 32]);
        let outcome =
            fed(&g, &ring, &FOUR, &other).err().map_or("it commits".into(), |stop| stop.to_string());
        report(
            &format!("a copy with another seed for a set whose other holders are {holders}"),
            &outcome,
            expected,
        );
    }
}

#[test]
#[ignore = "6 minutes"]
fn verdicts_of_many_copies() {
    let g = Rig::new(&[], false);
    let line = |refused: usize| format!("{} copies commit, and {refused} fail the key check", 2000 - refused);
    report("2000 copies, each on one seed", &copies(&g, 2000, 1, true), &line(2));
    report("2000 copies, each on the best of 128 seeds", &copies(&g, 2000, 128, true), &line(24));
    report("the same, picked under another salt", &copies(&g, 2000, 128, false), &line(3));
}
