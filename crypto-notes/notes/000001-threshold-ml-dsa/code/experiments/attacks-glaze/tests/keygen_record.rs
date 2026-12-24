//! The rules of section 6 of proofs/glaze-keygen.md on the record, on the parts of u_0, on the key check and on the
//! numbers, played as in keygen.rs.
mod keygen_common;
use glaze_keygen::Abort;
use keygen_common::*;

const FOUR: [usize; 4] = [3, 4, 5, 6];
const HIDDEN: u32 = 0b111;

/// Party 0 opens on a first list. Then four cheaters form second commitments for parties 1 and 2, to the same parts
/// or to parts that plant a key.
#[test]
fn list_second_commitments() {
    for plant in [false, true] {
        let g = Rig::new(&[], false);
        let play = || {
            let (p, mut ring) = (&g.plan, g.ring(1));
            let names = ring.until(3)?.names();
            ring.truly(3, &[0, 3, 4, 5, 6])?;
            let first = ring.sent(4).to_vec();
            let points: Vec<_> = [0, 3, 4, 5, 6].iter().map(|&j| p.point(j, &first[j].all)).collect();
            let by = plus(&p.image(&names.rho, &residues(&short(11))), -1, &through(&points, 0));
            let (mut third, mut second) = (ring.sent(3).to_vec(), first.clone());
            for c in FOUR {
                let end = second[c].all.len() - 32;
                second[c].all[end..].copy_from_slice(&first[0].all[..32]);
                if plant {
                    shift(&mut second[c].all, 0, &vanishing(&by, &[0, 1, 2], c));
                }
                third[c].all = p.com(&names.sid, c, &second[c].all);
            }
            ring.some(3, &[1, 2], |_| third.clone())?;
            let honest: Vec<_> = (0..3).map(|h| (h, ring.sent(4)[h].all.clone())).collect();
            ring.some(4, &[0, 1, 2], |h| with(if h == 0 { &first } else { &second }, &honest))?;
            let record = &ring.end(1).record;
            Ok(judged(p, record, &ring.certificate(record, &g.of(&FOUR)), &short(11)))
        };
        let aim = if plant { "to planted images" } else { "to the same parts" };
        report(
            &format!("second commitments after the first honest image, {aim}"),
            &told(play()),
            "no certificate",
        );
    }
}

/// A key is certified. A copy of party 0 takes another seed from a corrupt dealer, and the cheaters keep t in place.
#[test]
fn list_string_of_a_copy() {
    let g = Rig::new(&[], false);
    let play = || {
        let (p, mut ring) = (&g.plan, g.ring(1));
        let names = ring.until(5)?.names();
        let (record, cert, held) =
            (ring.end(0).record.clone(), listed(ring.sent(5)), g.held(&FOUR, 1, &ring));
        let set = p.holders.iter().find(|h| h.0 & HIDDEN == 1 && h.1 != 0).unwrap().0;
        let mut other = held.clone();
        other.insert(set, [7; 32]);
        let (copy, sent) = fed(&g, &ring, &FOUR, &other)?;
        let mut apart = p.draw(&names, set, &other);
        add(&mut apart, -1, &p.draw(&names, set, &held));
        let zero = vec![[0; 256]; 6];
        let off = plus(&zero, p.weight(set, 0), &p.image(&names.rho, &residues(&apart)));
        let points = [(0, zero.clone()), (1, off), (2, zero.clone()), (3, zero)];
        let (mut third, mut fourth) = (with(ring.sent(3), &[(0, sent.all)]), ring.sent(4).to_vec());
        for c in FOUR {
            shift(&mut fourth[c].all, 0, &through(&points, c as u32 + 1));
            third[c].all = p.com(&names.sid, c, &fourth[c].all);
            third[c].to[0] = p.agree(&names, c, 0, &other);
        }
        let Step::Sent(copy, opening) = p.step(copy, &reply(&third, 0)).map_err(|e| Stop(4, 0, e))? else {
            panic!()
        };
        fourth[0] = opening;
        let Step::Signed(end) = p.step(copy, &reply(&fourth, 0)).map_err(|e| Stop(5, 0, e))? else {
            panic!()
        };
        let share = |string: &[u8]| {
            Ok(keys(&p.load(&record, 0, string, &cert)?, 101, &[0, 1, 2, 3, 4])?.share.clone())
        };
        Ok(match share(&end.string) {
            Err::<_, Abort>(e) => format!("the load refuses ({e:?})"),
            Ok(x) => {
                let noise = |string| p.draw(&names, 1, &p.stored(string));
                let (a, b) = (
                    equal(&x, &share(&ring.end(0).string).unwrap()),
                    equal(&noise(&end.string), &noise(&ring.end(0).string)),
                );
                format!("it loads; the share keeps {a} of 2816 values, and the noise of the party alone {b}")
            }
        })
    };
    report("the string of a copy under the true certificate", &told(play()), "the load refuses (Refused)");
}

fn bare_part(g: &Rig, cheaters: &[usize]) -> String {
    let (p, mut ring) = (&g.plan, g.ring(1));
    let names = ring.until(4).unwrap().names();
    let (held, l) = (g.held(cheaters, 1, &ring), p.row.format.l());
    let dealt = p.pieces(&names, &held, |h| p.holders.contains(&(h, 0)).into());
    let bare = plus(&unpack(&ring.sent(4)[0].all)[..p.polys()], -1, &residues(&dealt));
    let less = cheaters.iter().fold(bare.clone(), |v, &c| plus(&v, -1, &p.mask(&names, 0, c, &held)));
    // For each polynomial the cheaters keep the shorter of the two.
    let shorter = |(a, b): (&Poly, &Poly)| if mldsa::ring::norm(a) < mldsa::ring::norm(b) { *a } else { *b };
    let got = centred(&bare.iter().zip(&less).map(shorter).collect::<Vec<_>>());
    // The judge reads the run of the dealer.
    let mut truth = p.draw(&names, p.holders[0].0, &g.held(&[0], 1, &ring));
    add(&mut truth, 1, &p.psi(&names, &g.machines[0], &g.starts(1)[0]));
    let (a, b) = (equal(&got[..l], &truth[..l]), equal(&got[l..], &truth[l..]));
    format!("{a} of 1280 and {b} of 1536 values are those of the hidden piece plus one noise")
}

/// T - 1 cheaters take the pieces and masks that they know off the part of the dealer of the hidden seed.
#[test]
fn masks() {
    let expected = "0 of 1280 and 0 of 1536 values are those of the hidden piece plus one noise";
    report("the part of the dealer, recentred", &bare_part(&Rig::new(&[], true), &FOUR), expected);
}

/// The same on the row 13 of 19.
#[test]
#[ignore = "1 minute"]
fn masks_at_13_of_19() {
    let expected = "0 of 1280 and 0 of 1536 values are those of the hidden piece plus one noise";
    report(
        "the part of the dealer, 13 of 19",
        &bare_part(&Rig::large(), &(7..19).collect::<Vec<_>>()),
        expected,
    );
}

fn noises(g: &Rig, cheaters: &[usize], name: &str) {
    let (p, mut ring) = (&g.plan, g.ring(1));
    let names = ring.until(5).unwrap().names();
    let (record, cert, held) = (&ring.end(0).record, listed(ring.sent(5)), g.held(cheaters, 1, &ring));
    // Each cheater reads its noise off its own opening.
    let noise = |c: usize| {
        let dealt = p.pieces(&names, &held, |h| p.holders.contains(&(h, c)).into());
        let bare = plus(&unpack(&ring.sent(4)[c].all)[..p.polys()], -1, &residues(&dealt));
        g.others(&[c]).iter().fold(bare, |v, &j| plus(&v, -1, &p.mask(&names, c, j, &held)))
    };
    let all = cheaters.iter().fold(vec![[0; 256]; p.polys()], |sum, &c| plus(&sum, 1, &noise(c)));
    let known = residues(&p.pieces(&names, &held, |_| 1));
    let got = centred(&plus(&plus(&p.opened(record).0, -1, &known), -1, &all));
    let truth = p.draw(&names, p.holders[0].0, &g.held(&[0], 1, &ring));
    let right = equal(&got, &truth);
    let outcome = if right > 400 {
        format!("{right} of 2816 values right")
    } else {
        "under 400 of 2816 values right".into()
    };
    report(
        &format!("T - 1 cheaters read the hidden piece from u_0, {name}"),
        &outcome,
        "under 400 of 2816 values right",
    );
    let last = centred(&plus(&vec![[0; 256]; p.polys()], -1, &noise(p.n() - 1)));
    let outcome = judged(p, record, &cert, &last);
    report(
        &format!("the last party takes its noise as the key, {name}"),
        &outcome,
        "certified, and no forgery",
    );
    if p.lab {
        let keys = g.keys(record, &cert, &[0, 1, 2, 3, 4], |i| ring.end(i).string.clone());
        let outcome = if signs(&g.group(record, &cert), keys, g.seeds) { "signs" } else { "does not sign" };
        report("a set that follows the steps, under this key", outcome, "signs");
    }
}

/// T - 1 cheaters take their pieces and noises off u_0.
#[test]
fn noise_of_each_party() {
    noises(&Rig::new(&[], true), &FOUR, "recentred");
}

/// The same on the row 13 of 19.
#[test]
#[ignore = "1 minute"]
fn noise_of_each_party_at_13_of_19() {
    noises(&Rig::large(), &(7..19).collect::<Vec<_>>(), "13 of 19");
}

/// Honest runs, and then a request for the keys of each set at each row.
#[test]
#[ignore = "3 minutes"]
fn check_before_the_key_stands() {
    let (g, mut ended, mut shown) = (Rig::new(&[], false), 0, [0, 0]);
    for run in 1..=200 {
        let mut ring = g.ring(run);
        if let Err(stop) = ring.until(5) {
            assert!(stop.0 == 3 && stop.2 == Abort::Own);
            ended += 1;
            continue;
        }
        let (record, cert) = (&ring.end(0).record, listed(ring.sent(5)));
        let refused = |i: usize| {
            let store = g.plan.load(record, i, &ring.end(i).string, &cert).unwrap();
            let sets: Vec<_> = subsets(7, 5).into_iter().filter(|s| s >> i & 1 == 1).map(members).collect();
            let all = |row: u8| sets.iter().map(|s| (row, &s[..])).collect::<Vec<_>>();
            [1, 101].map(|row| store.keys(&all(row), &glaze_keygen::Alone).err() == Some(Abort::Own))
        };
        let verdicts = side_by_side(g.others(&[]), refused);
        (0..2).for_each(|row| shown[row] += usize::from(verdicts.iter().any(|v| v[row])));
    }
    let outcome = format!(
        "{ended} end in round 3; Keys refuses a rest of {} live keys on row 1 and of {} on row 101",
        shown[0], shown[1]
    );
    let expected = "5 end in round 3; Keys refuses a rest of 0 live keys on row 1 and of 0 on row 101";
    report("200 runs", &outcome, expected);
}

/// The coordinator asks each party twice for the keys of a set with a party past N, and the application approves any
/// set. Two failed checks end the key at a party.
#[test]
fn set_past_n() {
    let g = Rig::new(&[], false);
    let mut ring = g.ring(1);
    ring.until(5).unwrap();
    let (record, cert) = (&ring.end(0).record, listed(ring.sent(5)));
    let ends = |&i: &usize| {
        let store = g.plan.load(record, i, &ring.end(i).string, &cert).unwrap();
        let mut set: Vec<usize> = (0..4).map(|a| (i + a) % 7).chain([7]).collect();
        set.sort();
        (0..2).all(|_| keys(&store, 101, &set).err() == Some(Abort::Own))
    };
    let outcome =
        format!("the key ends at {} of 7 parties", g.others(&[]).iter().filter(|i| ends(i)).count());
    report("a set with party 7", &outcome, "the key ends at 0 of 7 parties");
}

/// The cheaters are given the share less the rest of party 0, which the proof hands out and no message shows. They take
/// off what they know and round. No key is formed.
fn from_estimates(g: &Rig) -> Result<String, Stop> {
    let (p, mut ring, set) = (&g.plan, Ring::start(&g.plan, &g.machines, &g.starts(1))?, [0, 3, 4, 5, 6]);
    let names = ring.until(5)?.names();
    let (record, cert, held) = (&ring.end(0).record, listed(ring.sent(5)), g.held(&FOUR, 1, &ring));
    let key = keys(&p.load(record, 0, &ring.end(0).string, &cert).unwrap(), 101, &set).unwrap();
    let [alone, idle, signer] = p.weights()[..] else { panic!() };
    let weight = |h: u32| {
        let pair = |j: usize| if set.contains(&j) { signer } else { idle };
        i64::from(alone + members(h).into_iter().filter(|&j| j != 0).map(pair).sum::<i32>())
    };
    let mut known = p.pieces(&names, &held, |h| if h & 1 == 1 { weight(h) } else { 0 });
    FOUR.iter().for_each(|&c| add(&mut known, signer.into(), &p.draw(&names, set_of(&[0, c]), &held)));
    let value = |j: usize, c: usize| {
        let cut = (key.share[j][c] - key.tested.rest.x[j][c]) as f64 * 2f64.powi(30) / 6.0;
        ((cut - known[j][c] as f64) / weight(HIDDEN) as f64).round() as i64
    };
    let got: Vec<Int> = (0..11).map(|j| std::array::from_fn(|c| value(j, c))).collect();
    let truth = p.draw(&names, HIDDEN, &g.held(&[0], 1, &ring));
    Ok(format!("{} of 2816 values of the hidden piece", equal(&got, &truth)))
}

/// The description holds variances in the place of cd: the true one for pieces, and for noises 1/4, the least that the
/// sampler takes.
#[test]
fn numbers_in_the_description() {
    let mut g = Rig::new(&[], false);
    let sound = told(from_estimates(&g));
    report(
        "the numbers of the code, given the share less the rest, which no message shows",
        &sound,
        "275 of 2816 values of the hidden piece",
    );
    g.plan.levels[..2].fill([1 << 14; 2]);
    let (mut bytes, at) = (g.plan.description.clone(), g.plan.description.len() - 7 * 4160 - 64);
    let numbers: Vec<u8> = g.plan.levels.as_flattened().iter().flat_map(|v| v.to_le_bytes()).collect();
    bytes[at..at + 48].copy_from_slice(&numbers);
    g.plan = g.plan.on(bytes);
    let outcome = told(from_estimates(&g));
    report(
        "narrow noises, given the share less the rest, which no message shows",
        &outcome,
        "party 0 refuses in round 1 (Refused)",
    );
}

/// The identity key of party 0 also signs on request. A plain signer stands for the group that holds such a key, and it
/// takes any context or, as Glaze's own signers do, the empty one alone. Party 0 opens on a first list, four cheaters
/// commit again, and the coordinator asks the signer for the missing line.
#[test]
fn identity_key_that_signs_on_request() {
    for any in [true, false] {
        let g = Rig::new(&[], false);
        let signer = |context: &[u8], text: &[u8]| g.machines[0].sign(if any { context } else { b"" }, text);
        let (p, mut ring) = (&g.plan, g.ring(1));
        let names = ring.until(3).unwrap().names();
        ring.truly(3, &[0, 3, 4, 5, 6]).unwrap();
        let points: Vec<_> = [0, 3, 4, 5, 6].iter().map(|&j| p.point(j, &ring.sent(4)[j].all)).collect();
        let by = plus(&p.image(&names.rho, &residues(&short(11))), -1, &through(&points, 0));
        let (mut third, mut fourth) = (ring.sent(3).to_vec(), ring.sent(4).to_vec());
        for c in FOUR {
            shift(&mut fourth[c].all, 0, &vanishing(&by, &[0, 1, 2], c));
            third[c].all = p.com(&names.sid, c, &fourth[c].all);
        }
        ring.some(3, &[1, 2], |_| third.clone()).unwrap();
        (1..3).for_each(|h| fourth[h] = ring.sent(4)[h].clone());
        ring.some(4, &[1, 2], |_| fourth.clone()).unwrap();
        let record = &ring.end(1).record;
        let line = signer(b"glaze/certify", &[&glaze_keygen::store::kid(record)[..], &number(0)].concat());
        let outcome = judged(p, record, &[line, ring.certificate(record, &g.of(&FOUR))].concat(), &short(11));
        let (name, expected) = if any {
            (
                "a plain signer in place of a group, which takes the context from the request",
                "certified, and a forgery passes",
            )
        } else {
            ("a signer in the empty context, as Glaze's", "no certificate")
        };
        report(name, &outcome, expected);
    }
}
