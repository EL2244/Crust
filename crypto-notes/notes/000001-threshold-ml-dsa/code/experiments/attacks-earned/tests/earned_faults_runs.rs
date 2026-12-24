//! Faults in key generation of rime-earned for a fixed set (row 201) and on replicated pieces (row 203). A fault is armed
//! for one step of one party, under a number that a file in variants/ gives to a place in the crate. The crate as built
//! knows no such number, so there the same play runs with no fault, as a control. A second run on equal bytes stands for a twin.
#[path = "common/earned.rs"]
mod common;
#[allow(dead_code)]
#[path = "common/judge.rs"]
mod judge;
#[path = "common/earned_faults_tools.rs"]
mod tools;

use attacks_earned::{report, source};
use harness::seed::Seeds;
use mldsa::encode::{pack, pack_centred, unpack};
use mldsa::ring::{add_assign, sub_assign};
use mldsa::{Poly, Set};
use rime_earned::hooks::slip_set;
use rime_earned::{Abort, Parties, Row, Signer, fixed_set, pieces};
use tools::*;

const SEEDS: Seeds = Seeds::Fixed("faults in runs");
/// Both rows take the matrix of this seed, and these variances of a piece in squared steps of 2^-10.
const RHO: [u8; 32] = [1; 32];
const WIDTHS: [u64; 2] = [28_296_000, 3_107_300];
const IMAGE: usize = 736 * 6;
const SIGNATURE: usize = 4627;
/// A fault: its number and value, and the party, from 0, and the round of the message in whose step it strikes.
#[derive(Clone, Copy)]
struct Fault(u8, u64, usize, usize);
const NONE: Fault = Fault(0, 0, 0, 0);
impl Fault {
    fn around<T>(self, i: usize, round: usize, step: impl FnOnce() -> T) -> T {
        if (i, round) == (self.2, self.3) {
            slip_set(self.0, self.1);
        }
        let out = step();
        slip_set(0, 0);
        out
    }
}
#[track_caller]
fn says(name: &str, outcome: Result<String, String>, expected: &str) {
    report(format!("{name}: {}", outcome.unwrap_or_else(|why| why)), &format!("{name}: {expected}"));
}
fn ends(i: usize, round: usize) -> impl Fn(Abort) -> String {
    move |why| format!("party {} ends before message {round} with {why:?}", i + 1)
}
fn yes(x: bool) -> &'static str {
    if x { "yes" } else { "no" }
}
fn share(s: &Signer, set: Parties) -> Ints {
    rime_earned::groups::probe::formed(s, set).expect("a share").1.iter().map(|p| p.map(i64::from)).collect()
}
fn signs(pk: &[u8], s1: &Ints) -> &'static str {
    if judge::forges(pk, &lifted(s1)) { "a forgery verifies" } else { "no forgery" }
}
fn image(x: &Ints) -> Vec<Poly> {
    let (x, mut t) = (lifted(x), vec![[0; 256]; 6]);
    mldsa::sample::expand_a(Set::MlDsa65, &RHO).times(&x[..5], &mut t);
    t.iter_mut().zip(&x[5..]).for_each(|(a, b)| add_assign(a, b));
    t
}
fn polys(b: &[u8]) -> Vec<Poly> {
    (0..6).map(|r| unpack(b, 736 * r, 23)).collect()
}
fn packed(t: &[Poly]) -> Vec<u8> {
    let mut out = vec![0; IMAGE];
    t.iter().enumerate().for_each(|(r, x)| pack(x, 23, &mut out, 736 * r));
    out
}
fn xor(a: &[u8], b: &[u8]) -> Vec<u8> {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}

mod fixed {
    use super::*;
    use common::fixed::{Holder, holders, step};
    use fixed_set::{Next, Relay};

    fn hk(tag: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
        headed(&format!("rime/keygen/{tag}"), parts, len)
    }
    fn hr(tag: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
        headed(&format!("rime/earned-65/{tag}"), parts, len)
    }
    fn three() -> Vec<Holder> {
        holders(&Row::find(201).expect("a row"), SEEDS).expect("holders")
    }
    /// Message number round of party i.
    fn send(
        p: &mut Holder,
        i: usize,
        round: usize,
        reply: &[u8],
        n: u64,
        f: Fault,
    ) -> Result<Vec<u8>, String> {
        let run = || if round == 1 { p.start(&source("run", i, n)) } else { step(p, reply, 1) };
        f.around(i, round, run).map_err(ends(i, round))
    }
    /// Run number n, to the recovery data, which all parties recover.
    fn run(all: &mut [Holder], n: u64, f: Fault) -> Result<Vec<u8>, String> {
        let (mut relay, mut replies) =
            (Relay::new(&all[0].description).expect("a relay"), vec![Vec::new(); 3]);
        let mut sent = Vec::new();
        for round in 1..=5 {
            sent =
                (0..3).map(|i| send(&mut all[i], i, round, &replies[i], n, f)).collect::<Result<_, _>>()?;
            if round < 5 {
                replies = relay.round(&sent).expect("replies");
            }
        }
        let data = relay.finish(&sent).expect("data");
        all.iter().for_each(|p| drop(signer(p, &data)));
        Ok(data)
    }
    fn signer(p: &Holder, data: &[u8]) -> Signer {
        fixed_set::recover(&p.seed, &p.description, data).expect("a key")
    }
    fn listed(data: &[u8], i: usize) -> Vec<Poly> {
        polys(&data[data.len() - 3 * (193 + SIGNATURE) - IMAGE * (i + 1)..])
    }
    /// The first part of the key part of party i, from the seed of its piece, if a draw fits the image.
    fn part(seed: &[u8], sid: &[u8], i: usize, t: &[Poly]) -> Option<Ints> {
        let set = [7 ^ 1 << i];
        let key: Key = hr("piece/key", &[seed, sid, &set], 32).try_into().expect("a key");
        let draw = |r: u8| {
            let label = hr("piece", &[sid, &set, &[r]], 64).try_into().expect("a label");
            let x = sample((WIDTHS[0], 1), (WIDTHS[1], 1), 5, 6, |len| f(&key, 7, &label, len / 136));
            x.iter().map(|p| p.map(|v| v >> 10)).collect::<Ints>()
        };
        (0..8).map(draw).find(|x| image(x) == t).map(|x| x[..5].to_vec())
    }

    /// The secret from which party 1 deals, or the one from which it draws this secret, turns to zero. A reader of the
    /// recovery data draws its piece. Parties 2 and 3 are corrupt only where the line names their stores.
    fn role(f: Fault, drawn: bool) -> Result<String, String> {
        let all = &mut three();
        let data = run(all, 0, f)?;
        let sid = &data[4 + all[0].description.len() + 96..][..64];
        let pid = fixed_set::description_id(&all[0].description);
        let role = if drawn { hk("draw", &[&[0; 64], &pid, b"role"], 64) } else { vec![0; 64] };
        let guess = part(&hr("dkg/draw", &[&role, b"seed", &[6]], 32), sid, 0, &listed(&data, 0));
        let [a, b, c] = [0, 1, 2].map(|i| share(&signer(&all[i], &data), 7));
        let key = plus(&plus(&guess.clone().unwrap_or(vec![[0; 256]; 5]), 1, &b), 1, &c);
        let key = signs(signer(&all[0], &data).group().public_key(), &key);
        Ok(format!("all recover; part found: {}; beside 2 stores {key}", yes(guess == Some(a))))
    }
    #[test]
    fn zero_role() {
        let want = "all recover; part found: no; beside 2 stores no forgery";
        says("zero role inside a step, fixed set", role(Fault(50, 1, 0, 3), false), want);
        says("zero secret of the run inside the start, fixed set", role(Fault(58, 1, 0, 1), true), want);
        says("zero role between two steps, fixed set", role(Fault(51, 1, 0, 3), false), want);
    }

    /// Party 1 has a twin on its disk, from the start or, as a copy, from behind message 3. Party 3 cheats, and the
    /// coordinator lies. The twin opens its image on a side branch, and party 3 then hides its own image less this one.
    fn cut(copy: bool, f: Fault) -> Result<String, String> {
        let (all, mut twin) = (&mut three(), three().remove(0));
        let d = all[0].description.clone();
        let (mut relay, mut side) = (Relay::new(&d).expect("a relay"), Relay::new(&d).expect("a relay"));
        let (mut replies, mut sent) = (vec![Vec::new(); 3], Vec::<Vec<Vec<u8>>>::new());
        let on_disk = |twin: &mut Holder, disk: &mut Holder, round, reply: &[u8], f| {
            std::mem::swap(&mut twin.marks, &mut disk.marks);
            let out = send(twin, 0, round, reply, 0, f);
            std::mem::swap(&mut twin.marks, &mut disk.marks);
            out
        };
        for round in 1..=3 {
            sent.push(
                (0..3)
                    .map(|i| send(&mut all[i], i, round, &replies[i], 0, NONE))
                    .collect::<Result<_, _>>()?,
            );
            if copy {
                send(&mut twin, 0, round, &replies[0], 0, NONE)?;
            } else {
                on_disk(&mut twin, &mut all[0], round, &replies[0], f)?;
            }
            replies = side.round(&sent[round - 1]).expect("replies");
            if round < 3 {
                relay.round(&sent[round - 1]).expect("replies");
            }
        }
        let seed = fixed_set::keygen_units::secrets(all[2].run.as_ref().expect("a run"));
        let seed = seed.into_iter().find(|x| x.0 == "seed of the piece").expect("a seed").1;
        let opened = on_disk(&mut twin, &mut all[0], 4, &replies[0], NONE)?;
        let own = send(&mut all[2], 2, 4, &replies[2], 0, NONE)?;
        // Views, pads and images, from messages.
        let view = |before: &[u8], round: u16, entries: &[&[u8]]| {
            let digests: Vec<u8> = entries.iter().flat_map(|e| hk("entry", &[e], 64)).collect();
            hk("view", &[before, &round.to_le_bytes(), &digests, &[]], 64)
        };
        let pid = fixed_set::description_id(&d);
        let one = view(&pid, 1, &[&sent[0][0], &sent[0][1], &sent[0][2]]);
        let two = view(&one, 2, &[&sent[1][0][..1600], &sent[1][1][..1600], &sent[1][2][..1600]]);
        let pad = |j: u16, opening: &[u8]| hr("dkg/image", &[&two, &j.to_le_bytes(), opening], 64 + IMAGE);
        let ends = [384 + IMAGE, 256 + IMAGE, 128 + IMAGE];
        let shown =
            |m: &[u8], j: usize, o: &[u8]| xor(&m[ends[j] - IMAGE..ends[j]], &pad(j as u16 + 1, o)[64..]);
        let (struck, true_image) =
            (polys(&shown(&sent[2][0], 0, &opened)), polys(&shown(&sent[2][2], 2, &own)));
        let mut less = true_image.clone();
        less.iter_mut().zip(&struck).for_each(|(a, b)| sub_assign(a, b));
        sent[2][2] = [&sent[2][2][..128], &xor(&packed(&less), &pad(3, &own)[64..])].concat();
        // The main branch.
        replies = relay.round(&sent[2]).expect("replies");
        let fourth = vec![
            send(&mut all[0], 0, 4, &replies[0], 0, f)?,
            send(&mut all[1], 1, 4, &replies[1], 0, f)?,
            own,
        ];
        replies = relay.round(&fourth).expect("replies");
        let mut last =
            vec![send(&mut all[0], 0, 5, &replies[0], 0, f)?, send(&mut all[1], 1, 5, &replies[1], 0, f)?];
        let three = view(&two, 3, &[0, 1, 2].map(|j| &sent[2][j][..ends[j]]));
        let four = view(&three, 4, &[&fourth[0], &fourth[1], &fourth[2]]);
        let coins: Vec<u8> = sent[1].iter().flat_map(|m| m[1568..1600].to_vec()).collect();
        let sid = hr("dkg/rho", &[&one, &coins], 96)[32..].to_vec();
        let ids = [&sent[2][0][128..320], &sent[2][1][64..192], &sent[2][2][..64]].concat();
        let images: Vec<u8> = [2, 1, 0].iter().flat_map(|&j| shown(&sent[2][j], j, &fourth[j])).collect();
        let public = hk("public", &[&[&RHO[..], &sid, &ids, &images].concat()], 64);
        let certified = hk("certify", &[&hk("group", &[&pid, &four, &public], 64), &[3, 0], &[0; 193]], 64);
        let identity = hk("identity", &[&all[2].seed], 32).try_into().expect("a seed");
        let sig =
            rime::parts::sign(&identity, b"rime/keygen/certify", &certified, &[0; 32]).expect("a signature");
        last.push([&[0; 193][..], &sig].concat());
        let data = relay.finish(&last).expect("data");
        let (first, second) = (signer(&all[0], &data), signer(&all[1], &data));
        let others = plus(&share(&second, 7), 1, &part(&seed, &sid, 2, &true_image).expect("the own part"));
        Ok(format!(
            "parties 1 and 2 recover; on the parts of 2 and 3 {}",
            signs(first.group().public_key(), &others)
        ))
    }
    #[test]
    fn marks_of_a_twin() {
        let want = "party 1 ends before message 1 with Refused";
        says(
            "marks, fixed set, twin, first message struck under the guard",
            cut(false, Fault(52, 1, 0, 1)),
            want,
        );
        let want = "party 1 ends before message 4 with Refused";
        says("marks, fixed set, copy, round struck in one mark", cut(true, Fault(53, 8, 0, 4)), want);
    }

    /// A run in which the first draw of party 1 that reaches the sample fails it.
    const FAILS: u64 = 71;
    /// The number of samples that party 1 runs before message 3.
    fn searches(n: u64, f: Fault) -> usize {
        let all = &mut three();
        let (mut relay, mut replies) =
            (Relay::new(&all[0].description).expect("a relay"), vec![Vec::new(); 3]);
        for round in 1..=2 {
            let sent: Vec<_> =
                (0..3).map(|i| send(&mut all[i], i, round, &replies[i], n, NONE).expect("a step")).collect();
            replies = relay.round(&sent).expect("replies");
        }
        f.around(0, 3, || {
            let (mut next, mut count) = (all[0].run.take().expect("a run").reply(&replies[0]), 0);
            while let Ok(Next::Check(s)) = next {
                let tally = s.part(0, s.samples());
                (next, count) = (s.finish(vec![tally]), count + 1);
            }
            count
        })
    }
    #[test]
    fn check_of_a_draw_that_fails() {
        assert_eq!(searches(FAILS, NONE), 2);
        let sound = run(&mut three(), FAILS, NONE).expect("a key");
        let copy = [("one bit of lv in the copy of the row", 54, 1 << 40), ("zero hits", 55, 1)];
        let row = [("one bit of lv in the row", 57, 1 << 40), ("zero nc in the row", 56, 1)];
        for (name, number, value) in [copy, row].concat() {
            let f = Fault(number, value, 0, 3);
            let taken = |data: Vec<u8>| searches(FAILS, f) == 1 && listed(&data, 0) != listed(&sound, 0);
            let line = run(&mut three(), FAILS, f)
                .map(|x| format!("all recover; the draw that fails is taken: {}", yes(taken(x))));
            says(
                &format!("key check, fixed set, {name}"),
                line,
                "all recover; the draw that fails is taken: no",
            );
        }
    }
}

mod replicated {
    use super::*;
    use common::pieces::{Holder, holders, start, step};
    use pieces::{Published, Relay, probe};

    fn five() -> Vec<Holder> {
        holders(&Row::find(203).expect("a row"), SEEDS).expect("holders")
    }
    fn send(
        p: &mut Holder,
        i: usize,
        round: usize,
        reply: &[u8],
        n: u64,
        f: Fault,
    ) -> Result<Vec<u8>, String> {
        let run = || if round == 1 { start(p, &source("run", i, n)) } else { step(p, reply, 1) };
        f.around(i, round, run).map_err(ends(i, round))
    }
    /// Run number n, in which rest may change the memory of party 3 between two steps, and the Load of all parties.
    fn run(n: u64, f: Fault, rest: Option<(usize, u8)>) -> Result<(Published, Vec<Signer>), String> {
        let all = &mut five();
        let (mut relay, mut reply, mut sent) =
            (Relay::new(&all[0].description).expect("a relay"), Vec::new(), Vec::new());
        for round in 1..=8 {
            if let Some((_, which)) = rest.filter(|x| x.0 == round) {
                probe::slip(all[2].run.as_mut().expect("a run"), which);
            }
            sent = (0..5).map(|i| send(&mut all[i], i, round, &reply, n, f)).collect::<Result<_, _>>()?;
            if round < 8 {
                reply = relay.round(&sent).expect("a reply");
            }
        }
        let public = relay.finish(&sent).expect("a record");
        let load = |p: &Holder| {
            pieces::load(&p.seed, &p.description, &p.disk.store, &public.signatures).expect("a key")
        };
        let keys = all.iter().map(load).collect();
        Ok((public, keys))
    }
    /// Parties 1 and 2 cheat. They lack the piece of the set {3, 4, 5} alone, which party 3 deals. They add the piece of a
    /// guessed seed, or none, to their shares.
    fn beside(made: Result<(Published, Vec<Signer>), String>, seed: Option<&[u8]>) -> Result<String, String> {
        let (public, keys) = made?;
        let salt = &public.record[68 + 1952 + 416 * 6..][..64];
        let stream = |seed: &[u8], len| plain("rime-wider/piece", &[seed, salt, &9u64.to_le_bytes()], len);
        let piece =
            |seed| sample((932 * WIDTHS[0], 256), (932 * WIDTHS[1], 256), 5, 6, |len| stream(seed, len));
        let whole =
            seed.map_or(vec![[0; 256]; 11], piece).iter().map(|p| p.map(|v| (v + 512) >> 10)).collect();
        let key = plus(&plus(&share(&keys[0], 7), 1, &share(&keys[1], 7)), 1, &whole);
        Ok(format!("all load; from 2 stores {}", signs(keys[0].group().public_key(), &key)))
    }
    const NO_KEY: &str = "all load; from 2 stores no forgery";
    #[test]
    fn zero_seeds() {
        says(
            "zero seeds inside the start, pieces",
            beside(run(0, Fault(60, 1, 2, 1), None), Some(&[0; 32])),
            NO_KEY,
        );
        let drawn = plain("rime-wider/draw", &[&[0; 64], b"seed", &9u64.to_le_bytes()], 32);
        says(
            "zero secret of the run inside the start, pieces",
            beside(run(0, Fault(61, 1, 2, 1), None), Some(&drawn)),
            NO_KEY,
        );
        let want = "party 3 ends before message 2 with Fault";
        says(
            "zero seeds between two steps, pieces",
            beside(run(0, NONE, Some((2, 15))), Some(&[0; 32])),
            want,
        );
    }
    #[test]
    fn piece_left_out() {
        let faults = [
            ("one bit of a holder set", 62, 4),
            ("one bit of an own place", 112, 1),
            ("zero sum", 63, 1),
            ("zero image", 113, 1),
        ];
        for (name, number, value) in faults {
            let line = beside(run(0, Fault(number, value, 2, 5), None), None);
            says(&format!("piece left out, {name}"), line, NO_KEY);
        }
        let line = beside(run(0, Fault(114, 4, 2, 5), None), None);
        says("piece left out, the same bit of a holder set between two steps", line, NO_KEY);
    }

    /// A first run ends behind the openings. Twins of parties 1 to 4 then run on the same bytes and disks, and a fault
    /// strikes the first of them, as many as struck says. Party 5 repeats four messages, and then commits to an image
    /// that cancels the honest ones.
    fn plant(struck: usize) -> Result<String, String> {
        let all = &mut five();
        let (d, seed) = (all[0].description.clone(), all[4].seed);
        let (mut relay, mut replies, mut seen) =
            (Relay::new(&d).expect("a relay"), vec![Vec::new()], Vec::new());
        for round in 1..=7 {
            let sent: Vec<_> = (0..5)
                .map(|i| send(&mut all[i], i, round, &replies[round - 1], 0, NONE))
                .collect::<Result<_, _>>()?;
            replies.push(relay.round(&sent).expect("a reply"));
            seen.push(sent);
        }
        let mut own = vec![[0; 256]; 11];
        let (s1, s2) = own.split_at_mut(5);
        assert!(mldsa::sample::expand_s(Set::MlDsa65, &[9; 64], s1, s2));
        let own: Ints = own.iter().map(|p| p.map(|v| i64::from(mldsa::ring::centre(v)))).collect();
        let mut t = image(&own);
        seen[6][..4].iter().for_each(|m| t.iter_mut().zip(&polys(m)).for_each(|(a, b)| sub_assign(a, b)));
        let opening = [packed(&t), vec![0; 32]].concat();
        let (mut relay, mut replies) = (Relay::new(&d).expect("a relay"), vec![Vec::new()]);
        for round in 1..=8 {
            let f = |i| if i < struck { Fault(100, 1, i, 1) } else { NONE };
            let mut sent: Vec<_> = (0..4)
                .map(|i| send(&mut all[i], i, round, &replies[round - 1], 0, f(i)))
                .collect::<Result<_, _>>()?;
            let heard = &replies[1..];
            sent.push(match round {
                1..=4 => seen[round - 1][4].clone(),
                5 => probe::entry(&seed, &d, heard, &probe::commitment(&seed, &d, heard, &opening)),
                6 => probe::entry(&seed, &d, heard, &[]),
                7 => probe::entry(&seed, &d, heard, &opening),
                _ => certify(&seed, &d, heard, &image(&own)),
            });
            if round < 8 {
                replies.push(relay.round(&sent).expect("a reply"));
            } else {
                let public = relay.finish(&sent).expect("a record");
                let load =
                    |p: &Holder| pieces::load(&p.seed, &d, &p.disk.store, &public.signatures).expect("a key");
                let keys: Vec<_> = all[..4].iter().map(load).collect();
                return Ok(format!(
                    "4 load; on the cheater's key {}",
                    signs(keys[0].group().public_key(), &own[..5].to_vec())
                ));
            }
        }
        unreachable!()
    }
    /// The entry of party 5 in round 8, on the record that the replies give.
    fn certify(seed: &[u8; 64], d: &[u8], heard: &[Vec<u8>], t: &[Poly]) -> Vec<u8> {
        let hash = |label: &str, parts: &[&[u8]]| plain(&format!("rime-wider/{label}"), parts, 64);
        let bodies = |r: usize, len: usize| heard[r].chunks(len + SIGNATURE).map(move |e| &e[..len]);
        let did = hash("description", &[d]);
        let first = hash("view", &[&did, &[1], &heard[0]]);
        let salt = hash("salt", &[&did, &first, &bodies(3, 32).collect::<Vec<_>>().concat()]);
        let (mut low, mut pk, mut t0) = (t.to_vec(), vec![0; 1952], vec![0; 416 * 6]);
        mldsa::sign::split_public(Set::MlDsa65, &RHO, &mut low, &mut pk);
        low.iter().enumerate().for_each(|(r, x)| pack_centred(x, 4096, 13, &mut t0, 416 * r));
        let digests: Vec<u8> = bodies(6, IMAGE + 32).flat_map(|b| hash("opening", &[b])).collect();
        let gid = hash("group", &[&d[..68], &pk, &t0, &salt, &did, &digests]);
        let kid = hash("key-identifier", &[&did, &first, &RHO, &gid]);
        let identity = hash("sub-seed", &[seed, b"identity"])[..32].try_into().expect("a seed");
        let signed = hash("entry", &[&did, &kid, &[8, 5, 0]]);
        rime::parts::sign(&identity, b"rime-wider/keygen", &signed, &[0; 32]).expect("a signature")
    }
    #[test]
    fn marks_of_twins() {
        says(
            "marks, pieces, commitment struck in 4 twins",
            plant(4),
            "party 1 ends before message 1 with Refused",
        );
        says(
            "marks, pieces, commitment struck in 3 twins",
            plant(3),
            "party 1 ends before message 1 with Refused",
        );
    }

    /// In run 64 the rests of party 5 alone fail, on their norms and not on their hits.
    #[test]
    fn check_of_a_key_that_fails() {
        let want = "party 5 ends before message 8 with Check";
        assert_eq!(run(64, NONE, None).err().as_deref(), Some(want));
        let row = [("one bit of nr in the row", 101, 1 << 40), ("zero nc in the row", 103, 1)];
        for (name, number, value) in [row[0], row[1], ("zero verdict on norms", 111, 1)] {
            let line = run(64, Fault(number, value, 4, 8), None).map(|_| "all certify and load".into());
            says(&format!("key check, pieces, {name}"), line, want);
        }
    }
}
