//! One fault at Answer, at party 0, on glaze (8 of 8 and 5 of 7) and on glaze-lasting-levers (5 of 5). Each fault runs
//! three times on a copy of the signers: with no test, as the crates are built; with the test of proofs/glaze-faults.md;
//! and with this test less one rule. Each attempt passes: on glaze coins are dealt into the window, and on levers
//! the window takes all residues, on dealt stores of the small form. Readers take
//! messages, public values and the stores of corrupt parties. All other parties are corrupt unless a play says less.
#[allow(dead_code)]
mod common;

use attacks_glaze::joined::{self, P, Q, centred, inverse, times};
use attacks_glaze::loads::{self, APPROVED, Ints, Shown, agree, plus};
use attacks_glaze::loads_many::Eight;
use attacks_glaze::plain::{self, Scored, World};
use attacks_glaze::{NEVER, honest};
use common::host::Ask;
use common::play::{Play, sent};
use glaze::ring::{Int, mul_sparse};
use glaze::session::faults::{self, *};
use glaze::session::{Abort, Signer};
use glaze_lasting_levers::coordinator::{self, Block};
use harness::seed::Seeds;

type Strike<'a, S> = &'a dyn Fn(&mut S);

fn set(plan: Plan) {
    *PLAN.lock().expect("a plan") = plan;
}

/// The three runs of a fault.
fn thrice(name: &str, rule: &str, rows: u32, run: &dyn Fn(u32) -> String) {
    let (built, tested, less) = (run(0), run(ALL), run(ALL & !rows));
    println!("play: {name}: {built} | with the test: {tested} | less {rule}: {less}");
}

/// When a fault in memory strikes party 0.
struct When<'a> {
    commit: Strike<'a, Signer>,
    reveal: Strike<'a, Signer>,
    answer: Strike<'a, Signer>,
}

fn before_answer<'a>(answer: Strike<'a, Signer>) -> When<'a> {
    When { commit: &|_| (), reveal: &|_| (), answer }
}

/// One block of a numbered pool. The plan may read the scored block and the attempt.
fn release(
    w: &World,
    pool: u64,
    when: &When,
    plan: &dyn Fn(Option<(&Scored, usize)>) -> Plan,
) -> Result<(Scored, usize, Shown, Vec<Vec<u8>>), Abort> {
    let (id, mut coins) = w.coins(pool, 1);
    honest::into_window(&mut coins);
    let mut s = w.processes(&id, &coins);
    w.pool(&mut s, &id, 1, |_| pool)?;
    (when.commit)(&mut s[0]);
    set(plan(None));
    let commits = plain::each(&mut s, |i, x| x.commit(&plain::head(&id, 0), &w.bytes("commit", i, pool)))?;
    (when.reveal)(&mut s[0]);
    let (reveal, sums) = plain::reveal(&w.group, &id, 0, APPROVED, &commits);
    let pads = plain::each(&mut s, |_, x| x.reveal(&reveal, APPROVED))?;
    let request = [plain::head(&id, 0), pads.concat()].concat();
    let scores = plain::each(&mut s, |i, x| x.score(&request, &w.bytes("score", i, pool)))?;
    let message = APPROVED.to_vec();
    let block = Scored { id, b: 0, message, commits, reveal, sums, pads, request, scores };
    let (k, pick, request) = w.first_call(&block).expect("an attempt passes");
    let proofs = plain::each(&mut s, |_, x| x.prove(&request))?;
    (when.answer)(&mut s[0]);
    set(plan(Some((&block, k))));
    let z = plain::each(&mut s, |i, x| x.answer(&plain::answer(&request[..34], &proofs, i)))?;
    let shown = loads::shown(w, &block, k, &pick, &proofs, &z);
    Ok((block, k, shown, z))
}

fn lift(z: &[[u32; 256]], by: i64) -> Ints {
    z.iter().map(|p| p.map(|x| centred(x as i64 * by, Q))).collect()
}

/// z / c modulo the prime m, centred.
fn over(z: &[Int], c: &Int, m: i64) -> Ints {
    let by = inverse(c, m).expect("a unit");
    z.iter().map(|p| times(p, &by, m).map(|x| centred(x, m))).collect()
}

fn signed(yes: bool) -> &'static str {
    if yes { "a signature" } else { "no signature" }
}

fn forged(yes: bool) -> &'static str {
    if yes { "a forgery" } else { "no forgery" }
}

fn deviation(x: &[Int]) -> i64 {
    let all = x.as_flattened();
    (all.iter().map(|&v| (v * v) as f64).sum::<f64>() / all.len() as f64).sqrt().round() as i64
}

#[test]
fn eight_of_eight() {
    let e = Eight::new("attacks-glaze/answer-faults");
    let (w, share) = (&e.w, &e.honest().share);
    let (g, p) = (&w.group, w.group.public());
    let run = |when: &When, plan: Plan, read: &dyn Fn(&Shown) -> String| match release(w, 1, when, &|_| plan)
    {
        Ok((_, _, shown, _)) => read(&shown),
        Err(why) => format!("refused, {why:?}"),
    };
    let key = |shown: &Shown, s1: &Ints| {
        let (right, forgery) = (agree(s1, &share[..5], 1 << 30), joined::forges(&p.pk, &plus(s1, 1, &e.own)));
        format!("{}, {right} of 1280 values of s_1, {}", signed(shown.signed), forged(forgery))
    };
    let divided = |shown: &Shown| key(shown, &over(&lift(&e.bare(shown), 1), &shown.c, Q));
    let none = before_answer(&|_| ());
    thrice("8 of 8, no fault, z / c", "nothing", 0, &|rows| run(&none, Plan { rows, ..NONE }, &divided));
    let wiped = before_answer(&|s| s.held_call(0).0.fill([0; 256]));
    thrice("8 of 8, the kept nonce is wiped, z / c", "the digest of the nonce", NONCE, &|rows| {
        run(&wiped, Plan { rows, ..NONE }, &divided)
    });
    thrice("8 of 8, the sum skips the nonce, z / c", "the second response", TWICE, &|rows| {
        run(&none, Plan { rows, skip: SKIP_NONCE, ..NONE }, &divided)
    });

    // What the cells leave for a response z: y_2 + a c s_2 up to their rounding, if z is y_1 + a c s_1.
    let part = |shown: &Shown, z: &[[u32; 256]], a: (i64, i64)| {
        shown.lifted(p, z, &shown.images(g, &[0]), a, &e.t).split_off(5)
    };
    let left = |shown: &Shown, z: &[[u32; 256]], a: i64| part(shown, z, (a, 1));
    let from_second = |shown: &Shown, s2: Ints| key(shown, &loads::first_part(p, &e.t, &s2));

    // The statements read 8 bits of each word of c, and the product reads all 64.
    let high = before_answer(&|s| s.held_call(0).1[0] ^= 1 << 16);
    let rounded = |shown: &Shown| {
        let (mut c, sign) = (shown.c, if shown.c[0] < 0 { -1 } else { 1 });
        c[0] ^= 1 << 16;
        let (content, z, cells) = (Vec::new(), Vec::new(), shown.cells.clone());
        let read = left(&Shown { c, content, z, cells, ..*shown }, &e.bare(shown), 1);
        from_second(shown, read.iter().map(|p| p.map(|x| (sign * x + (1 << 15)) >> 16)).collect())
    };
    thrice("8 of 8, bit 16 of a word of the kept c", "c again", AGAIN, &|rows| {
        run(&high, Plan { rows, ..NONE }, &rounded)
    });
    println!("play: 8 of 8, no fault, same reading: {}", run(&none, NONE, &rounded));

    let scale = before_answer(&|s| s.held_key().scale ^= 64);
    let residues = |shown: &Shown| {
        let read = part(shown, &e.bare(shown), (1, 65));
        let (five, thirteen) = (over(&read, &shown.c, 5), over(&read, &shown.c, 13));
        let join = |(a, b): (&Int, &Int)| std::array::from_fn(|i| centred(26 * a[i] + 40 * b[i], 65));
        from_second(shown, five.iter().zip(&thirteen).map(join).collect())
    };
    thrice("8 of 8, bit 6 of the scale", "the digest of the key", KEY, &|rows| {
        run(&scale, Plan { rows, ..NONE }, &residues)
    });
    println!("play: 8 of 8, no fault, same reading: {}", run(&none, NONE, &residues));

    let blank = before_answer(&|s| s.held_key().share.fill([0; 256]));
    let bare = |shown: &Shown| {
        let fits = deviation(&left(shown, &e.bare(shown), 0)) < 1 << 16;
        format!("{}, and z is {}the nonce of the cells", divided(shown), if fits { "" } else { "not " })
    };
    thrice("8 of 8, the share is wiped, z / c", "the digest of the key", KEY, &|rows| {
        run(&blank, Plan { rows, ..NONE }, &bare)
    });
    let bits = |rows: u32| {
        let one = |i: usize| {
            let flip = move |s: &mut Signer| s.held_key().share[0][i] ^= 1;
            let Ok((_, _, shown, _)) = release(w, 2, &before_answer(&flip), &|_| Plan { rows, ..NONE })
            else {
                return None;
            };
            let mut up = vec![[0; 256]; 5];
            up[0][i] = 1;
            let was_even = deviation(&left(&shown, &shown.less(&e.bare(&shown), &up, 1), 1)) < 1 << 16;
            Some(was_even == (share[0][i] & 1 == 0))
        };
        let all: Vec<_> = (0..8).map(one).collect();
        let (out, right) = (all.iter().flatten().count(), all.iter().flatten().filter(|&&x| x).count());
        format!("{out} of 8 leave and show {right} bits")
    };
    thrice("8 of 8, bit 0 of a word of the share flips, 8 words", "the digest of the key", KEY, &bits);

    let noise = |shown: &Shown| {
        let cs2: Ints = share[5..].iter().map(|x| mul_sparse(&shown.c, x)).collect();
        let over = plus(&left(shown, &e.bare(shown), 1), -1, &cs2);
        format!("{}, noise of deviation {} over c s_2", signed(shown.signed), deviation(&over))
    };
    thrice("8 of 8, the image skips the second part", "the cells again", CELLS, &|rows| {
        run(&none, Plan { rows, skip: SKIP_SECOND, ..NONE }, &noise)
    });
    thrice("8 of 8, the second part is wiped before the image", "the digests at Commit", EARLY, &|rows| {
        run(&none, Plan { rows, skip: WIPE_SECOND, ..NONE }, &noise)
    });
    println!("play: 8 of 8, no fault, same reading: {}", run(&none, NONE, &noise));

    // The pick for a message that nobody approved, on the same cells.
    let other = |block: &Scored, k| {
        let (commits, reveal, request, scores) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let (id, message, sums, pads) = (block.id, NEVER.to_vec(), block.sums.clone(), block.pads.clone());
        w.pick(&Scored { id, b: 0, message, commits, reveal, sums, pads, request, scores }, k)
            .expect("a pick")
    };
    let chosen = |rows: u32| {
        let plan =
            |at: Option<(&Scored, usize)>| Plan { rows, challenge: at.map(|(b, k)| other(b, k).c), ..NONE };
        for pool in 3..7 {
            match release(w, pool, &none, &plan) {
                Err(why) => return format!("refused, {why:?}"),
                Ok((block, k, _, z)) => {
                    let sig = plain::combine(g, &other(&block, k), &z);
                    if sig.is_some_and(|sig| harness::stock::verifies(&p.pk, b"", NEVER, &sig)) {
                        return format!("a forgery at release {}", pool - 2);
                    }
                }
            }
        }
        "no forgery in 4 releases".into()
    };
    thrice("8 of 8, c takes a chosen value after the checks", "c again", AGAIN, &chosen);

    let bend = |s: &mut Signer| s.held_key().tested.inverse[0] ^= 1 << 105;
    let leaves = |shown: &Shown| format!("the response leaves, {}", signed(shown.signed));
    let stays = When { commit: &bend, reveal: &|_| (), answer: &|_| () };
    thrice(
        "8 of 8, bit 105 of a word of kappa^-1, from before Commit",
        "the digest of the key",
        KEY | STEPS,
        &|rows| run(&stays, Plan { rows, ..NONE }, &leaves),
    );

    let back = When { commit: &bend, reveal: &bend, answer: &|_| () };
    thrice("8 of 8, the same bit turns back after Commit", "this digest at Commit", STEPS, &|rows| {
        run(&back, Plan { rows, ..NONE }, &leaves)
    });
    let own = before_answer(&|s| s.held_scores(0)[0] += glaze_proof::Fp::new(1));
    thrice("8 of 8, the own listed score changes after Prove", "the digest of the request", ASKED, &|rows| {
        run(&own, Plan { rows, ..NONE }, &leaves)
    });

    // Two faults that the test does not stop.
    let all = Plan { rows: ALL, ..NONE };
    let early = run(&none, Plan { skip: WIPE_EARLY, ..all }, &divided);
    println!("play: 8 of 8, with the test, y_1 is wiped before its digest, z / c: {early}");
    let verdict = |i: usize| {
        let clear = move |s: &mut Signer| s.held_key().share[0][i] &= !1;
        release(w, 2, &before_answer(&clear), &|_| all).is_err() == (share[0][i] & 1 == 1)
    };
    let (right, ones) =
        ((0..8).filter(|&i| verdict(i)).count(), (0..8).filter(|&i| share[0][i] & 1 == 1).count());
    println!(
        "play: 8 of 8, with the test, bit 0 of a word is cleared: 8 verdicts show {right} bits, {ones} of them set"
    );
}

#[test]
fn five_of_seven() {
    let w = &World::big(5, 7, Seeds::Fixed("attacks-glaze/answer-faults-big"));
    let (share, pk) = (&w.stores[0].share, &w.group.public().pk);
    assert_eq!(w.stores[0].scale, 6);
    let run = |when: &When, plan: Plan, read: &dyn Fn(&Shown) -> String| match release(w, 1, when, &|_| plan)
    {
        Ok((_, _, shown, _)) => read(&shown),
        Err(why) => format!("refused, {why:?}"),
    };
    let divided = |shown: &Shown| {
        let z = shown.bare(&w.set, &[0], &|me, other| Some(w.stores[other].pairs[me]));
        let read = over(&lift(&z, 6), &shown.c, Q);
        let s1: Ints = plus(&read, 1, &w.first_parts(1..5)).iter().map(|p| p.map(|x| x / 6)).collect();
        let right = agree(&read, &share[..5], 1 << 30);
        format!("{right} of 1280 values of the share, {}", forged(joined::forges(pk, &s1)))
    };
    let none = before_answer(&|_| ());
    thrice("5 of 7, no fault, 6 z / c", "nothing", 0, &|rows| {
        run(&none, Plan { rows, ..NONE }, &|s| format!("{}, {}", signed(s.signed), divided(s)))
    });
    let wiped = before_answer(&|s| s.held_call(0).0.fill([0; 256]));
    thrice("5 of 7, the kept nonce is wiped, 6 z / c", "the digest of the nonce", NONCE, &|rows| {
        run(&wiped, Plan { rows, ..NONE }, &divided)
    });

    let sixths = |z: &[[u32; 256]], c: &Int| {
        let truth: Ints = share[..5].iter().map(|x| mul_sparse(c, x)).collect();
        format!("{} of 1280 values of c times the share modulo 6", agree(&lift(z, 6), &truth, 6))
    };
    let alone = |shown: &Shown| sixths(&shown.bare(&w.set, &[0], &|_, _| None), &shown.c);
    thrice("5 of 7, no party corrupt, the sum skips the masks", "the masks again", MASKS, &|rows| {
        run(&none, Plan { rows, skip: SKIP_MASKS, ..NONE }, &alone)
    });
    println!("play: 5 of 7, no fault, same reading: {}", run(&none, NONE, &alone));
    let lost = before_answer(&|s| s.held_key().pairs[1] = [0; 32]);
    let three = |shown: &Shown| {
        let known = |me, other: usize| Some(if other == 1 { [0; 32] } else { w.stores[other].pairs[me] });
        sixths(&shown.bare(&w.set, &[0], &known), &shown.c)
    };
    thrice("5 of 7, party 1 honest, their pair key is wiped", "the digest of the key", KEY, &|rows| {
        run(&lost, Plan { rows, ..NONE }, &three)
    });
    println!("play: 5 of 7, no fault, same reading: {}", run(&none, NONE, &three));

    let first = release(w, 2, &none, &|_| NONE).expect("a release").2;
    let both = |shown: &Shown| {
        assert_eq!(shown.number, first.number);
        let less = |(a, b): (&u32, &u32)| mldsa::ring::sub(*a, *b);
        let z: Vec<u32> = shown.z[0].iter().zip(&first.z[0]).map(less).collect();
        sixths(z.as_chunks().0, &std::array::from_fn(|i| shown.c[i] - first.c[i]))
    };
    let name = Some(first.content[..].try_into().expect("a digest"));
    thrice(
        "5 of 7, no party corrupt, the masks take an old content",
        "the digest of the call",
        CALL,
        &|rows| run(&none, Plan { rows, name, ..NONE }, &both),
    );
    println!("play: 5 of 7, no fault, same reading: {}", run(&none, NONE, &both));
}

type Levers = glaze_lasting_levers::sign::Signer;

/// What one call leaves on the levers: c, the response of party 0 less its masks, and the messages that were signed.
struct Left {
    c: Int,
    z: Ints,
    share: Ints,
    others: Ints,
    pk: Vec<u8>,
    signed: [bool; 2],
}

/// One call in pool number start. With chosen, the kept hash is that of another message once the tests have passed.
fn call(start: u8, plan: Plan, chosen: bool, strike: Strike<Levers>) -> Result<Left, String> {
    set(plan);
    let mut p = Play::new(5, 2, 1, 1);
    (0..start).for_each(|_| p.again());
    p.ready();
    let parts = p.parts();
    let cells = p.ask(Ask::Commit, &[coordinator::commit_request(&parts.1, 0)]);
    if let Err(why) = cells[0] {
        return Err(format!("refused at Commit, {why:?}"));
    }
    let cells = sent(cells);
    let new = || Block::new(&parts.0, &parts.1, 0, &cells).expect("cells");
    let (mut block, mut other) = (new(), new());
    p.approve(APPROVED);
    let seeds = sent(p.ask(Ask::Reveal, &[block.reveal_request()]));
    assert!(block.take_seeds(APPROVED, &seeds) && other.take_seeds(NEVER, &seeds));
    let request = block.score_request((0..2).map(|k| block.steer(k)).collect());
    other.score_request((0..2).map(|k| other.steer(k)).collect());
    assert!(block.take_scores(&sent(p.ask(Ask::Score, &[request]))));
    let (k, request) = p.proved(&mut block, 0);
    let each = p.weighed(&block, &request);
    let keys: Vec<_> =
        p.hosts.iter().map(|h| (h.signer.key().share.clone(), h.signer.key().pairs[0])).collect();
    strike(&mut p.hosts[0].signer);
    set(Plan { c_tilde: other.steer(k).map(|x| x.c_tilde).filter(|_| chosen), ..plan });
    let said = p.ask(Ask::Answer, &each);
    if let Err(why) = said[0] {
        return Err(format!("refused, {why:?}, {} marks", p.marks()[0].len()));
    }
    let (replies, pk) = (sent(said), parts.0.public.pk.clone());
    let mut z = joined::values(&replies[0]);
    let label = *faults::LABEL.lock().expect("a label");
    (1..5).for_each(|l| joined::unmask(&mut z, &label, &keys[l].1, 0, l));
    let signs =
        |b: &Block, m| b.combine(k, &replies).is_some_and(|s| harness::stock::verifies(&pk, b"", m, &s));
    let signed = [signs(&block, APPROVED), signs(&other, NEVER)];
    let others = keys[2..].iter().fold(keys[1].0.clone(), |sum, x| plus(&sum, 1, &x.0));
    assert!(parts.0.centre.is_none() && p.hosts[1].signer.key().scale == 1);
    Ok(Left { c: block.steer(k).expect("a pick").c, z, share: keys[0].0.clone(), others, pk, signed })
}

#[test]
fn levers() {
    let run = |plan: Plan, strike: Strike<Levers>, read: &dyn Fn(&Left) -> String| {
        call(0, plan, false, strike).map_or_else(|why| why, |left| read(&left))
    };
    let divided = |x: &Left| {
        let s1 = over(&x.z, &x.c, P);
        let (right, forgery) =
            (agree(&s1, &x.share, 1 << 30), joined::forges(&x.pk, &plus(&s1, 1, &x.others)));
        format!("{}, {right} of 1792 values of s_1, {}", signed(x.signed[0]), forged(forgery))
    };
    thrice("levers, no fault, z / c", "nothing", 0, &|rows| run(Plan { rows, ..NONE }, &|_| (), &divided));
    thrice("levers, the kept nonce is wiped, z / c", "the digest of the nonce", NONCE, &|rows| {
        run(Plan { rows, ..NONE }, &|s| s.held_call(0).0.fill([0; 256]), &divided)
    });
    thrice("levers, the sum skips the nonce, z / c", "the second response", TWICE, &|rows| {
        run(Plan { rows, skip: SKIP_NONCE, ..NONE }, &|_| (), &divided)
    });
    let fourths = |x: &Left| {
        let read: Ints = x.z.iter().map(|p| p.map(|v| (v + (1 << 17)) >> 18)).collect();
        format!("{}, {} of 1792 values of s_1 modulo 4", signed(x.signed[0]), agree(&read, &x.share, 4))
    };
    thrice("levers, a word of c gains 2^18 after it is formed", "c again", AGAIN, &|rows| {
        run(Plan { rows, bit: Some(18), ..NONE }, &|_| (), &fourths)
    });
    println!("play: levers, no fault, same reading: {}", run(NONE, &|_| (), &fourths));
    let thirds = |x: &Left| {
        let read: Ints = x.z.iter().map(|p| p.map(|v| centred(3 * v, P))).collect();
        let truth: Ints = x.share.iter().map(|s| mul_sparse(&x.c, s)).collect();
        format!("{}, {} of 1792 values of c s_1 modulo 3", signed(x.signed[0]), agree(&read, &truth, 3))
    };
    thrice("levers, bit 1 of the scale", "the digest of the key", KEY, &|rows| {
        run(Plan { rows, ..NONE }, &|s| s.held_key().scale ^= 2, &thirds)
    });
    println!("play: levers, no fault, same reading: {}", run(NONE, &|_| (), &thirds));
    thrice("levers, the share is wiped, z / c", "the digest of the key", KEY, &|rows| {
        run(Plan { rows, ..NONE }, &|s| s.held_key().share.fill([0; 256]), &divided)
    });
    let leaves = |x: &Left| format!("the response leaves, {}", signed(x.signed[0]));
    thrice("levers, the image skips the second part", "the cells again", CELLS, &|rows| {
        run(Plan { rows, skip: SKIP_SECOND, ..NONE }, &|_| (), &leaves)
    });
    thrice("levers, a bit of the kept hash flips before Answer", "the digest of the call", CALL, &|rows| {
        run(Plan { rows, ..NONE }, &|s| s.held_call(0).1[0] ^= 1, &divided)
    });
    let chosen = |rows: u32| {
        for start in 0..4 {
            match call(start, Plan { rows, ..NONE }, true, &|_| ()) {
                Err(why) => return why,
                Ok(left) if left.signed[1] => return format!("a forgery at release {}", start + 1),
                Ok(_) => {}
            }
        }
        "no forgery in 4 releases".into()
    };
    thrice(
        "levers, the kept hash takes a chosen value during the write",
        "the digest of the call",
        CALL,
        &chosen,
    );
}
