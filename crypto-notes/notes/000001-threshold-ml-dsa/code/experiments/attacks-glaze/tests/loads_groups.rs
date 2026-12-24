//! Groups whose numbers differ from the row, as only the feature testing of glaze builds them, and passing faults in values that a load or a group forms once
//! (specs/glaze.md, section 11, and the limits in glaze/core/README.md), at 8 of 8 with party 0 honest unless a play says otherwise. Sessions are those
//! of the crate, with its block size and proofs, on dealt coins that name the chain and far of the group in use. Counts
//! over many releases come from src/loads_many.rs, whose head says what is ideal there.
use attacks_glaze::honest::{self, Dealt};
use attacks_glaze::loads::*;
use attacks_glaze::loads_many::*;
use attacks_glaze::plain::{self, Scored, World, load};
use glaze::dealer;
use glaze::fips::Public;
use glaze::nonce::Samplers;
use glaze::params::{self, Row};
use glaze::session::{Group, Signer};
use glaze_proof::{Fp, Params};
use harness::seed::Seeds;
use std::f64::consts::LN_2;
use std::sync::Arc;

/// What the call for groups says to these numbers.
fn by_the_call(e: &Eight, row: Row, proof: Params) -> String {
    let p = &e.w.group.public();
    let public =
        Public::from_parts(p.format, p.rho, &p.t1.iter().map(|x| x.map(i64::from)).collect::<Ints>(), &p.t0);
    dealer::group_plain(row, proof, public, None).map_or_else(|why| format!("{why:?}"), |_| "a group".into())
}

/// The coalition names the first attempt on which the rule holds for E plus the honest score and for the sum of all
/// scores, both in nats. Member 1 adds cheat nats to each score that it sends.
fn named(e: &Eight, g: &Arc<Group>, cheat: f64, rule: &dyn Fn(f64, f64) -> bool, mut pool: u64) -> String {
    let (w, mut s) = e.signers(g, load(g, e.honest()));
    s[1].cheat_by((cheat * params::UNITS_PER_LN2 as f64 / LN_2) as i64);
    let seen = std::cell::Cell::new((0.0, 0.0));
    let name = |block: &Scored, coins: &Dealt| {
        (0..g.per_block()).find_map(|k| {
            let sent: Vec<Fp> = block.scores.iter().map(|r| plain::fp(&r[6 * k..])).collect();
            let shares = coins.shares[1..].iter().map(|own| own[block.b * g.per_block() + k].e);
            let (honest, all) =
                (shares.fold(sent[0], |a, b| a + b), sent.iter().fold(Fp::ZERO, |a, &b| a + b));
            seen.set((nats(honest), nats(all)));
            let pick = rule(nats(honest), nats(all)).then(|| w.pick(block, k))??;
            Some((k, pick, plain::prove(&block.id, block.b, k, &sent)))
        })
    };
    match release_by(&w, &mut s, &mut pool, 80, &name) {
        Ok(Some(_)) => format!(
            "released with E plus its score at {:.2} and the sum at {:.2}",
            seen.get().0,
            seen.get().1
        ),
        Ok(None) => "no such attempt".into(),
        Err(why) => format!("a step refuses, {why:?}"),
    }
}

/// E is never below zero, so E plus the honest score below zero shows a low score.
#[test]
fn lower_level() {
    let e = Eight::new("attacks-glaze/loads-level");
    let (truth, key) = (&e.w.group, e.honest());
    let row = Row { level: 0, ..*truth.row() };
    let g = &e.by_hand(row, &|_| {});
    stored("level 0, group_plain", &by_the_call(&e, row, *truth.proof()));
    stored("level 0, by hand", &e.signs(g, load(g, key), 0));
    let rule = |honest: f64, all: f64| honest < 0.0 && all >= 0.0;
    stored("level 0, a low attempt", &named(&e, g, 0.0, &rule, 100));
    stored("level 2.41, a low attempt", &named(&e, truth, 0.0, &rule, 100));
    stored("level 0, low attempts", &e.keeps(g, key, &|v| v < 0.0, 400, "level"));
    stored("level 0, all attempts", &e.keeps(g, key, &|_| true, 4000, "level"));
    stored("level 2.41, the lower attempts", &e.keeps(truth, key, &|v| v < 2.2, 400, "level"));
}

/// With a chain of 4, E lies below 4 ln 2 or far away, so E plus the honest score above 4 ln 2 shows a high score.
#[test]
fn shorter_chain() {
    let e = Eight::new("attacks-glaze/loads-chain");
    let (truth, key) = (&e.w.group, e.honest());
    let row = Row { chain: 4, ..*truth.row() };
    let g = &e.by_hand(row, &|_| {});
    stored("chain 4, group_plain", &by_the_call(&e, row, *truth.proof()));
    stored("chain 4, by hand", &e.signs(g, load(g, key), 0));
    let rule = |v: f64| v > 4.0 * LN_2 && v < 4.0 * LN_2 + 0.5;
    stored("chain 4, high attempts", &e.keeps(g, key, &rule, 400, "chain"));
    stored("chain 13, same rule", &e.keeps(truth, key, &rule, 400, "chain"));
}

/// Member 1 adds 3 nats to its scores and proves from the true ones. With no repetition of the combination the argument
/// tests no constraint. The set with one query also has one repetition, one point, one polynomial in the degree test and
/// no proof of work. This prover fails there, since it does not aim at the opened position.
#[test]
fn weaker_argument() {
    let e = Eight::new("attacks-glaze/loads-argument");
    let (truth, key) = (&e.w.group, e.honest());
    let rule = |honest: f64, all: f64| honest < 0.0 && all >= 2.41;
    for (name, proof) in [
        ("one query", Params { queries: 1, eta: 1, rho: 1, lp: 1, grind: 0, ..*truth.proof() }),
        ("no combination", Params { rho: 0, ..*truth.proof() }),
    ] {
        let g = &e.by_hand(*truth.row(), &|g| *g.parts().proof = proof);
        let bits = glaze_proof::params::soundness(&proof);
        let degree = if bits.degree_test > 0.0 { "a bound" } else { "no bound" };
        let bits = format!(
            "{:.0} bits on the combination and {:.0} on the positions, with {degree} on the degree test",
            bits.combination, bits.positions
        );
        stored(&format!("{name}, group_plain"), &by_the_call(&e, *truth.row(), proof));
        stored(&format!("{name}, by hand"), &format!("{}, at {bits}", e.signs(g, load(g, key), 0)));
        stored(&format!("{name}, a false score"), &named(&e, g, 3.0, &rule, 100));
    }
    stored("level192, a false score", &named(&e, truth, 3.0, &rule, 100));
}

/// Party 0 takes the samplers of 20 of 20. They draw about half the variance, but for the part along the rest that the
/// latent gives.
#[test]
fn other_samplers() {
    let e = Eight::new("attacks-glaze/loads-samplers");
    let (truth, key) = (&e.w.group, e.honest());
    let other = params::derive(&params::row(20, 20).expect("a row"));
    let g = &e.by_hand(*truth.row(), &|g| *g.parts().samplers = Samplers::new(&other));
    let outcome = |g| format!("{}; {}", e.signs_alone(g, 0), e.lines(g, key, [200, 2000], 0, "samplers"));
    stored("samplers of 20 of 20", &outcome(g));
    stored("samplers of the row", &outcome(truth));
}

/// Eight honest signers at 8 of 12 take coins with the chain and far of 8 of 8. calc/security/attacks-glaze-other-coins.py
/// gives the lack that follows.
#[test]
fn coins_of_another_row() {
    let w = World::big(8, 12, Seeds::Fixed("attacks-glaze/loads-coins"));
    let other = params::row(8, 8).expect("a row");
    let run = || {
        let e = Eight {
            t: Vec::new(),
            own: Vec::new(),
            w: World { stores: Vec::new(), set: w.set.clone(), group: w.group.clone(), seeds: w.seeds },
        };
        let maker = e.by_hand(Row { level: other.level, chain: other.chain, ..*w.group.row() }, &|_| {});
        for pool in 0..8 {
            let coins = honest::deal_coins(&w.seeds.get("coins", 0, pool), &maker, w.group.per_block());
            let (id, draw) = (w.seeds.get("id", 0, pool), |_| pool);
            let mut s: Vec<Signer> = w.processes(&id, &coins);
            w.pool(&mut s, &id, 1, draw)?;
            let block = w.scored(&mut s, &id, 0, APPROVED, draw, draw)?;
            if let Some((k, pick, request)) = w.first_call(&block) {
                let (proofs, responses) = plain::release(&mut s, &request)?;
                return Ok(shown(&w, &block, k, &pick, &proofs, &responses).signed);
            }
        }
        Ok(false)
    };
    let words = |r: Result<bool, glaze::session::Abort>| {
        r.map_or_else(|why| format!("a step refuses, {why:?}"), |x| format!("signs: {x}"))
    };
    stored("coins of 8 of 8 at 8 of 12", &words(run()));
}

/// One flipped bit at party 0, in a word of kappa^-1 or phi (96 bits after the point), or in the variance of the second
/// part as the samplers read it. At the bits after 105 and 112, four releases give no signature.
#[test]
fn faults_in_the_nonce() {
    let e = Eight::new("attacks-glaze/loads-faults");
    let g = &e.w.group;
    let bent = |inverse: u32, phi: u32| {
        let mut k = load(g, e.honest());
        k.tested.inverse[0] ^= 1i128.checked_shl(inverse).unwrap_or(0);
        k.tested.phi[0] ^= 1i128.checked_shl(phi).unwrap_or(0);
        k
    };
    let outcome =
        |i, p| format!("{}; {}", e.signs(g, bent(i, p), 0), e.lines(g, &bent(i, p), [1, 16], 0, "faults"));
    stored("bit 105 of a word of kappa^-1", &outcome(105, 128));
    stored("bit 112 of a word of phi", &outcome(128, 112));
    stored("no fault", &outcome(128, 128));
    stored("bit 106 of a word of kappa^-1", &e.signs(g, bent(106, 128), 50));
    stored("bit 113 of a word of phi", &e.signs(g, bent(128, 113), 50));
    stored("bit 101 of a word of kappa^-1", &e.lines(g, &bent(101, 128), [16, 400], 0, "faults"));
    stored("bit 96 of a word of kappa^-1", &e.lines(g, &bent(96, 128), [16, 400], 0, "faults"));
    // The first polynomial of the second part has a number of its own, so the count reads the other five.
    let mut d = *g.derived();
    d.var2.0 ^= 1 << 32;
    let narrow = &e.by_hand(*g.row(), &|g| *g.parts().samplers = Samplers::new(&d));
    let second = |g| format!("{}; {}", e.signs_alone(g, 100), e.lines(g, e.honest(), [16, 400], 6, "faults"));
    stored("bit 32 of the variance, second part", &second(narrow));
    stored("no fault, second part", &second(g));
    let (k, numbers) = (e.honest(), e.by_hand(*g.row(), &|g| *g.parts().derived = d));
    let refused = loaded(&numbers, k, &k.share, &k.share, &k.tested.kappa, 1).map(drop);
    stored("the same bit in the numbers of the group, a load", &format!("{refused:?}"));
}

/// One flipped bit in level or window at party 0. The value far moves with them, so coins of the row are refused. The
/// fault passes beside seven cheaters who take the bent numbers too. The dealer of coins then stands for a session of the
/// engine on the task of the bent group, which tests/loads_engine.rs finds.
#[test]
fn faults_in_the_test() {
    let e = Eight::new("attacks-glaze/loads-test");
    let (truth, key) = (&e.w.group, e.honest());
    let level = &e.by_hand(*truth.row(), &|g| g.parts().derived.level ^= 1 << 40);
    let window = &e.by_hand(*truth.row(), &|g| g.parts().derived.window ^= 1 << 44);
    for (name, g) in [("bit 40 of the level", level), ("bit 44 of the window", window)] {
        let (id, coins) = e.w.coins(0, 1);
        let mut s = Signer::new(g.clone(), load(g, key));
        s.take_coins(coins.coins(id, &e.w.set, 0));
        let start = s.pool_start(&plain::start(&id, &e.w.set, 1), &[1; 32]).map(drop);
        stored(&format!("{name}, coins of the row"), &format!("{start:?}"));
    }
    let under = |_, all: f64| (0.6..2.4).contains(&all);
    stored("bit 40 of the level, a sum under 2.41", &named(&e, level, 0.0, &under, 100));
    stored("no fault, a sum under 2.41", &named(&e, truth, 0.0, &under, 100));
    stored("bit 40 of the level, low attempts", &e.keeps(level, key, &|v| v < 0.0, 400, "test"));
    let below = |honest: f64, all: f64| honest < 0.0 && all < 0.0;
    stored("bit 44 of the window, a sum below zero", &named(&e, window, 0.0, &below, 200));
    stored("no fault, a sum below zero", &named(&e, truth, 0.0, &below, 200));
    stored(
        "bit 44 of the window, low attempts",
        &e.keeps(window, key, &|v| (-1.0..0.0).contains(&v), 400, "test"),
    );
}
