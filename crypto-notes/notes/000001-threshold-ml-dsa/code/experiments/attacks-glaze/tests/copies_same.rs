//! Copies and repeats that show nothing new, at 8 of 8 with a dealt key, on blocks of two attempts and dealt coins that
//! are moved into the window.
use attacks_glaze::copies::{APPROVED, Ready};
use attacks_glaze::copies_proofs::Reply;
use attacks_glaze::plain::{Scored, World, answer, each, fp, head, release, reveal, start, sum_links};
use attacks_glaze::{honest, report};
use glaze::params::{Row, row};
use glaze_proof::Pre;
use harness::seed::Seeds;

fn world() -> World {
    World::on_row(Row { per_block: 2, ..row(8, 8).unwrap() }, Seeds::Fixed("attacks-glaze/copies-same"))
}

fn coins(w: &World, pool: u64) -> ([u8; 32], honest::Dealt) {
    let (id, mut coins) = w.coins(pool, 2);
    honest::into_window(&mut coins);
    (id, coins)
}

/// Place 0 is copied after Prove, and the seven others cheat.
#[test]
fn a_copy_at_answer_sends_the_same_bytes() {
    let w = world();
    let (g, (id, coins)) = (&w.group, coins(&w, 0));
    let (ready, mut s) = Ready::new(&w, id, coins);
    let block = w.scored(&mut s, &id, 0, APPROVED, |_| 0, |_| 0).unwrap();
    let (pick, request) = w.call(&block, 0).unwrap();
    let (proofs, responses) = release(&mut s, &request).unwrap();

    // Place 7 proves again from its own store, with another start of the proof of work.
    let (reply, (fixed, seeds)) =
        (Reply::new(g, &ready.toss, 2, &request, 7, &pick, &proofs[7]), ready.fixed(7));
    let own = ready.witness(7, 0, 0, &ready.latents(7, 0, 0)[0]);
    let pre = Pre {
        a: std::array::from_fn(|t| own.a[t] as i32),
        kappa: std::array::from_fn(|t| own.kappa[t] as i32),
        index: fixed[0].j as u8,
        index_top: fixed[0].j2 as u8,
        e: own.e,
        mu: ready.coins.shares[7][0].mu,
    };
    let proof =
        glaze_proof::prove(g.proof(), &reply.statement(g), &pre, own.radius as u32, &seeds[0], &[9; 32]);
    let (proof, mut second) = (proof.unwrap(), proofs.clone());
    assert!(proof != reply.proof);
    second[7] = [&reply.front[..], &(proof.len() as u32).to_le_bytes(), &proof].concat();
    // All cheaters prove the other attempt.
    let mut twins: Vec<_> = (1..8).map(|l| ready.copy_scored(l, &block)).collect();
    let other = each(&mut twins, |_, x| x.prove(&w.call(&block, 1).unwrap().1)).unwrap();
    let other = [vec![vec![]], other].concat();

    let at_answer = |replies: &[Vec<u8>]| {
        let mut x = ready.copy_scored(0, &block);
        assert!(x.prove(&request).unwrap() == proofs[0]);
        match x.answer(&answer(&head(&id, 0), replies, 0)) {
            Ok(z) => if z == responses[0] { "the same bytes" } else { "other bytes" }.to_string(),
            Err(why) => format!("refused, {why:?}"),
        }
    };
    report("the recorded replies", &at_answer(&proofs), "the same bytes");
    report("another valid proof of a cheater", &at_answer(&second), "the same bytes");
    report("valid proofs of another attempt", &at_answer(&other), "refused, Nobody");
}

/// Each process runs two pools of two blocks, and its source gives the same bytes at each call of a step.
/// variants/copies-streams-unnamed.toml shows that this test sees values that repeat.
#[test]
fn bytes_that_repeat_at_a_later_call_repeat_no_value() {
    let w = world();
    let ((id, one), (id2, two)) = (coins(&w, 1), coins(&w, 2));
    let (ready, mut s) = Ready::new(&w, id, one);
    let blocks = |s: &mut [_], id| [0, 1].map(|b| w.scored(s, id, b, APPROVED, |_| 0, |_| 0).unwrap());
    let [a, b] = blocks(&mut s, &id);
    s.iter_mut().enumerate().for_each(|(i, x)| x.take_coins(two.coins(id2, &w.set, i)));
    let pool = w.pool(&mut s, &id2, 2, |_| 0).unwrap();
    let [c, _] = blocks(&mut s, &id2);
    let same = |x: &[Vec<u8>], y: &[Vec<u8>], from| (0..8).filter(|&i| x[i][from..] == y[i][from..]).count();
    let line = |step: &str, count: usize, of: &str| {
        report(step, &format!("{count} of {of} repeat"), &format!("0 of {of} repeat"));
    };
    let old = &ready.pool;
    line("Pool1", same(&old.secrets, &pool.secrets, 0) + same(&old.checks, &pool.checks, 0), "16 secrets");
    line("Pool5", same(&old.openings, &pool.openings, 18), "8 salts");
    line("Commit", same(&a.pads, &b.pads, 0) + same(&a.pads, &c.pads, 0), "16 seeds of pads");
    // The judge scores each block once more on other bytes, so that E and the score cancel and the dithers stay.
    let toss = w.toss(&id2, &pool.first, &pool.secrets);
    let second = Ready { w: &w, coins: two, pool, toss, blocks: 2 };
    let dithers = |ready: &Ready, place: usize, block: &Scored| {
        let mut x = ready.copy_committed(place, block.b..block.b + 1);
        x.reveal(&block.reveal, APPROVED).unwrap();
        let again = x.score(&block.request, &w.bytes("score", place, 1)).unwrap();
        [0, 6].map(|at| fp(&again[at..]) - fp(&block.scores[place][at..]))
    };
    let near = |place: usize| {
        let (x, others) =
            (dithers(&ready, place, &a), [dithers(&ready, place, &b), dithers(&second, place, &c)]);
        (0..4).filter(|&n| (x[n % 2] - others[n / 2][n % 2]).centered().abs() <= 2).count()
    };
    line("Score", (0..8).map(near).sum(), "32 dithers");
}

/// One value serves all parties at Pool1, Pool5 and Commit.
#[test]
fn one_value_for_all_parties_and_steps_repeats_no_value() {
    let w = world();
    let (id, coins) = coins(&w, 3);
    let (s, bytes) = (&mut w.processes(&id, &coins), [7; 32]);
    let first = each(s, |_, x| x.pool_start(&start(&id, &w.set, 2), &bytes)).unwrap();
    let secrets = each(s, |_, x| x.pool_echo(&first.concat())).unwrap();
    let links = sum_links(&each(s, |_, x| x.pool_toss(&secrets.concat())).unwrap());
    let checks = each(s, |_, x| x.pool_link(&links)).unwrap();
    let commits = each(s, |_, x| x.pool_check(&checks.concat(), &bytes)).unwrap();
    let openings = each(s, |_, x| x.pool_settle(&commits.concat())).unwrap();
    each(s, |_, x| x.pool_ready(&openings.concat())).unwrap();
    let commits = each(s, |_, x| x.commit(&head(&id, 0), &bytes)).unwrap();
    let pads = each(s, |_, x| x.reveal(&reveal(&w.group, &id, 0, APPROVED, &commits).0, APPROVED)).unwrap();
    let all = [secrets, checks, openings, pads].concat();
    let apart: std::collections::HashSet<_> = all.iter().map(|x| &x[x.len() - 32..]).collect();
    report("secrets, salts and seeds of pads", &format!("{} of 32 differ", apart.len()), "32 of 32 differ");
}
