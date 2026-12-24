//! The sent bits of a sealed proof in the bound form (specs/glaze-joined-forms.md, section 3). This file runs through
//! joined-sent-bits.toml, which gives the prover a record of the jumps that it takes on these bits. The record stands
//! for an exact trace of these jumps, and no time is measured. As built it stays empty,
//! so the control is the line on three blocks under the change. Row 201, 7 of 10, has blocks of three attempts. The key
//! stands under a fixed seed of the matrix, with no test of its file, and a dealer puts the coins where each attempt
//! passes.
use attacks_glaze::joined::Deal;
use attacks_glaze::joined::honest::bound::{self, Desk};
use attacks_glaze::joined::honest::run::into_window;
use attacks_glaze::report;
use glaze::latent::{Toss, shell};
use glaze_joined::bound::coordinator::Block;
use glaze_joined::bound::pool::dealt;
use glaze_joined::form::{BOUND, Form};
use glaze_joined::relation::JUMPS;
use glaze_joined::wire::HEAD;
use glaze_joined::{blocks, toss};

const BLOCKS: usize = 12;

fn desk() -> Desk {
    let d = Deal::passing(Form { kind: BOUND, level: 192 }, 201, &[127], 6);
    let (group, keys) = (d.group(), d.keys(0).expect("keys"));
    let (ready, pool) = dealt(&group, &keys, BLOCKS, &[3; 32], &into_window(&group)).expect("a pool");
    Desk { signers: bound::signers(&group, keys, ready), group, pool }
}

/// The shell of the first run. All attempts of a block share the masks of the bits, and the 63 bits from number 17 on
/// have a single one, at the shell. So two runs differ at their two shells.
fn first(runs: [&Vec<u8>; 3]) -> Option<usize> {
    let differ = |other: &Vec<u8>, s: usize| runs[0].get(17 + s) != other.get(17 + s);
    let both: Vec<usize> = (0..63).filter(|&s| differ(runs[1], s) && differ(runs[2], s)).collect();
    (both.len() == 1).then(|| both[0])
}

#[test]
fn three_runs_on_one_block() {
    // All signers step once up to Score. Signer 0 and two copies of it then take calls on the three attempts, on the
    // true gates of Score. Nobody opens their seals.
    let (mut d, mut copies) = (desk(), [desk().signers.swap_remove(0), desk().signers.swap_remove(0)]);
    let (group, pool, mut traces, mut shells) = (d.group.clone(), d.pool.clone(), Vec::new(), Vec::new());
    for b in 0..BLOCKS {
        let committed = d.commit(b, 7);
        let view = d.signers[0].plain().held(b).expect("a pool").0;
        let truth = |k: usize| {
            let (context, by) =
                (toss::context(&pool.plain.sid, 0, b as u32), toss::shifts(&view.toss, 0, 3 * b + k));
            let fixed = blocks::fixed(&context, &view.seeds[b], 3 * b + k);
            shell(&fixed, &Toss { shift: by[0].into(), shift2: by[1].into() })
        };
        shells.push([truth(0), truth(1), truth(2)]);
        let mut block = Block::new(&group, &pool, b, &committed).expect("sums");
        let each = d.reveal(&mut block, b"m").1;
        d.score(&mut block, &each);
        for s in copies.iter_mut() {
            s.commit(&each[0][..HEAD], &[7; 32]).expect("the same reply");
            bound::reveal(s, &block.reveal_request(), b"m").expect("a sealed seed");
            s.score(&each[0]).expect("sealed scores");
        }
        let [one, two] = &mut copies;
        let mut runs = Vec::new();
        for (k, s) in [&mut d.signers[0], one, two].into_iter().enumerate() {
            JUMPS.take();
            s.prove(&block.prove_requests(k)[0]).expect("a sealed proof");
            runs.push(JUMPS.take());
        }
        traces.push(runs);
    }
    let unlike = |s: &[usize; 3]| s[0] != s[1] && s[0] != s[2] && s[1] != s[2];
    let chosen: Vec<usize> = (0..BLOCKS).filter(|&b| unlike(&shells[b])).collect();
    let all =
        |b: usize| (0..3).all(|k| first([0, 1, 2].map(|x| &traces[b][(k + x) % 3])) == Some(shells[b][k]));
    let shown = chosen.iter().filter(|&&b| all(b)).count();
    let outcome =
        format!("all three shells in {shown} of the {} blocks, of {BLOCKS}, where they differ", chosen.len());
    report("three runs on one block", &outcome, "");
    let apart = |b: usize| first([0, 1, 2].map(|x| &traces[(b + x) % BLOCKS][x])) == Some(shells[b][0]);
    let shown = (0..BLOCKS).filter(|&b| apart(b)).count();
    report("three runs on three blocks", &format!("the first shell in {shown} of {BLOCKS}"), "");
}
