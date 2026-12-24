//! What a step of the set-up frees does not depend on its secret inputs, but for parts of a message that leaves in the
//! clear. Each test compares two runs on blocks up to 1 MB. Private steps are read by path.
#[path = "cases/alike.rs"]
mod alike;
#[path = "common/transfers.rs"]
mod ends;
#[allow(dead_code)]
#[path = "common/keep.rs"]
mod keep;
#[allow(dead_code)]
#[path = "../src/setup/program.rs"]
mod program;
#[allow(dead_code)]
#[path = "../src/setup/rows.rs"]
mod rows;
#[allow(dead_code)]
#[path = "../src/setup/share.rs"]
mod share;
#[allow(dead_code)]
#[path = "../src/setup/transfers.rs"]
mod transfers;

use ends::Ends;
use glaze_lasting::draws::Draws;
use glaze_lasting::pairs::Pairs;
use glaze_lasting::params::Form;
use glaze_lasting::setup::{links, shape, shape::Shape};
use glaze_lasting::{code, columns, deal, draws, error, lanes, pairs, params, trees, zq};
use keep::freed;
use moulin_core::field::{F3, Fp};
use moulin_core::secret::Secret;
use moulin_mpc::mac::Rows;
use moulin_mpc::program::Program;

type Blocks = Vec<Vec<u8>>;
const SHAPE: Shape = Shape { form: Form::small(2, 2), threshold: 3, parties: 5 };
const SID: [u8; 64] = [8; 64];

/// Whether two runs free the same words. A run before them forms the tables that are formed once.
fn alike(run: impl Fn(u8) -> Blocks) -> bool {
    let all = [run(3), run(1), run(2)];
    alike::alike(&all[1], &all[2])
}

/// The keys and draws of party 1.
fn party(seed: u8) -> (Pairs, Draws) {
    (Pairs::new(&deal::members(3, 5, &[seed; 32])[1], &[0, 1, 2, 3, 4]), Draws::new(&[seed; 64], &SID))
}

/// The result of work that also gives a message, and the freed blocks that are no part of this message.
fn beside<T>(all: &mut Blocks, work: impl FnOnce() -> (Vec<u8>, T)) -> T {
    let mut out = None;
    let blocks = freed(|| out = Some(work()));
    let (message, result) = out.expect("a result");
    let used = |x: &[u8]| x.iter().rposition(|&b| b != 0).map_or(0, |at| at + 1);
    let sent = |x: &[u8]| message.windows(used(x)).any(|w| *w == x[..used(x)]);
    all.extend(blocks.into_iter().filter(|x| !sent(x)));
    result
}

#[test]
fn a_plain_copy_differs() {
    let copied = |seed| {
        let (x, mut all) = (party(seed).1.uniform_p("x", 0, 9), Vec::new());
        beside(&mut all, || (vec![1; 99], drop(std::hint::black_box(x.to_vec()))));
        all
    };
    assert!(!alike(copied));
}

/// Each turn of a pair, also on a changed message, and then the end of both sides.
#[test]
fn transfers_free_public_values_alone() {
    let mut refused = 0;
    for (turn, change) in (0..8).flat_map(|turn| [(turn, None), (turn, Some(639)), (turn, Some(usize::MAX))])
    {
        let run = |seed| {
            let (mut e, acts, mut sent) = (Ends::new([1, 0], 62, seed as u64), 1 - turn % 2, None);
            if turn > 0 {
                e.until(turn - 1, &mut |_, _| ()).expect("turns");
                let last = e.last.len() - 1;
                change.inspect(|&at| e.last[last.min(at)] ^= 1);
            }
            let mut all = freed(|| sent = Some(e.pair[acts].turn(turn, &e.draws[acts], &e.last)));
            let [mut grower, holder] = e.pair;
            all.extend(freed(|| (grower.sending(), grower.receiving(), grower, holder)));
            (all, sent.expect("a turn").is_err())
        };
        refused += run(1).1 as usize;
        assert!(alike(|seed| run(seed).0), "{turn} {change:?}");
    }
    assert!(refused >= 5);
}

#[test]
fn the_program_on_the_engine_frees_public_values_alone() {
    let (layout, public) = (SHAPE.layout(), party(9).1);
    let squares = Vec::from_iter(public.uniform_p("x", 0, 2 * SHAPE.form.keyed()).iter().map(|&x| x * x));
    let opened = public.uniform_p("x", 1, SHAPE.form.dealt() + 3 * (SHAPE.masks() - 1));
    assert!(alike(|seed| {
        let draws = party(seed).1;
        let mut p = Program::new(&layout, draws.uniform_p("x", 0, layout.fresh().end), false);
        p.take_products(&draws.uniform_p("x", 1, layout.products().len()), &squares);
        let made = program::open(&SHAPE, &mut p).expect("squares");
        freed(|| {
            p.receive(&opened);
            made.keep(&SHAPE, &p)
        })
    }));
}

#[test]
fn hand_over_lift_and_deal_free_public_values_alone() {
    let (dealt, mut sums) = (SHAPE.form.dealt(), Vec::new());
    let opened = party(9).1.uniform_p("x", 0, dealt);
    zq::pack(&party(9).1.uniform_q("x", 0, dealt), &mut sums);
    assert!(alike(|seed| {
        let ((pairs, draws), mut all) = (party(seed), Vec::new());
        let handed = Vec::from_iter((0..5).map(|h| draws.uniform_p("x", h, SHAPE.handed(h))));
        let rest = beside(&mut all, || share::hand_over(&SHAPE, &pairs, &draws, &SID, handed));
        let v = draws.uniform_p("x", 5, dealt);
        let w = beside(&mut all, || share::raise(&SHAPE, &pairs, &draws, &SID, v));
        let mut own = beside(&mut all, || share::deal(&SHAPE, &pairs, &SID, &opened, &w));
        all.extend(freed(|| share::dealt(&SHAPE, &mut own, &sums)));
        all.extend(freed(|| [0, 2].map(|j| share::of_pair(&SHAPE, &draws, 1, j, &rest))));
        all.extend(freed(|| (rest, w, own)));
        all
    }));
}

#[test]
fn rows_claims_and_the_tie_free_public_values_alone() {
    let (n, count, set) = (SHAPE.masks(), SHAPE.transfers(), [0, 1, 2, 3, 4]);
    let first = rows::First::new(&SHAPE, &SID, &[1; 64]);
    let second = rows::Second::new(&SHAPE, &first, &set, &SID, &[2; 64]);
    assert!(alike(|seed| {
        let (pairs, draws) = party(seed);
        let three = |number, count| {
            draws.uniform_p("x", number, 3 * count).as_chunks().0.iter().map(|&x| F3(x)).collect()
        };
        let masks = draws.uniform_p("x", 0, n).to_vec();
        let row = Rows::of(n, Fp::ZERO, vec![Fp::ONE; n], three(1, 1), masks, three(2, n));
        let (tied, mut both) = (draws.uniform_q("x", 0, SHAPE.form.keyed()), vec![0; 65 * count]);
        draws.bytes("x", 0, &mut both);
        let choices = Vec::from_iter(both[64 * count..].iter().map(|x| x & 1));
        let picked =
            Vec::from_iter((0..32 * count).map(|x| both[x + 32 * (x / 32 + choices[x / 32] as usize)]));
        let (mut own, mut ends, mut sent) = (None, None, Vec::with_capacity(SHAPE.linked(15, 0, 1)));
        let mut all = freed(|| own = Some(rows::Own::new(&SHAPE, &pairs, &draws, &SID, &tied, &row)));
        let own = own.expect("rows");
        all.extend(freed(|| {
            let prover = own.commit(&SHAPE, &SID, &draws, [1, 0], &both, &mut sent);
            let verifier = rows::hold(&SHAPE, &SID, [1, 0], &choices, &picked, &sent).expect("keys");
            ends = Some(([prover], [verifier]));
        }));
        let (mut provers, mut verifiers) = ends.expect("ends");
        // A changed tree is refused.
        sent[SHAPE.trees() - 1] ^= 1;
        all.extend(freed(|| assert!(rows::hold(&SHAPE, &SID, [1, 0], &choices, &picked, &sent).is_err())));
        all.extend(freed(|| {
            let sums = Secret::new([first.sum(&provers[0].tags), second.sum(1, &verifiers[0].keys)]);
            let claims = first.claims(&pairs, &SID, &tied, &own.y);
            (sums, claims, second.element(&first, row, &[5; 12]))
        }));
        all.extend(freed(|| rows::lasting(&SHAPE, &mut provers, &mut verifiers)));
        all.extend(freed(|| (own, provers, verifiers)));
        all
    }));
}
