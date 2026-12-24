//! The sealed form of Serac among three signers in three stages: one good signer, one that is copied and one cheater.
//! variants/serac-first-seal.toml plays it with seals on Top and the first stage alone.
mod serac_rig;

use attacks_frazil::outcome;
use serac::order::Name;
use serac::view::Limits;
use serac::{Party, rule, sealed};
use serac_rig::{Rig, Shown, row, whole};

/// Takes off the seals with the tags that were sent on this view. The cheater reads its own messages.
fn unsealed(x: &Rig, mut shown: Shown) -> Shown {
    let p = x.group().profile;
    let (limits, bare, parts) = (Limits::new(&p), Limits::without(&p, rule::SEALS), p.parts(7));
    for (stage, (d, sent)) in shown.sent.iter_mut().enumerate() {
        let one = |j: usize| sent[j].clone().unwrap_or(vec![0; limits.sent_bytes(&parts, stage + 1, j)]);
        let all: Vec<_> = (0..3).map(one).collect();
        let [copied, own] = [&limits, &bare].map(|l| sealed::open(l, (7, d), stage + 1, &all));
        (sent[1], sent[2]) = (Some(copied[1].clone()), Some(own[2].clone()));
    }
    shown
}

#[test]
fn later_blocks_need_a_seal_of_their_own() {
    let mut x = Rig::filled(&row((3, 3, 1), 3).sealed(), "seals", 1);
    let ((id, kit), nonce, mut all) = (x.ready()[0], x.w.coordinator.ready()[0].1[0], x.originals());
    // All send Top and the first stage. The good signer gets no reply, so it keeps the later blocks.
    let open = |x: &Rig, all: &mut [(usize, Party)], id, number| {
        all[2].1.leave_out(rule::SEALS);
        unsealed(x, x.lead(all, b"approved", (id, kit), (number, 3, 1)).unwrap())
    };
    let (first, mut gaps) = (open(&x, &mut all, id, 0), Vec::new());
    for number in 1..=5 {
        // The next batch carries these blocks, and a new copy joins it.
        all.truncate(1);
        all.extend(x.copies(&[1, 2], None));
        let block = |index| Some(Name { batch: id.0, index });
        let next = x.carry(&mut all, vec![Some(nonce), None, block(1), block(2)]).unwrap();
        gaps.push(x.gap(&first, &open(&x, &mut all, next, number), 6).from(512));
    }
    let shown = whole(x.group(), &gaps).0;
    outcome(
        "serac-seals",
        &[format!("five later attempts on the carried blocks show {shown} polynomials of s2")],
    );
}
