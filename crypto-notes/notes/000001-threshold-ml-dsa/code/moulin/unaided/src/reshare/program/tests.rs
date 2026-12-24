use moulin_core::field::{F3, Fp, Fq};

use super::*;
use crate::convert::{BASE, WIDE, claims, dq, listed, masked, of_wide, share_out, shifted, test, weights};
use crate::testing::{World, sum, tape};

/// A conversion from two old parties to three receivers at threshold 2, with a change to the sums of the masked
/// opening and to the first receiver's dealt values. It says whether the test passes and the shares give s1.
fn convert(change_sums: fn(&mut [Fp]), change_dealt: fn(&mut [Fq])) -> (bool, bool) {
    let (placement, toss) = (Placement::reshare(), Coin::on([1; 64], 4, [2; 64]));
    let mut world = World::new(placement.layout(), 2, "reshare");
    let mut stages = world.each(|program| ReshareProgram::new(program, &placement));
    let m =
        world.programs.iter_mut().zip(&stages).map(|(program, own)| own.dealt(program)).collect::<Vec<_>>()
            [0];
    while world.programs.iter_mut().zip(&mut stages).all(|(program, own)| own.stage(program, &toss).unwrap())
    {
        world.open();
    }
    assert!(world.openings_hold());
    let s1: Vec<i64> = (0..BASE as i64).map(|i| i % 9 - 4).collect();
    let shift: Vec<Fp> = s1.iter().zip(world.values(m)).map(|(&s, m)| Fp::from_i64(s) - m).collect();
    let kept: Vec<Kept> =
        stages.into_iter().zip(&world.programs).map(|(own, program)| own.keep(program)).collect();
    let mut stream = tape("wide");
    let wide = [0, 1]
        .map(|_| (0..WIDE).map(|_| stream.draw::<4>(1 << 28, 28) as i128 - (1 << 27)).collect::<Vec<_>>());
    let total: Vec<Fq> = (0..WIDE).map(|i| of_wide(wide[0][i] + wide[1][i])).collect();
    let mut dealt = share_out(&total, 2, 3, &mut stream).unwrap();
    change_dealt(&mut dealt[0]);
    let mut sums = sum(&[0, 1].map(|i| masked(&kept[i].conversion, &wide[i]).to_vec()));
    change_sums(&mut sums);
    let (seeds, rows): (Vec<_>, Vec<_>) = kept
        .into_iter()
        .map(|own| (own.seed.elements(&[F3::ZERO; 4]).shares().to_vec(), own.conversion))
        .unzip();
    let cw = weights(&[3; 64], &sum(&seeds));
    let opened: Vec<_> =
        rows.into_iter().map(|rows| claims(rows, &cw, &sums, &shift).shares().to_vec()).collect();
    let (dq, said): (_, Vec<Fq>) =
        (dq(&sums, &shift), dealt.iter().flat_map(|own| listed(&cw, own)).collect());
    let [first, second] = [0, 1].map(|j| shifted(&dealt[j], &dq));
    let right = (0..BASE).all(|i| first[i] + first[i] - second[i] == Fq::from_i64(s1[i]));
    (test(&sum(&opened), &cw, &dq, &said, 2).is_ok(), right)
}

#[test]
fn conversion_gives_shares_of_s1_and_refuses_a_false_sum_or_share() {
    assert_eq!(convert(|_| (), |_| ()), (true, true));
    assert_eq!(convert(|sums| sums[5] = sums[5] + Fp::ONE, |_| ()), (false, false));
    assert_eq!(convert(|sums| sums[BASE] = sums[BASE] + Fp::ONE, |_| ()), (false, true));
    assert_eq!(convert(|_| (), |dealt| dealt[5] = dealt[5] + Fq::ONE), (false, false));
}
