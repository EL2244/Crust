//! False bits in a batch (specification, sections 5 to 7). Nobody is corrupt but the coordinator. A bit is
//! (1 + a / b) / 2 for the root b of the opened square of a. If the helpers read bit i of a nonce with the root
//! 2^(i - 1) b / 4096, its term in the nonce is 2^(i - 1) plus or minus 4096. Then xi is (2^23 - 1) / 2 plus a
//! multiple of 4096, and psi = xi + 8 c s1 shows c s1, since 8 c s1 lies within 1,568 of zero. The plays differ in
//! the way by which the false roots get past the check. All steps are real, from key generation to round 2.
#[path = "support/batch.rs"]
mod support;
use attacks_gyre_helped::algebra::from_two;
use attacks_gyre_helped::judge::{NO_KEY, key, report};
use attacks_gyre_helped::world::Keys;
use gyre_helped::engine::Step;
use gyre_helped::extension::F16;
use gyre_helped::field::{centre, inverse, mul, of_signed, sub};
use gyre_helped::keygen::Committee;
use gyre_helped::pack::{Geometry, lane, point};
use support::*;

/// How the coordinator treats the check.
#[derive(Clone, Copy, PartialEq)]
enum Way {
    /// It relays all messages truly.
    Honest,
    /// It sends false squares, and relays the check truly.
    True,
    /// It also replaces the lists of each coin by zeros.
    ZeroCoins,
    /// It replaces the lists of the last opening by zeros, which fit each degree and have f g = H.
    ZeroLast,
    /// It gives each helper a last opening of its own, with H bent through this helper's point so that f g = H.
    BentLast,
    /// It sends the true lanes for the check, and beside them false values from which the helpers take roots and
    /// signs with no test.
    Named,
}

/// The last opening for helper j: f, g and the test of degree are true, and H fits with the lanes of f g.
fn bent(geo: &Geometry, lists: &[Vec<u32>], j: usize) -> Vec<u8> {
    let column = |c: usize| Vec::from_iter(lists.iter().map(|list| list[c]));
    let lanes: Vec<Vec<u32>> = (0..32).map(|c| geo.lanes(&column(c))).collect();
    let of = |from: usize, s: usize| F16::at(&Vec::from_iter((0..16).map(|c| lanes[from + c][s])), 0);
    let products: Vec<F16> = (0..geo.k).map(|s| of(0, s).times(of(16, s))).collect();
    let kept: Vec<usize> = (0..geo.h).map(|i| (j + i) % geo.m).collect();
    let nodes: Vec<u32> = (0..geo.k).map(lane).chain(kept.iter().map(|&a| point(a))).collect();
    let (all, mut out) = (Vec::from_iter((0..geo.m).map(point)), lists.to_vec());
    for c in 0..16 {
        let values: Vec<u32> =
            products.iter().map(|p| p.0[c]).chain(kept.iter().map(|&a| lists[a][32 + c])).collect();
        let points = through(&nodes, &values, &all);
        (0..geo.m).for_each(|a| out[a][32 + c] = points[a]);
    }
    opening(&out)
}

fn play(keys: &Keys, way: Way) -> String {
    let public = &keys.public;
    let geo = Geometry::new(public.helpers(), public.corrupt(), public.lanes()).unwrap();
    let send = |lanes: &[u32], changed: &[u32]| {
        if way == Way::Named { message(&[lanes, changed]) } else { message(&[changed]) }
    };
    let lie = |step: Step, round: usize, to: &mut Vec<Vec<u8>>| match step {
        _ if way == Way::Honest => {}
        Step::Run if round == 1 => {
            let squares = lanes_of(&to[0]);
            let mut changed = squares.clone();
            for at in 0..WIDTH * CANDIDATES * geo.k {
                let by = mul(1 << (at / geo.k % WIDTH), inverse(2 * 4096));
                changed[at] = mul(squares[at], mul(by, by));
            }
            to.fill(send(&squares, &changed));
        }
        // The range test of a false candidate gives any verdict, and a non-square lets it pass.
        Step::Run if round == 4 => {
            let products = lanes_of(&to[0]);
            let mut changed = products.clone();
            changed[..CANDIDATES * geo.k].fill(5);
            to.fill(send(&products, &changed));
        }
        Step::Coin(_) if way == Way::ZeroCoins => {
            let count = lists_of(&to[0])[0].len();
            to.fill(opening(&vec![vec![0; count]; geo.m]));
        }
        Step::Final if way == Way::ZeroLast => to.fill(opening(&vec![vec![0; 64]; geo.m])),
        Step::Final if way == Way::BentLast => {
            let lists = lists_of(&to[0]);
            *to = (0..geo.m).map(|j| bent(&geo, &lists, j)).collect();
        }
        _ => {}
    };
    let mut passed = match batch(keys, 1, 1, lie) {
        Ok(passed) => passed,
        Err(refusal) => return refusal,
    };
    let mut signers = keys.signers();
    let named = (&passed.rid, &passed.shown[..]);
    let handed = hand_off(public, &mut passed.senders, &mut signers, named, &[0]).unwrap();
    let Ok(seen) = two_rounds(public, &handed, &mut signers, (0, 0)) else {
        return "the lane is void".into();
    };
    let middle = mul((1 << 23) - 1, inverse(2));
    let low = |v: &u32| of_signed((centre(sub(*v, middle)) + 2048).rem_euclid(4096) - 2048);
    let read: Vec<u32> = seen.psi.iter().map(low).collect();
    key(public.pk(), &from_two(&read, &seen.c_hat, &vec![0; read.len()], &[0; 256]).unwrap()).into()
}

#[test]
fn false_bits_past_the_check() {
    let shapes = [
        ("3 of 5, one lane", Committee::setting_a(5, 3, 1, 1)),
        ("2 of 3, seven helpers, two lanes", Committee::setting_b(3, 2, 7, 2, 2, 2)),
    ];
    for (shape, committee) in shapes {
        let keys = Keys::generate(&committee.unwrap(), "false bits");
        let ways = [
            (Way::Honest, "a true batch", NO_KEY),
            (Way::True, "false squares and a true check", "refused at Final (Check)"),
            (Way::ZeroCoins, "false squares and zeros for each coin", "refused at Coin(0) (Echo)"),
            (Way::ZeroLast, "false squares and zeros for the last opening", "refused at Final (Echo)"),
            (Way::BentLast, "false squares and a last opening for each helper", "refused at Last (Echo)"),
            (Way::Named, "named roots and signs beside true squares", "refused at Run (Malformed)"),
        ];
        for (way, name, expected) in ways {
            report(&format!("{shape}, {name}"), &play(&keys, way), expected);
        }
    }
}
