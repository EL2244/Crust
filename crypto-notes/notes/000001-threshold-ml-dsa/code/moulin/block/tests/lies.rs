//! Each lie in a block ends the session, beside a twin that passes. It ends at each party that is shown the lie, but for
//! one case, which an honest coordinator stops first. A lie on a sum is added to the second party's share, or written
//! into the replies to all parties, so that all see the same false sum.
mod common;

use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::LazyLock;

use common::block;
use common::unaided::lies::{MOD_P, add, bytes, replace, watch};
use common::unaided::{Ended, Group, keygen, lucky};
use harness::seed::Seeds;
use harness::{Hop, Meter};
use moulin_block::suite::Ten;
use moulin_block::{BLOCKS, Tables};
use moulin_core::field::{Fp, P};
use moulin_core::hash::watch::{Call, calls};
use moulin_core::pack::read_values;
use moulin_mpc::labels::COMMIT;
use moulin_unaided::engine::Plain;
use moulin_unaided::engine::long::{Lattice, Serves};
use moulin_unaided::{Abort, Crs};

const SEEDS: Seeds = Seeds::Fixed("lies 1");

/// One key of 2 of 3 with its tables serves all tests.
static KEYED: LazyLock<(Tables<Ten>, Group)> = LazyLock::new(|| {
    let mut crs = Crs::new();
    let group = lucky(|n| keygen::<Plain>(&mut Meter::new(3), &mut crs, (2, 3), BLOCKS, SEEDS, n)).unwrap();
    let mut tables = Tables::new(crs);
    tables.prepare(&group.committee, &group.key, &[1, 2, 3]).unwrap();
    (tables, group)
});

/// How a small block at three signers ends under a lie. Step r carries the reply to round r - 1 and the messages of
/// round r.
fn ends<E: Serves + Send>(lie: impl Fn(Hop, &mut Vec<u8>) + 'static) -> Option<Ended> {
    let (mut meter, (tables, group)) = (Meter::new(3), &*KEYED);
    watch(&mut meter, lie);
    block::<E, Ten>(&mut meter, tables, group, &[1, 2, 3], SEEDS, 0).err()
}

/// Adds an error to value number index of the second party's message in this round.
fn moved_by(round: usize, index: usize, error: u64) -> impl Fn(Hop, &mut Vec<u8>) {
    move |hop, message| {
        if hop.from_party && hop.party == 1 && hop.step == round {
            add(message, 0, MOD_P, index, error);
        }
    }
}

fn moved(round: usize, index: usize) -> impl Fn(Hop, &mut Vec<u8>) {
    moved_by(round, index, 1)
}

/// In round 4 the ties of rows' keys, of the key's masks and of the copies come before those of the lines' sums. In
/// round 5 the ties of the masks' MACs come before those of the mixed values.
const COPIES: usize = 8_835 + 3_315 * 10 + 2 * 2_946;
const SUMS: usize = COPIES + 28_160;
const MIXED: usize = 2_946;

#[test]
fn a_false_tie_of_a_copy_a_sum_or_a_mixed_value_fails_the_final_check() {
    assert_eq!(ends::<Plain>(|_, _| ()), None);
    let last = SUMS + 2 * 28_164 - 1;
    for (round, index) in
        [(4, COPIES), (4, SUMS - 1), (4, SUMS), (4, SUMS + 1), (4, last), (5, MIXED), (5, 31_105)]
    {
        assert_eq!(
            ends::<Plain>(moved(round, index)),
            Some(Ended::all(3, Abort::Openings)),
            "{round} {index}"
        );
    }
    (6..10)
        .for_each(|round| assert_eq!(ends::<Plain>(moved(round, 7)), Some(Ended::all(3, Abort::Openings))));
}

#[test]
fn the_lattice_engine_refuses_a_false_sum_and_a_false_mixed_value() {
    assert_eq!(ends::<Lattice>(|_, _| ()), None);
    for (round, index) in [(4, SUMS + 1), (5, MIXED + 9)] {
        assert_eq!(ends::<Lattice>(moved(round, index)), Some(Ended::all(3, Abort::Openings)));
    }
}

/// A signer's message of round 3 ends with its three projections, which take 3,616 bytes.
#[test]
fn the_lattice_engine_refuses_long_projections() {
    let long = ends::<Lattice>(|hop, message| {
        if hop.from_party && hop.party == 1 && hop.step == 3 {
            let at = message.len() - 3_616;
            message[at..].fill(0xff);
        }
    });
    assert_eq!(long, Some(Ended::all(3, Abort::Projection)));
}

/// The bits that round 10 opens in the honest run, two for each attempt: whether a candidate lies below P.
fn range_bits() -> Vec<u64> {
    let bits = Rc::new(RefCell::new(Vec::new()));
    let kept = bits.clone();
    let end = ends::<Plain>(move |hop, message| {
        if !hop.from_party && hop.step == 11 {
            *kept.borrow_mut() = read_values::<Fp>(message).iter().map(|x| x.value()).collect();
        }
    });
    assert!(end.is_none() && bits.borrow().len() == 20 && bits.borrow().iter().all(|&bit| bit < 2));
    bits.take()
}

#[test]
fn a_range_value_that_is_no_bit_is_refused_at_once_and_a_false_bit_in_the_final_check() {
    let told = |index: usize, value: u64| {
        ends::<Plain>(move |hop, message| {
            if !hop.from_party && hop.step == 11 {
                replace(message, 0, 44, index, |_| value);
            }
        })
    };
    let bits = range_bits();
    assert_eq!(told(0, bits[0]), None);
    for (index, value) in [(0, 2), (1, P - 1), (19, 2)] {
        assert_eq!(told(index, value), Some(Ended::all(3, Abort::OpenedValue)));
    }
    // A candidate below P is shown as out of range, and one above as in range.
    for bit in [1, 0] {
        let index = bits.iter().position(|&opened| opened == bit).expect("both bits open");
        let turned = moved_by(10, index, if bit == 1 { P - 1 } else { 1 });
        assert_eq!(ends::<Plain>(turned), Some(Ended::all(3, Abort::Openings)));
    }
}

/// Round 11 opens the tie of E + r for each live attempt, and then those of the 120 indicators of each.
#[test]
fn a_false_tie_of_the_noise_or_of_a_cell_fails_the_final_check() {
    let live = range_bits().chunks(2).filter(|bits| bits.contains(&1)).count();
    for index in [0, live - 1, live, 121 * live - 1] {
        assert_eq!(ends::<Plain>(moved(11, index)), Some(Ended::all(3, Abort::Openings)), "{index}");
    }
}

/// The reply to round 3 begins with the opened squares on the plain engine, after the listed bytes of no field.
fn squares(by: u64) -> impl Fn(Hop, &mut Vec<u8>) {
    move |hop, message| {
        if !hop.from_party && hop.step == 4 {
            replace(message, 0, 44, 100, |x| (Fp::reduce(x) * Fp::reduce(by)).value());
        }
    }
}

#[test]
fn a_false_square_is_refused_at_once_or_in_the_final_check() {
    assert_eq!(ends::<Plain>(squares(1)), None);
    // 7 is no square mod P, and 4 is one.
    assert!(Fp::reduce(7).pow((P - 1) / 2) == -Fp::ONE);
    assert_eq!(ends::<Plain>(squares(7)), Some(Ended::all(3, Abort::OpenedValue)));
    assert_eq!(ends::<Plain>(squares(0)), Some(Ended::all(3, Abort::OpenedValue)));
    assert_eq!(ends::<Plain>(squares(4)), Some(Ended::all(3, Abort::Openings)));
}

/// The reply to round 2 begins with the three openings of toss 1, and that to round 1 with the commitments.
#[test]
fn a_false_or_split_coin_ends_the_session_before_any_sign_is_read() {
    let piece =
        ends::<Plain>(|hop, message| message[0] ^= (hop.from_party && hop.party == 1 && hop.step == 2) as u8);
    assert_eq!(piece, Some(Ended::Coordinator(Abort::Opening)));
    let shown = ends::<Plain>(|hop, message| {
        if !hop.from_party && hop.party == 0 && hop.step == 3 {
            message[64] ^= 1;
        }
    });
    assert_eq!(shown, Some(Ended::Parties(vec![(0, Abort::Echo)])));
    let split = ends::<Plain>(|hop, message| {
        if !hop.from_party && hop.party == 0 && hop.step == 2 {
            message[384] ^= 1;
        }
    });
    assert_eq!(split, Some(Ended::all(3, Abort::Echo)));
}

/// The second party commits to toss 1 in a way that its opening does not meet, with true tags, and the coordinator
/// passes the opening on. The hash plays both: it gives another answer at the commitment and at the coordinator's test.
#[test]
fn each_party_tests_the_openings_of_the_coin_itself() {
    let (tables, group) = &*KEYED;
    let end = |turned: usize| {
        let (count, mut meter) = (Cell::new(0), Meter::new(3).with_threaded_parties());
        let other = move |call: &Call| {
            let own = call.label == COMMIT && call.parts[1] == [2, 0] && call.parts[2] == b"toss-1";
            count.set(count.get() + own as usize);
            own && count.get() <= turned
        };
        calls(other, || block::<Plain, Ten>(&mut meter, tables, group, &[1, 2, 3], SEEDS, 0).err()).0
    };
    assert_eq!(end(2), Some(Ended::all(3, Abort::Opening)));
    assert_eq!(end(1), Some(Ended::Coordinator(Abort::Opening)));
    assert_eq!([end(0), end(usize::MAX)], [None, None]);
}

#[test]
fn a_false_key_in_the_loading_fails_the_check_of_its_macs() {
    let key = ends::<Plain>(|hop, message| {
        let loading = (1..11).any(|live| message.len() == bytes(5_895 + 768 * live));
        if loading && hop.from_party && hop.party == 1 {
            add(message, 0, MOD_P, 7, 1);
        }
    });
    assert_eq!(key, Some(Ended::all(3, Abort::MacCheck)));
}
