//! Tests of the tables after the slot rounds over F: they ignore stale places, and they come out reduced.
//! The messages of the rounds are not compared, so no read of the factors' transforms shows here.
use super::*;

/// The segment for tr needs a power of X that F has only in the builds with the registered form.
const NIBBLES: bool = !cfg!(feature = "gf128");
type Tables = (Vec<[Vec<F>; 2]>, Vec<Vec<F>>);
/// Binds three slot bits on random keys and slots, with `stale` written where no round may read.
fn tables(form: Form, nibbles: bool, stale: u32, seed: u64) -> Tables {
    let mut state = seed;
    let mut draw = || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((state >> 33) % Q as u64) as u32
    };
    let (mut keys, mut slots) = (Buf::<Rows>::pooled(5), Buf::<Slot>::pooled(7));
    for row in keys.as_flattened_mut() {
        row.fill_with(&mut draw)
    }
    for p in slots.as_flattened_mut().as_flattened_mut() {
        p.fill_with(&mut draw)
    }
    for slot in slots.iter_mut() {
        (slot[0][FACTORS], slot[2][FACTORS]) = ([stale; N], [stale; N])
    }
    if !nibbles {
        slots.iter_mut().for_each(|slot| slot[1][K] = [stale; N]);
        keys.iter_mut().for_each(|key| key[ROWS - 1] = [stale; N])
    }
    let mut point = |len: usize| -> Vec<F> { (0..len).map(|_| F(from_fn(|_| draw()))).collect() };
    let (batch, transform, xs) = (point(3), point(8), point(3));
    let inputs = Inputs { form, nibbles, keys, slots };
    let mut rounds = SlotRounds::new(inputs, batch, &transform);
    xs.iter().rev().for_each(|x| rounds.bind(*x));
    rounds.tables(&xs)
}
#[test]
fn stale_places_are_not_read() {
    for (form, nibbles) in [(Form::Whole, false), (Form::Half, false), (Form::Whole, NIBBLES)] {
        let clean = tables(form, nibbles, 0, 1);
        assert!(clean == tables(form, nibbles, 77, 1));
        assert!(clean != tables(form, nibbles, 0, 2))
    }
}
#[test]
fn the_tables_are_reduced() {
    for seed in 0..24 {
        let (pairs, keys) = tables(Form::Whole, NIBBLES, 0, seed);
        let all = pairs.iter().flatten().chain(&keys).flatten();
        assert!(all.flat_map(|x| x.0).all(|x| x < Q))
    }
}
