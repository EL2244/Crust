//! What the dead stack holds after a draw, read through /proc/self/mem.
#![cfg(target_os = "linux")]
use gauss::Block;
use gauss::Planes;
use gauss::Shape;
use harness::seed::fixed;
use std::hint::black_box;
use std::io::{Read, Seek, SeekFrom};

const DEPTH: usize = 1 << 19;

/// Runs the step below a gap, which the later read of the stack may overwrite.
#[inline(never)]
fn below(step: &mut dyn FnMut()) {
    black_box(&mut [0u8; 16384]);
    step();
}
/// Reads the dead stack after a step that runs on a cleared stack.
#[inline(never)]
fn after(step: &mut dyn FnMut(), dump: &mut [u8]) {
    let mut file = std::fs::File::open("/proc/self/mem").unwrap();
    let here = std::ptr::from_ref(&file) as u64 & !7;
    file.seek(SeekFrom::Start(here - 8192 - DEPTH as u64)).unwrap();
    drop(mldsa::wipe::StackWipe::<{ DEPTH + 65536 }>);
    below(step);
    file.read_exact(dump).unwrap();
}
/// Copies an input in a call of its own, so that the loop keeps no address of it in a register that the step saves.
#[inline(never)]
fn load<T: Copy>(input: &mut [T], inputs: &[Vec<T>], k: usize) {
    input.copy_from_slice(&inputs[k]);
}
/// The number of words of the dead stack that differ between runs of the step on the last two of three inputs. Each
/// run uses the same buffers, so that no address differs, and words below 256 are left out, since the loop counts.
fn differing<T: Copy>(inputs: &[Vec<T>], mut step: impl FnMut(&[T])) -> usize {
    let (mut input, mut dump, mut last) = (inputs[0].clone(), vec![0; DEPTH], vec![0; DEPTH]);
    for k in 0..inputs.len() {
        last.copy_from_slice(&dump);
        load(&mut input, inputs, black_box(k));
        after(&mut || step(&input), &mut dump);
    }
    dump.chunks(8)
        .zip(last.chunks(8))
        .filter(|(a, b)| a != b && (a[1..] != [0; 7] || b[1..] != [0; 7]))
        .count()
}
fn inputs(count: usize) -> Vec<Vec<Block>> {
    (0..3).map(|d| (0..count as u64).map(|b| fixed::<136>("gauss/wipe", d * 1000 + b)).collect()).collect()
}
fn roomy(work: fn()) {
    std::thread::Builder::new().stack_size(8 << 20).spawn(work).unwrap().join().unwrap();
}

#[test]
fn a_draw_leaves_nothing_of_its_input_on_the_stack() {
    roomy(|| {
        let shape = Shape::new((32 * 225_500_000, 1), (225_500_000, 1), 5, 6);
        let (mut one, mut two) = (vec![[0; 256]; 5], vec![[0; 256]; 6]);
        let n = differing(&inputs(shape.blocks()), |b| assert!(shape.sample(b, &mut one, &mut two)));
        assert_eq!(n, 0);
    });
}

#[test]
fn a_draw_from_planes_leaves_nothing_either() {
    roomy(|| {
        let planes = Planes::new((225_500_000, 1), 5);
        let words = |b: &Vec<Block>| -> Vec<u64> {
            b.as_flattened().chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect()
        };
        let all: Vec<_> = inputs(planes.words().div_ceil(17)).iter().map(words).collect();
        let mut out = vec![[0; 256]; 5];
        assert_eq!(differing(&all, |w| assert!(planes.sample(w, &mut out))), 0);
    });
}

#[test]
fn the_test_sees_a_secret_that_stays() {
    roomy(|| assert!(differing(&inputs(1), |b| _ = black_box(&mut { b[0] })) >= 17));
}
