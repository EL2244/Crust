//! Times the kernels on one thread, over the 735,471 seeds of one of 25 holders with f = 8. A line gives a name, the
//! median, the least and the largest of five runs, and the unit. run.sh writes runs.txt.
//! Run: cargo run --release -p nibble-sums --example times
use nibble_sums::{GROUP, Key, Q, Sums, add_bits, pour, xor};
use rustix::time::{ClockId, clock_gettime};
use std::hint::black_box;

const SEEDS: usize = 735_471;

fn now() -> f64 {
    let t = clock_gettime(ClockId::ThreadCPUTime);
    t.tv_sec as f64 + t.tv_nsec as f64 * 1e-9
}

/// Prints seconds for all seeds, or picoseconds for one seed and one of count units.
fn time(name: &str, count: Option<usize>, what: &str, mut run: impl FnMut()) {
    let unit = count.map_or(1.0, |n| 1e12 / (n * SEEDS) as f64);
    let mut once = |_| {
        let start = now();
        run();
        (now() - start) * unit
    };
    let mut all: Vec<f64> = (0..5).map(&mut once).collect();
    all.sort_by(f64::total_cmp);
    println!("{name:16} {:8.3} {:8.3} {:8.3}  {what}", all[2], all[0], all[4]);
}

fn bytes(key: u8, len: usize) -> Vec<u8> {
    let mut out = vec![0; len.next_multiple_of(16)];
    pour(&[key; 32], out.len(), |at, bytes| out[at..][..bytes.len()].copy_from_slice(bytes));
    out
}

fn main() {
    let keys: Vec<Key> = bytes(1, 32 * SEEDS).as_chunks().0.to_vec();
    let words = |key, count: usize| {
        bytes(key, 4 * count).as_chunks().0.iter().map(|w| u32::from_le_bytes(*w)).collect()
    };
    let (weights, any): (Vec<u32>, Vec<u32>) = (words(2, 9 * SEEDS), words(3, SEEDS));
    let over_q: Vec<u32> = any.iter().map(|x| x % Q).collect();
    let values = |count, slots, residues| {
        let mut sums = Sums::new(count, slots, residues);
        for at in (0..SEEDS).step_by(GROUP) {
            sums.add(&keys[at..SEEDS.min(at + GROUP)], &weights[at * slots..], &over_q[at..]);
        }
        black_box(sums);
    };
    // The blinds over GF(2^256) go to one sum for each slot and weight in GF(256).
    let buckets = |slots: usize| {
        let (mut sums, mut raw) = (vec![[0u64; 100]; 256 * slots], [0u8; 800]);
        for (i, key) in keys.iter().enumerate() {
            pour(key, 800, |at, bytes| raw[at..][..bytes.len()].copy_from_slice(bytes));
            for s in 0..slots {
                xor(&mut sums[256 * s + weights[9 * i + s] as usize % 256], &raw);
            }
        }
        black_box(sums);
    };
    time("bit", Some(8 * 30720), "ps for a bit and a seed, in runs of 30,720 bytes", || {
        let mut room = vec![0u64; 30720 / 8 + 8];
        let first = room.as_ptr().align_offset(64);
        keys.iter().for_each(|key| add_bits(&mut room[first..][..30720 / 8], key));
        black_box(room);
    });
    let what = "ps for a value modulo 16 and a seed, in runs of 8,192 values";
    time("value", Some(8192), what, || values(8192, 1, false));
    time("dither", Some(8192), "the same with a second sum modulo q", || values(8192, 1, true));
    for slots in [1, 9] {
        time(&format!("field-blinds-{slots}"), None, "s for 25 blinds over GF(2^256)", || buckets(slots));
        time(&format!("ring-blinds-{slots}"), None, "s for 25 blinds over GR(16, 256)", || {
            values(6400, slots, false)
        });
    }
}
