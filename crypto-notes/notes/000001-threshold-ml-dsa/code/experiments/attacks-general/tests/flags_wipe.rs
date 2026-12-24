//! A wipe that ends too high, in the dealer of Glaze (crate glaze) at 8 of 8.
//! The call assemble tests all members under flags, sums their shares and tests the image of the sum. It then overwrites
//! 576 KiB of stack. In the variant it overwrites 256 KiB, which is less than the frames of the call take.
//! A dealer hands in one share with one value off by 1, and the call refuses. The reader then reads the dead stack, and
//! takes the longest run of words that are small modulo q. This read lies outside the model, where wiping is a best effort.
//! The judge compares the run with the true key, and the gain is a part of it. What stays depends on the compiler and the profile.
use attacks_general::report;
use glaze::dealer::{Member, assemble, deal};
use glaze::fips::Public;
use glaze::params::{Q, row};
use glaze::session::Key;
use glaze_proof::Params;
use std::hint::black_box;
use std::os::unix::fs::FileExt;

const DEPTH: usize = 1 << 20;

#[inline(never)]
fn clean() {
    black_box(&mut [0u8; DEPTH]);
}

#[inline(never)]
fn passes(public: Public, members: Vec<Member>) -> bool {
    assemble(row(8, 8).unwrap(), Params::level192(), public, None, members).is_ok()
}

/// The longest run of 32-bit words within 64 of 0 or below q, of which a quarter or more lie near q.
fn small_run(stack: &[u8]) -> Vec<i64> {
    let words: Vec<i64> = stack.as_chunks().0.iter().map(|w| u32::from_le_bytes(*w).into()).collect();
    let runs = words.split(|w| (64..Q - 64).contains(w) || *w >= Q);
    let signed = runs.filter(|run| 4 * run.iter().filter(|&&w| w >= 64).count() >= run.len());
    signed.max_by_key(|run| run.len()).unwrap_or(&[]).to_vec()
}

/// The most values of one polynomial of the key that the run holds in order, in eights, and this polynomial.
fn matched(run: &[i64], keys: &[Key]) -> (usize, usize) {
    let mut best = (0, 0);
    for j in 0..11 {
        let p: Vec<i64> =
            (0..256).map(|i| keys.iter().map(|k| k.share[j][i]).sum::<i64>().rem_euclid(Q)).collect();
        for shift in -(run.len() as isize)..256 {
            let at = |i: usize| run.get(usize::try_from(i as isize - shift).ok()?);
            let chunks = p.chunks(8).enumerate();
            let equal = chunks.filter(|(c, v)| (0..8).all(|i| at(8 * c + i) == Some(&v[i]))).count();
            best = best.max((8 * equal, j));
        }
    }
    best
}

#[test]
fn a_refused_deal_leaves_values_of_the_key() {
    let play = || {
        let (group, keys) = (0..8).find_map(|s| deal(8, 8, Params::level192(), &[s; 32]).ok()).unwrap();
        let memory = std::fs::File::open("/proc/self/mem").unwrap();
        let mut stack = vec![0; DEPTH];
        for wrong in [false, true] {
            let member = |k: &Key| Member {
                id: k.id,
                share: k.share.clone(),
                rest: k.tested.rest.x.clone(),
                scale: k.scale,
                pairs: k.pairs.clone(),
            };
            let mut members: Vec<Member> = keys.iter().map(member).collect();
            members[0].share[0][0] += i64::from(wrong);
            let p = group.public();
            let t1: Vec<[i64; 256]> = p.t1.iter().map(|r| r.map(i64::from)).collect();
            let public = Public::from_parts(p.format, p.rho, &t1, &p.t0);
            clean();
            assert_eq!(passes(public, members), !wrong);
            let here = 0u64;
            memory.read_exact_at(&mut stack, black_box(&raw const here) as u64 - DEPTH as u64).unwrap();
            let (count, j) = matched(&small_run(&stack), &keys);
            let part = if j < 5 { format!("s1[{j}]") } else { format!("s2[{}]", j - 5) };
            let found = if count > 0 {
                format!("{count} of 256 values of {part}")
            } else {
                "no run of the key".into()
            };
            let name = if wrong { "a refused deal" } else { "a deal that passes" };
            report(&format!("Glaze, dead stack after {name}"), count > 0, false, &found);
        }
    };
    std::thread::Builder::new().stack_size(16 << 20).spawn(play).unwrap().join().unwrap()
}
