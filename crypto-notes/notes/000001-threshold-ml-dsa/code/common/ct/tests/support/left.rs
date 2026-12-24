//! What a call leaves on the stack, for tests of calls that run outside the meter. The test reads the stack of its own
//! thread through /proc/self/mem.
use std::hint::black_box;
use std::os::unix::fs::FileExt;

/// Bytes of stack that are read, more than any call uses.
const DEPTH: usize = 2 << 20;
const Q: i64 = 8_380_417;

#[inline(never)]
fn here() -> usize {
    let x = 0u8;
    black_box(&raw const x) as usize
}

/// Calls f below some room, which the read of the stack then takes for its own frames.
#[inline(never)]
fn call(f: &mut dyn FnMut()) {
    let room = [0u8; 2048];
    black_box(&room);
    black_box(f)();
    black_box(&room);
}

#[inline(never)]
fn fill() {
    black_box(&mut [0xa5u8; DEPTH + 4096]);
}

/// Runs of 256 numbers under 1,024 in size, as integers or modulo q, with 32 or more of each sign.
fn short(words: impl Iterator<Item = i64>) -> usize {
    let (mut found, mut run) = (0, [0; 3]);
    for x in words.map(|x| if (x - Q).abs() < 1024 { x - Q } else { x }) {
        run[(x.signum() + 1) as usize] += 1;
        let whole = run.iter().sum::<usize>() == 256;
        found += (x.abs() < 1024 && whole && run[0] >= 32 && run[2] >= 32) as usize;
        if x.abs() >= 1024 || whole {
            run = [0; 3];
        }
    }
    found
}

/// What lies below the first frames after a call.
#[derive(Debug)]
pub struct Left {
    /// Bytes that the call wrote and left other than zero.
    pub bytes: usize,
    /// The depth of the lowest byte that the call wrote, zero or not.
    pub depth: usize,
    /// Short polynomials among them.
    pub short: usize,
}

impl Left {
    /// No short polynomial stays, and in a release build nothing but the frames of the wipe. Debug builds reach deeper
    /// on public values.
    pub fn wiped(&self) -> bool {
        self.depth < DEPTH && self.short == 0 && (cfg!(debug_assertions) || self.bytes < 256)
    }
}

/// Runs f on a thread of its own.
pub fn left(mut f: impl FnMut() + Send) -> Left {
    let read = move || {
        let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
        fill();
        call(&mut f);
        memory.read_exact_at(&mut stack, (here() / 8 * 8 - DEPTH) as u64).unwrap();
        let (below, written) = (&stack[..DEPTH - 4096], |b: &u8| *b != 0 && *b != 0xa5);
        let halves = below.chunks(2).map(|w| i16::from_le_bytes([w[0], w[1]]) as i64);
        let words = below.chunks(4).map(|w| i32::from_le_bytes([w[0], w[1], w[2], w[3]]) as i64);
        Left {
            bytes: below.iter().filter(|b| written(b)).count(),
            depth: below.iter().position(|b| *b != 0xa5).map_or(0, |at| DEPTH - at),
            short: short(halves) + short(words),
        }
    };
    std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(s, read).unwrap().join().unwrap()
    })
}
