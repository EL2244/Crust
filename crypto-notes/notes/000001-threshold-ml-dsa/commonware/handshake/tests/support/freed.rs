//! A search of the heap, with its freed blocks, through /proc/self/mem.
use std::{fs::File, hint::black_box, io::Read as _, os::unix::fs::FileExt as _, sync::Mutex};

/// The last twelve bytes of a secret with each bit turned, so that the test keeps no copy. The allocator writes into
/// the first bytes of a freed block.
pub fn turned(secret: &[u8]) -> [u8; 12] {
    secret.last_chunk::<12>().unwrap().map(|byte| !byte)
}

/// Whether these bytes stand in writable memory, outside the stack of this thread, once f has run. The search takes
/// its own blocks first, so that it does not write over those that f frees. One search runs at a time, since each
/// copies what the others seek.
pub fn stays(sought: [u8; 12], f: impl FnOnce()) -> bool {
    static ALONE: Mutex<()> = Mutex::new(());
    let _alone = ALONE.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    let (mut maps, mut buffer) = (String::with_capacity(1 << 20), vec![0; 1 << 20]);
    let (mut list, memory) = (File::open("/proc/self/maps").unwrap(), File::open("/proc/self/mem").unwrap());
    f();
    list.read_to_string(&mut maps).unwrap();
    let (stack, own) = (&raw const sought as usize, buffer.as_ptr() as usize);
    let mut found = false;
    for line in maps.lines().filter(|line| line.split(' ').nth(1) == Some("rw-p")) {
        let (from, to) = line.split(' ').next().unwrap().split_once('-').unwrap();
        let (mut at, to) = (usize::from_str_radix(from, 16).unwrap(), usize::from_str_radix(to, 16).unwrap());
        while at < to && !(at..to).contains(&stack) {
            if (own..own + buffer.len()).contains(&at) {
                at = own + buffer.len();
                continue;
            }
            let len = buffer.len().min(if at < own { to.min(own) } else { to } - at);
            // Another thread may have given the memory back since the list was read.
            if memory.read_exact_at(&mut buffer[..len], at as u64).is_ok() {
                let is = |bytes: &[u8]| bytes.iter().zip(sought).all(|(byte, bits)| !*byte == bits);
                found |= buffer[..len].windows(12).any(is);
            }
            at += if len == buffer.len() { len - 11 } else { len };
        }
    }
    buffer.fill(0);
    black_box(&buffer);
    found
}

/// The control: a copy in a freed block is seen.
#[test]
fn a_freed_copy_is_seen() {
    static SECRET: [u8; 32] = *b"these bytes stand for the secret";
    assert!(!stays(turned(&SECRET), || ()));
    assert!(stays(turned(&SECRET), || drop(black_box(SECRET.to_vec()))));
}
