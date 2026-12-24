//! A search of this process's memory for secrets. A child process writes down inputs and, masked, the secrets,
//! so that the search itself brings no copy. Blocks that are freed or outgrown stay as they were left.
#![allow(unsafe_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::os::unix::fs::FileExt;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::mpsc;

static KEEP: AtomicBool = AtomicBool::new(false);

/// While KEEP is set, no block is freed. A vector that grows always moves.
struct Keeper;
// SAFETY: each call goes to the system's allocator with the same arguments, or frees nothing.
unsafe impl GlobalAlloc for Keeper {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if !KEEP.load(SeqCst) {
            unsafe { System.dealloc(block, layout) }
        }
    }
}
#[global_allocator]
static KEEPER: Keeper = Keeper;

const MASK: u8 = 0xa5;
const PATH: &str = "ERASURE_FILE";

fn push(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend((bytes.len() as u32).to_le_bytes());
    out.extend(bytes);
}

pub fn words(values: &[u16]) -> Vec<u8> {
    values.iter().flat_map(|v| v.to_le_bytes()).collect()
}

/// Runs a call so deep in the stack that a search does not write over what it leaves.
#[inline(never)]
pub fn deep<T>(call: impl FnOnce() -> T) -> T {
    let room = [0u8; 1 << 16];
    let value = call();
    std::hint::black_box(&room);
    value
}

/// In the child: the case that the parent asks for.
pub fn case() -> bool {
    std::env::var(PATH).unwrap().ends_with("true")
}

/// In the child: writes the inputs and the masked secrets.
pub fn hand_over(inputs: &[Vec<u8>], secrets: Vec<(String, Vec<u8>)>) {
    let mut out = vec![inputs.len() as u8];
    inputs.iter().for_each(|d| push(&mut out, d));
    for (name, bytes) in secrets {
        push(&mut out, name.as_bytes());
        push(&mut out, &bytes.iter().map(|b| b ^ MASK).collect::<Vec<_>>());
    }
    std::fs::write(std::env::var(PATH).unwrap(), out).unwrap();
}

/// The names of the masked strings that writable memory holds in the clear, with the kind of memory.
fn search(masked: &[(String, Vec<u8>)], buffer: &mut [u8], stack: usize) -> Vec<String> {
    let own = buffer.as_ptr() as usize..buffer.as_ptr() as usize + buffer.len();
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    let mem = std::fs::File::open("/proc/self/mem").unwrap();
    let (mut found, mut by_start) = (Vec::new(), vec![Vec::new(); 1 << 16]);
    let start = |bytes: &[u8]| bytes[0] as usize | (bytes[1] as usize) << 8;
    masked.iter().for_each(|entry| by_start[start(&entry.1)].push(entry));
    for line in maps.lines().filter(|l| l.split(' ').nth(1).unwrap().starts_with("rw")) {
        let (from, to) = line.split(' ').next().unwrap().split_once('-').unwrap();
        let (from, to) = (usize::from_str_radix(from, 16).unwrap(), usize::from_str_radix(to, 16).unwrap());
        let kind = if (from..to).contains(&stack) { "stack" } else { "heap" };
        let mut at = from;
        while at < to {
            // The buffer may share a mapping with other memory, so it alone is left out.
            if own.contains(&at) {
                at = own.end;
                continue;
            }
            let end = if at < own.start { to.min(own.start) } else { to };
            let len = (end - at).min(buffer.len());
            if mem.read_exact_at(&mut buffer[..len], at as u64).is_ok() {
                buffer[..len].iter_mut().for_each(|b| *b ^= MASK);
                for i in 0..len - 1 {
                    let hits = by_start[start(&buffer[i..])].iter();
                    let hits = hits.filter(|(_, bytes)| buffer[i..len].starts_with(bytes));
                    found.extend(hits.map(|(name, _)| format!("{name} ({kind})")));
                }
            }
            at += if len == buffer.len() { len - 2048 } else { len };
        }
    }
    buffer.fill(0);
    found.sort();
    found.dedup();
    found
}

/// Runs the ignored test named child in a child process, and then play on its inputs. play calls its second
/// argument twice, while it holds the secrets and once they are erased. The result is what the last search found.
pub fn left(case: bool, play: impl FnOnce(&[Vec<u8>], &dyn Fn(&str))) -> Vec<String> {
    let path = std::env::temp_dir().join(format!("erasure-{}-{case}", std::process::id()));
    let mut child = std::process::Command::new(std::env::current_exe().unwrap());
    assert!(
        child.args(["--exact", "child", "--ignored"]).env(PATH, &path).output().unwrap().status.success()
    );
    let file = std::fs::read(&path).unwrap();
    std::fs::remove_file(&path).unwrap();
    let (mut items, mut at) = (Vec::new(), 1);
    while at < file.len() {
        let len = u32::from_le_bytes(file[at..at + 4].try_into().unwrap()) as usize;
        items.push(file[at + 4..at + 4 + len].to_vec());
        at += 4 + len;
    }
    let rest = items.split_off(file[0] as usize);
    let masked: Vec<_> =
        rest.chunks(2).map(|c| (String::from_utf8(c[0].clone()).unwrap(), c[1].clone())).collect();
    let ((ask, asked), (tell, told)) = (mpsc::channel::<usize>(), mpsc::channel());
    std::thread::spawn(move || {
        let mut buffer = vec![0u8; 1 << 22];
        while let Ok(stack) = asked.recv() {
            tell.send(search(&masked, &mut buffer, stack)).unwrap();
        }
    });
    let found = std::cell::RefCell::new(Vec::new());
    let look = |when: &str| {
        ask.send(&found as *const _ as usize).unwrap();
        found.borrow_mut().push(told.recv().unwrap());
        println!("case {case}, {when}: {:?}", found.borrow().last().unwrap());
    };
    look("control, at the start");
    KEEP.store(true, SeqCst);
    play(&items, &look);
    KEEP.store(false, SeqCst);
    let mut found = found.into_inner();
    assert!(found[0].is_empty() && found[1].len() > 20, "the search sees what is there, and nothing else");
    found.swap_remove(2)
}
