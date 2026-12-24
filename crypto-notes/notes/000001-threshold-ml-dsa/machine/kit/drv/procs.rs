//! Driver for printed Rust through src/procs.rs: the lines of procs.c. A panic prints as fault.
//! Build: rustc [-O] --edition 2021 --crate-type lib --crate-name prog --cfg 'feature="procs"' GEN/rust/src/lib.rs -o libprog.rlib
//!        rustc [-O] --edition 2021 procs.rs --extern prog=libprog.rlib
use prog::{Io, Work};
use std::io::{BufRead, Write};
fn hex(p: &[u8]) -> String { if p.is_empty() { "-".into() } else { p.iter().map(|b| format!("{b:02x}")).collect() } }
struct Out;
impl Io for Out {
    fn commit(&mut self, p: &mut [u8], s: &[u8]) -> bool { println!("commit {} {}", hex(p), hex(s)); true }
    fn reply(&mut self, p: &[u8], s: &[u8]) { println!("reply {} {}", hex(p), hex(s)); }
    fn reveal(&mut self, p: &mut [u8]) { println!("reveal {}{}", hex(p), if p.len() == 1 { "00000000000000" } else { "" }); }
    fn reveal32(&mut self, p: &mut [u32]) {
        let k = if p.len() == 1 { 8 } else if p.iter().all(|x| *x < 256) { 1 } else { 4 };
        println!("reveal {}", hex(&p.iter().flat_map(|x| u64::from(*x).to_le_bytes()[..k].to_vec()).collect::<Vec<u8>>()));
    }
}
fn serve() {
    let mut work = Box::new(Work::new());
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split_whitespace().collect();
        let ok = f.len() >= 2 && (f[0] == "call" || f[0] == "proc");
        let run = || if ok { prog::procs::call(f[0] == "call", f[1], &mut Out, &mut work, &f[2..]) } else { None };
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)) {
            Err(_) => println!("fault"),
            Ok(None) => println!("bad"),
            Ok(Some((r, outs))) => if f[0] == "proc" { println!("out {r:x}{}", outs.iter().map(|a| format!(" {}", hex(a))).collect::<String>()); },
        }
        println!("end");
        std::io::stdout().flush().unwrap();
    }
}
fn main() { std::thread::Builder::new().stack_size(64 << 20).spawn(serve).unwrap().join().unwrap(); }
