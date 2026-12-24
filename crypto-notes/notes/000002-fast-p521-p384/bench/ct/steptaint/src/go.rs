//! steptaint --go CTGO LIB CURVE OP TABLE        (started by gostep.py)
//! For a linked Go program: runs it under ptrace to its first mark, copies its memory and registers into this process at the
//! same addresses, and steps from there to the last mark, once for each record of the table.
use super::*;

const POOL: u64 = 1 << 36;
struct Page { t: [u8; 4096], old: Option<Box<[u8; 4096]>> }
#[derive(Default)]
pub struct Process {
    mem: HashMap<u64, Box<Page>>, live: bool, // live: pages are put back after a run
    text: (u64, u64), between: u64, end: u64, publics: Vec<(u64, usize, usize)>, // function, registers with address and length of what it may read as public
    disclosed: bool, from: usize, stacks: Vec<(u64, u64)>, mapped: Vec<(u64, u64)>,
    signals: [u64; 3], // what sigaltstack answers
    pool: u64, used: u64, // mappings without an address come from a reserved range, so that every run gets the same ones
}
impl Process {
    pub fn load(&self, at: u64, n: usize) -> u64 {
        if (at & 4095) as usize + n > 4096 { return (0..n as u64).map(|i| self.load(at + i, 1) << i).fold(0, |a, b| a | b) }
        self.mem.get(&(at >> 12)).map_or(0, |p| (0..n).map(|i| (p.t[(at & 4095) as usize + i] as u64) << i).fold(0, |a, b| a | b))
    }
    pub fn store(&mut self, at: u64, n: usize, t: u64) {
        if (at & 4095) as usize + n > 4096 { for i in 0..n as u64 { self.store(at + i, 1, t >> i) } return }
        let live = self.live;
        let p = self.mem.entry(at >> 12).or_insert_with(|| Box::new(Page { t: [0; 4096], old: live.then(|| Box::new(unsafe { *((at & !4095) as *const [u8; 4096]) })) }));
        for i in 0..n { p.t[(at & 4095) as usize + i] = (t >> i & 1) as u8 }
    }
}

impl State {
    fn p(&mut self) -> &mut Process { self.go.as_mut().unwrap() }
    /// Steps to the last mark and gives its argument; None if an instruction is unknown.
    unsafe fn to_end(&mut self) -> Option<i64> {
        let (cpu, mut factory, mut last) = (&mut *&raw mut CPU, InstructionInfoFactory::new(), self.rip);
        (self.mark, self.counted) = Default::default();
        while self.rip != self.p().end {
            let (hash, rip, steps) = (self.public(), self.rip, self.steps);
            assert!(rip >= self.p().text.0 && rip < self.p().text.1, "outside the text: {rip:x}");
            if rip == self.p().between { self.p().from = steps; self.found.retain(|k, _| k.0 != PLAIN && k.0 != LOADED || self.run > 0) }
            for (_, p, n) in self.p().publics.clone().into_iter().filter(|p| p.0 == rip) {
                assert!(self.gpr[p] | self.gpr[n] == 0);
                for j in 0..self.g[n] { if self.load(self.g[p] + j, 1) != 0 { self.p().disclosed = true; self.report("disclosed", j == 0); self.store(self.g[p] + j, 1, 0) } }
            }
            if self.p().disclosed {} else if self.run == 0 { self.trace.push(hash) }
            else if self.trace.get(steps) != Some(&hash) && self.found.contains_key(&("branch", last)) { self.p().disclosed = true } // it went the other way
            else if self.trace.get(steps) != Some(&hash) && !self.failed() { self.found.insert(("taint lost", last), 1); }
            let (i, sp) = (self.fetch().0, self.g[4]);
            if i.mnemonic() == M::Call && !self.p().stacks.last().is_some_and(|s| s.0 <= sp && sp < s.1) {
                let g = *((self.fs - 8) as *const *const u64); // the goroutine, which begins with the bounds of its stack
                if *g <= sp && sp < *g.add(1) { let s = (*g, *g.add(1)); self.p().stacks.retain(|x| *x != s); self.p().stacks.push(s) }
            }
            if i.mnemonic() == M::Syscall {
                let (g, t) = (&mut cpu.g, self.gpr);
                self.report("system call", t[0] | t[7] | t[6] | t[2] | t[10] | t[8] | t[9] != 0);
                g[0] = match g[0] as i64 {
                    libc::SYS_futex if g[6] & 127 == 1 => 0, libc::SYS_rt_sigprocmask | libc::SYS_madvise | libc::SYS_prctl => 0, libc::SYS_gettid => 1,
                    libc::SYS_sigaltstack if g[7] == 0 => { self.store(g[6], 24, 0); *(g[6] as *mut [u64; 3]) = self.p().signals; 0 }
                    libc::SYS_mmap => {
                        let (s, mut at, mut flags) = (self.p(), g[7], g[10]);
                        if at == 0 { (at, flags) = (s.pool + s.used, flags | libc::MAP_FIXED as u64); s.used += g[6].next_multiple_of(4096); assert!(s.used <= POOL) }
                        let p = libc::syscall(libc::SYS_mmap, at, g[6], g[2], flags, g[8], g[9]) as u64;
                        if p.wrapping_sub(s.pool) >= POOL { s.mapped.push((p, g[6])) }
                        p
                    }
                    n => panic!("system call {n} at {rip:x}"),
                };
                (g[1], g[11], self.gpr[0], self.gpr[1], self.gpr[11], self.rip, self.steps) = (0, 0, 0, 0, 0, i.next_ip(), steps + 1);
                continue
            }
            last = rip;
            if !self.advance(&mut factory) { return None }
        }
        self.public();
        Some(*((self.g[4] + 8) as *const i64))
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Area { input: u64, in_len: u64, mask: u64, work: u64, work_len: u64, out: u64, out_len: u64, want: u64, signals: [u64; 3] } // as in ../../go/ctgo/step.go

pub unsafe fn main(args: &[String]) {
    let hex = |s: &str| u64::from_str_radix(s, 16).unwrap();
    let env = |n: &str| std::env::var(n).unwrap_or_default();
    let table = std::fs::read(&args[5]).unwrap();
    let size = u32::from_le_bytes(table[4..8].try_into().unwrap()) as usize;
    // the subject, to its first mark
    let c: Vec<CString> = [&args[1], "-step", &args[2], &args[3], &args[4], &args[5]].iter().map(|s| CString::new(*s).unwrap()).collect();
    let mut argv: Vec<_> = c.iter().map(|s| s.as_ptr()).collect(); argv.push(std::ptr::null());
    std::env::set_var("GOSTEP", "1");
    let pid = libc::fork();
    if pid == 0 { libc::ptrace(libc::PTRACE_TRACEME, 0, 0, 0); libc::execv(argv[0], argv.as_ptr()); libc::_exit(99) }
    let mut st = 0;
    libc::waitpid(pid, &mut st, 0);
    libc::ptrace(libc::PTRACE_SETOPTIONS, pid, 0, libc::PTRACE_O_TRACECLONE | libc::PTRACE_O_EXITKILL);
    libc::ptrace(libc::PTRACE_CONT, pid, 0, 0);
    let tid = loop {
        let t = libc::waitpid(-1, &mut st, libc::__WALL);
        assert!(t > 0 && (libc::WIFSTOPPED(st) || t != pid), "the subject ended, {st:x}");
        if !libc::WIFSTOPPED(st) { continue }
        let sig = libc::WSTOPSIG(st);
        if sig == libc::SIGTRAP && st >> 16 == 0 { break t }
        libc::ptrace(libc::PTRACE_CONT, t, 0, if sig == libc::SIGTRAP || sig == libc::SIGSTOP { 0 } else { sig });
    };
    for t in std::fs::read_dir(format!("/proc/{pid}/task")).unwrap() { // before sysmon asks the goroutine to yield
        let t: i32 = t.unwrap().file_name().to_str().unwrap().parse().unwrap();
        if t != tid { libc::syscall(libc::SYS_tgkill, pid, t, libc::SIGSTOP); }
    }
    std::thread::sleep(std::time::Duration::from_millis(20));
    let mut r: libc::user_regs_struct = std::mem::zeroed();
    libc::ptrace(libc::PTRACE_GETREGS, tid, 0, &mut r);
    let mut x = vec![0u8; 16384];
    let mut io = libc::iovec { iov_base: x.as_mut_ptr() as _, iov_len: x.len() };
    assert!(libc::ptrace(libc::PTRACE_GETREGSET, tid, 0x202, &mut io) == 0);
    x[512] &= 0xe7; x[513..576].fill(0);
    if !env("GOSTEP_MXCSR").is_empty() { let m = hex(&env("GOSTEP_MXCSR")); x[24] = m as u8; x[25] = (m >> 8) as u8; x[512] |= 2 }
    let mut text = (0, 0);
    let memory = std::fs::File::open(format!("/proc/{pid}/mem")).unwrap();
    for line in std::fs::read_to_string(format!("/proc/{pid}/maps")).unwrap().lines() {
        let f: Vec<&str> = line.split_whitespace().collect();
        let (a, b) = f[0].split_once('-').map(|(a, b)| (hex(a), hex(b))).unwrap();
        if !f[1].starts_with('r') || f.get(5).is_some_and(|n| n.starts_with("[v")) { continue }
        if f[1].contains('x') { text = (a, b) }
        let p = libc::mmap(a as _, (b - a) as usize, 3, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_FIXED_NOREPLACE | libc::MAP_NORESERVE, -1, 0);
        if p as u64 != a { libc::kill(pid, 9); std::process::exit(75) } // the two processes collide: try again
        let mut page = [0u8; 65536];
        for at in (a..b).step_by(65536) {
            let n = (b - at).min(65536) as usize;
            std::os::unix::fs::FileExt::read_exact_at(&memory, &mut page[..n], at).unwrap();
            if page[..n].iter().any(|&v| v != 0) { (at as *mut u8).copy_from(page.as_ptr(), n) }
        }
    }
    libc::kill(pid, 9);
    if *(*((r.fs_base - 8) as *const *const u64)).add(2) >> 63 != 0 { std::process::exit(75) } // asked to yield
    let area = |at: u64, n: usize, how| libc::mmap(at as _, n, how, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS, -1, 0) as *mut u8;
    let publics = env("GOSTEP_PUBLIC").split(',').filter(|p| !p.is_empty()).map(|p| { let v: Vec<u64> = p.split(':').map(hex).collect(); (v[0], v[1] as usize, v[2] as usize) }).collect();
    let process = Process { text, live: true, between: hex(&env("GOSTEP_BETWEEN")), end: hex(&env("GOSTEP_END")), publics, pool: area(0, POOL as usize, 0) as u64, ..Default::default() };
    let mut s = State { rules: table::rules(), code: area(0x3000_0000, 64 << 20, 7) as u64, fs: r.fs_base, go: Some(process), discloses: true, ..Default::default() };
    let cpu = &mut *&raw mut CPU;
    cpu.pad[0] = r.fs_base;
    std::arch::asm!("rdfsbase {}", out(reg) cpu.pad[1]);
    for part in 1..8 { s.offset[part] = if part == 1 { 160 } else { std::arch::x86_64::__cpuid_count(13, part as u32).ebx as usize } }
    let a = *(r.rax as *const Area);
    assert!(a.in_len as usize == size);
    s.p().signals = a.signals;
    let (mut reached, mut held, mut steps, mut left, mut stacks) = (0, 0, 0, BTreeMap::<u64, u8>::new(), vec![]);
    let runs = (table.len() - 8) / (size + 1);
    for (run, record) in table[8..].chunks(size + 1).enumerate() {
        cpu.g = [r.rax, r.rcx, r.rdx, r.rbx, r.rsp, r.rbp, r.rsi, r.rdi, r.r8, r.r9, r.r10, r.r11, r.r12, r.r13, r.r14, r.r15, r.eflags & !0x100];
        cpu.x.copy_from_slice(&x[..4096]);
        (s.gpr, s.vec, s.mask, s.flags, s.rip, s.run, s.steps) = ([0; 16], [0; 32], [0; 8], 0, r.rip, run, 0);
        (s.p().from, s.p().disclosed, s.p().stacks) = (0, false, vec![]);
        for j in (0..size).filter(|&j| *(a.mask as *const u8).add(j) != 0) { s.store(a.input + j as u64, 1, 1); *(a.input as *mut u8).add(j) = record[1 + j] }
        let Some(status) = s.to_end() else { break };
        let disclosed = s.p().disclosed;
        if run == 0 {
            s.report("another result when stepped", status != 0 || libc::memcmp(a.out as _, a.want as _, a.out_len as usize) != 0);
            reached = (0..a.out_len).filter(|j| s.load(a.out + j, 1) != 0).count();
            s.report("output without taint", reached == 0 && !disclosed);
            steps = s.steps - s.p().from;
            held = s.gpr.iter().chain(&s.vec).map(|t| t.count_ones()).chain(s.mask.iter().map(|&t| shrink(t, 8).count_ones())).sum();
            let within = |at: u64| at - a.input < a.in_len || at - a.work < a.work_len || at - a.out < a.out_len;
            for (&n, p) in &s.p().mem { for j in (0..4096).filter(|&j| p.t[j] != 0) { let at = n << 12 | j as u64; if !within(at) { left.insert(at, *(at as *const u8)); } } }
            stacks = s.p().stacks.clone();
        } else { s.report("runs differ in length", !disclosed && s.steps != s.trace.len() && !s.failed()) }
        for (n, p) in s.p().mem.drain() { *((n << 12) as *mut [u8; 4096]) = *p.old.unwrap() }
        for (p, n) in s.p().mapped.drain(..) { libc::munmap(p as _, n as usize); }
        let (pool, used) = (s.p().pool, std::mem::take(&mut s.p().used));
        if used > 0 { libc::mmap(pool as _, used as usize, 0, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_FIXED, -1, 0); }
    }
    s.p().live = false;
    s.try_all(area(0, 3 << 12, 3).add(4096) as u64);
    println!("head|{steps}|{}|{runs}|{}|{reached}|{held}", s.seen.len(), s.tried);
    for (&(what, at), n) in &s.found {
        println!("found|{what}|{at:x}|{n}|{}", Decoder::with_ip(64, std::slice::from_raw_parts(at as *const u8, 15), at, DecoderOptions::NONE).decode());
    }
    let mut next = 0; // what is left tainted, by place
    for (&at, v) in &left {
        if at != next { print!("\nleft|{}|", match stacks.iter().position(|s| s.0 <= at && at < s.1) { Some(i) if i + 1 == stacks.len() => "stack", Some(_) => "other stacks", None => "heap" }) }
        print!("{v:02x}");
        next = at + 1
    }
    println!();
}
