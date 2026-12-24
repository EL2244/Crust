//! Reads compiled modules (.olean, version 2): each file is an image of objects, to be mapped at the address in its head.
use std::collections::HashMap;
use std::os::fd::AsRawFd;
pub type O = usize;
extern "C" {
    pub fn mmap(a: usize, n: usize, prot: i32, flags: i32, fd: i32, off: i64) -> usize;
    fn munmap(a: usize, n: usize) -> i32;
}
fn at(p: usize) -> usize { unsafe { *(p as *const usize) } }
pub fn byte(p: usize) -> u8 { unsafe { *(p as *const u8) } }
pub fn tag(o: O) -> usize {
    if o & 1 == 1 {
        o >> 1
    } else {
        byte(o + 7) as usize
    }
}
pub fn fld(o: O, i: usize) -> O { at(o + 8 + 8 * i) }
pub fn scalar(o: O, i: usize) -> u8 { byte(o + 8 + 8 * byte(o + 6) as usize + i) }
pub fn small(o: O) -> usize {
    assert!(o & 1 == 1);
    o >> 1
}
pub fn arr<'a>(o: O) -> &'a [O] { unsafe { std::slice::from_raw_parts((o + 24) as *const O, at(o + 8)) } }
pub fn bytes<'a>(o: O) -> &'a [u8] { unsafe { std::slice::from_raw_parts((o + 32) as *const u8, at(o + 8) - 1) } }
pub fn list(mut o: O) -> Vec<O> {
    let mut v = vec![];
    while o & 1 == 0 {
        v.push(fld(o, 0));
        o = fld(o, 1);
    }
    v
}
pub fn nat(o: O) -> Vec<u64> {
    if o & 1 == 1 {
        vec![(o >> 1) as u64]
    } else {
        unsafe { std::slice::from_raw_parts(at(o + 16) as *const u64, at(o + 8) >> 32).to_vec() }
    }
}
pub fn name(o: O) -> String {
    if o & 1 == 1 {
        return String::new();
    }
    let last = if tag(o) == 1 {
        let s = String::from_utf8_lossy(bytes(fld(o, 1))); // parts that could be taken for something else are quoted
        if s.is_empty() || s.contains(|c: char| c == '.' || c == '«' || c <= ' ') || s.starts_with(|c: char| c.is_ascii_digit()) {
            format!("«{}»", s.escape_debug())
        } else {
            s.into_owned()
        }
    } else {
        nat(fld(o, 1)).iter().map(|x| x.to_string()).collect::<Vec<_>>().join("'")
    };
    if fld(o, 0) & 1 == 1 {
        last
    } else {
        name(fld(o, 0)) + "." + &last
    }
}
pub fn same_name(a: O, b: O) -> bool {
    a == b
        || a & 1 == 0
            && b & 1 == 0
            && tag(a) == tag(b)
            && same_name(fld(a, 0), fld(b, 0))
            && if tag(a) == 1 { bytes(fld(a, 1)) == bytes(fld(b, 1)) } else { nat(fld(a, 1)) == nat(fld(b, 1)) }
}
/// The name p.s, as an object.
pub fn extend(p: O, s: &str) -> O {
    let t = Vec::leak(vec![0usize; 5 + s.len() / 8]);
    t[0] = 249 << 56;
    t[1] = s.len() + 1;
    unsafe { std::ptr::copy_nonoverlapping(s.as_ptr(), t.as_mut_ptr().add(4) as *mut u8, s.len()) };
    let (k, last) = s.parse::<usize>().map_or((1, t.as_ptr() as usize), |n| (2, 2 * n + 1));
    Vec::leak(vec![k << 56, p, last]).as_ptr() as usize
}
#[derive(Clone, Copy)]
pub struct Name(pub O);
impl PartialEq for Name {
    fn eq(&self, b: &Name) -> bool { same_name(self.0, b.0) }
}
impl Eq for Name {}
impl std::hash::Hash for Name {
    fn hash<S: std::hash::Hasher>(&self, s: &mut S) {
        let mut o = self.0;
        while o & 1 == 0 {
            if tag(o) == 1 {
                s.write(bytes(fld(o, 1)))
            } else {
                s.write_u64(nat(fld(o, 1))[0])
            }
            o = fld(o, 0);
        }
    }
}
#[derive(Default, Clone)]
pub struct Quick(u64);
impl std::hash::Hasher for Quick {
    fn finish(&self) -> u64 { self.0 ^ self.0 >> 29 }
    fn write(&mut self, b: &[u8]) {
        for &x in b {
            self.0 = (self.0 ^ x as u64).wrapping_mul(0x100000001b3);
        }
        self.write_u64(255);
    }
    fn write_u32(&mut self, x: u32) { self.write_u64(x as u64) }
    fn write_usize(&mut self, x: usize) { self.write_u64(x as u64) }
    fn write_u64(&mut self, x: u64) { self.0 = (self.0.rotate_left(23) ^ x).wrapping_mul(0x9e3779b97f4a7c15); }
}
pub type Map<K, T> = HashMap<K, T, std::hash::BuildHasherDefault<Quick>>;

/// Maps the parts of a module and gives the data of the last one, which holds all its declarations.
fn read(stem: &str) -> (O, O, O) {
    let head = |p: &str| {
        let f = std::fs::File::open(p).unwrap_or_else(|_| panic!("no file {p}"));
        let mut b = [0u8; 88];
        std::io::Read::read_exact(&mut &f, &mut b).unwrap();
        assert!(&b[..7] == b"olean\x02\x01", "not version 2: {p}");
        (f.metadata().unwrap().len() as usize, usize::from_le_bytes(b[80..].try_into().unwrap()), f)
    };
    let mut parts = vec![head(&format!("{stem}.olean"))];
    if std::path::Path::new(&format!("{stem}.olean.private")).exists() {
        for e in ["server", "private"] {
            parts.push(head(&format!("{stem}.olean.{e}")));
        }
    }
    let (lo, hi) = (parts[0].1, parts.last().map(|p| p.1 + p.0).unwrap());
    let mut to = unsafe { mmap(lo, hi - lo, 0, 0x2 | 0x20 | 0x100000, -1, 0) }; // private, anonymous, here or not at all
    if to != lo {
        if to != usize::MAX {
            unsafe {
                munmap(to, hi - lo);
            }
        }
        to = unsafe { mmap(0, hi - lo, 0, 0x22, -1, 0) };
    }
    let shift = to.wrapping_sub(lo);
    for (n, base, f) in &parts {
        let b = base.wrapping_add(shift);
        assert!(unsafe { mmap(b, *n, 3, 0x12, f.as_raw_fd(), 0) } == b);
        if shift == 0 {
            continue;
        }
        let fix = |p: usize| {
            if at(p) & 1 == 0 {
                unsafe { *(p as *mut usize) = at(p).wrapping_add(shift) }
            }
        };
        fix(b + 88);
        let mut p = b + 96;
        while p < b + n {
            let size = match tag(p) {
                246 => {
                    for i in 0..at(p + 8) {
                        fix(p + 24 + 8 * i);
                    }
                    24 + 8 * at(p + 8)
                }
                248 => 24 + at(p + 8) * byte(p + 6) as usize,
                249 => 32 + at(p + 8),
                250 => {
                    fix(p + 16);
                    24 + 8 * (at(p + 8) >> 32 & 0x7fffffff)
                }
                t => {
                    assert!(t <= 243);
                    for i in 0..byte(p + 6) as usize {
                        fix(p + 8 + 8 * i);
                    }
                    at(p) >> 32 & 0xffff
                }
            };
            p += size + 7 & !7;
        }
    }
    let last = at(parts.last().unwrap().1.wrapping_add(shift) + 88);
    assert!((scalar(last, 0) != 0) == (parts.len() > 1), "parts of {stem}");
    (last, to, to + hi - lo)
}
pub struct Env {
    pub consts: Map<Name, O>,
    pub modules: Map<String, O>,
    pub late: Map<O, ()>,           // modules that have a compiled evaluation or import one, and their constants
    pub spans: Vec<(O, O, String)>, // where each module lies
    path: Vec<String>,
    roots: Map<String, bool>,
}
impl Env {
    pub fn new(path: &str) -> Env {
        Env {
            consts: Map::default(),
            modules: Map::default(),
            late: Map::default(),
            spans: vec![],
            roots: Map::default(),
            path: path.split(':').map(String::from).collect(),
        }
    }
    pub fn load(&mut self, m: &str) -> O {
        if let Some(&d) = self.modules.get(m) {
            return d;
        }
        let rel = m.replace('.', "/");
        let root = m.split('.').next().unwrap();
        let stem = self
            .path
            .iter()
            .filter(|p| {
                self.roots
                    .entry(format!("{p}/{root}"))
                    .or_insert_with_key(|r| std::path::Path::new(r).exists() || std::path::Path::new(&format!("{r}.olean")).exists())
                    .clone()
            })
            .map(|p| format!("{p}/{rel}"))
            .find(|s| std::path::Path::new(&format!("{s}.olean")).exists())
            .unwrap_or_else(|| panic!("no module {m}"));
        let (d, lo, hi) = read(&stem);
        self.spans.push((lo, hi, m.to_string()));
        self.modules.insert(m.to_string(), d);
        let mut late = arr(fld(d, 2)).iter().any(|&c| tag(c) == 0 && name(fld(fld(fld(c, 0), 0), 0)).contains("._native."));
        for &i in arr(fld(d, 0)) {
            let j = self.load(&name(fld(i, 0)));
            late |= self.late.contains_key(&j);
        }
        if late {
            self.late.extend(arr(fld(d, 2)).iter().chain([&d]).map(|&c| (c, ())));
        }
        for &c in arr(fld(d, 2)) {
            let n = Name(fld(fld(fld(c, 0), 0), 0));
            if let Some(old) = self.consts.insert(n, c) {
                // a theorem may be proved twice
                assert!(tag(old) == 2 && tag(c) == 2 || same(old, c), "{} is defined twice", name(n.0));
            }
        }
        d
    }
}
/// Equality of objects, field by field.
pub fn same(a: O, b: O) -> bool {
    if a == b {
        return true;
    }
    if a & 1 == 1 || b & 1 == 1 || tag(a) != tag(b) {
        return false;
    }
    match tag(a) {
        246 => arr(a).len() == arr(b).len() && arr(a).iter().zip(arr(b)).all(|(&x, &y)| same(x, y)),
        249 => bytes(a) == bytes(b),
        250 => nat(a) == nat(b),
        _ => byte(a + 6) == byte(b + 6) && (0..byte(a + 6) as usize).all(|i| same(fld(a, i), fld(b, i))),
    }
}
