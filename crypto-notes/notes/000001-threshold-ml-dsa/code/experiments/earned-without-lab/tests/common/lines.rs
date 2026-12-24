//! The file of lines for a run, which the builds with and without the test features must both meet.
use harness::vectors::Vectors;

/// The file of this name under vectors.
pub fn open(name: &str, head: &str) -> Vectors {
    Vectors::open(format!("{}/vectors/{name}.txt", env!("CARGO_MANIFEST_DIR")), head)
}
/// The value of a line in a vector file of another crate.
#[allow(dead_code)]
pub fn stored(file: &str, name: &str) -> String {
    let lines = harness::vectors::read(format!("{}/../../{file}", env!("CARGO_MANIFEST_DIR")));
    lines.into_iter().find(|line| line.0 == name).expect("a line").1
}
/// The lines that follow from a file. A program in floating point makes the files, so another machine can make
/// other bytes. Then these lines are passed over with a note, and the stock verifiers alone test the signature. With
/// SAME_FILES set, other bytes fail.
#[allow(dead_code)]
pub struct OnFile<'a>(&'a mut Vectors, Option<String>);
#[allow(dead_code)]
impl<'a> OnFile<'a> {
    /// Checks that fd names these bytes under the label and the key, and takes key, bytes and fd as the next lines.
    pub fn new(v: &'a mut Vectors, lines: &str, name: &str, fd: &[u8], of: [&[u8]; 3]) -> Self {
        let framed = |x: &[u8]| [&(x.len() as u64).to_le_bytes(), x].concat();
        assert_eq!(fd, mldsa::Xof::labelled(of[0]).with(&framed(of[1])).with(&framed(of[2])).digest64());
        v.bytes(&format!("{name} key"), of[1]);
        let bytes = format!("{name} bytes");
        let other = v.stored(&bytes).is_some_and(|x| x != harness::vectors::digest(of[2]));
        if other {
            assert!(std::env::var("SAME_FILES").is_err(), "{bytes} differ");
            println!("{bytes} differ, so the lines on this file are passed over");
        }
        let mut out = OnFile(v, other.then(|| format!("experiments/earned-without-lab/vectors/{lines}.txt")));
        out.digest(&bytes, of[2]);
        out.text(name, &harness::hex(fd));
        out
    }
    pub fn text(&mut self, name: &str, value: &str) {
        let kept = self.1.as_ref().map(|file| stored(file, name));
        self.0.text(name, kept.as_deref().unwrap_or(value));
    }
    pub fn digest(&mut self, name: &str, value: &[u8]) {
        self.text(name, &harness::hex(&harness::vectors::digest(value)));
    }
}
/// Asserts that the build with no test feature finds the listed numbers alone, and the other build more.
#[track_caller]
pub fn listed(found: &[u8], listed: &[u8]) {
    let why = "a test feature is on (run this crate alone), or a row for tests is found without it";
    assert_eq!(found == listed, !cfg!(feature = "trial"), "{why}");
    assert!(listed.iter().all(|x| found.contains(x)));
}
/// Asserts that a reader takes a description, and refuses it under the number of a row for tests. Only the build with
/// no test feature finds no such row.
#[track_caller]
pub fn reads<E: PartialEq + std::fmt::Debug>(
    b: &[u8],
    at: usize,
    unknown: E,
    read: impl Fn(&[u8]) -> Option<E>,
) {
    assert_eq!(read(b), None);
    let mut other = b.to_vec();
    other[at] += 64;
    let why = read(&other).expect("a refusal");
    assert_eq!(why == unknown, !cfg!(feature = "trial"), "{why:?}");
}
