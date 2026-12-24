//! Reads the vectors of specs/glaze-centred.md, section 9, from that file, and makes their inputs.
use glaze::centred::{FILE_BYTES, File};
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::list;
use glaze::params::{self, Format, Q, Row};
use glaze::steer::Table;

pub const SPEC: &str = include_str!("../../../../../specs/glaze-centred.md");
pub const REDUCED: &[u8] = include_bytes!("../../../../../specs/reference/glaze-centred-reduced.bin");
pub const RHO: [u8; 32] = [1; 32];

/// Whether one line of the specification holds these words in this order.
pub fn printed(words: &str) -> bool {
    SPEC.lines().any(|line| {
        let mut have = line.split([' ', ',', '(', ')', ':', ';']).filter(|w| !w.is_empty() && *w != "*");
        words.split_whitespace().all(|w| have.any(|h| h == w))
    })
}

pub fn expect(words: String) {
    assert!(printed(&words), "not printed: {words}");
}

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub fn join<T: ToString>(v: &[T]) -> String {
    v.iter().map(T::to_string).collect::<Vec<_>>().join(" ")
}

pub fn hash(label: &str, parts: &[&[u8]], n: usize) -> String {
    let mut out = vec![0; n];
    Draw::new(label, parts).fill(&mut out);
    hex(&out)
}

pub fn digest(values: impl IntoIterator<Item = i128>) -> String {
    let bytes: Vec<u8> = values.into_iter().flat_map(|v| (v as u32).to_le_bytes()).collect();
    hash("glaze/test-digest", &[&bytes], 16)
}

pub fn file(name: &str) -> Vec<u8> {
    let mut b = vec![0u8; FILE_BYTES];
    Draw::new("glaze/test-file", &[]).fill(&mut b);
    let mut hostile = |mu: [u8; 2], y: Option<[u8; 3]>| {
        b[65_536..225_088].chunks_mut(2).for_each(|x| x.copy_from_slice(&mu));
        for (i, x) in b[225_088..].chunks_mut(3).enumerate() {
            if let (Some(y), true) = (y, i % 3 != 2) {
                x.copy_from_slice(&y);
            }
        }
    };
    match name {
        "least" => hostile([0, 0x80], Some([0, 0, 0x80])),
        "most" => hostile([0xff, 0x7f], Some([0xff, 0xff, 0x7f])),
        "leastM" => hostile([0, 0x80], None),
        "ones" => b.fill(0xff),
        "unit" => {
            b.fill(0);
            b[618_304] = 1;
        }
        "reduced" => b.copy_from_slice(REDUCED),
        _ => {}
    }
    b
}

pub fn byte(format: Format) -> u8 {
    list::name(&Row { format, ..list::ROWS[0] })[0]
}

pub fn public(format: Format) -> Public {
    let mut d = Draw::new("glaze/test-t", &[b"1"]);
    let t0: Vec<[i64; 256]> = (0..format.k())
        .map(|_| core::array::from_fn(|_| (d.below(Q as u64) as i64 + 4095) % 8192 - 4095))
        .collect();
    Public::from_parts(format, RHO, &vec![[0; 256]; format.k()], &t0)
}

pub fn table(row: &Row, name: &str) -> Table {
    let cell = params::derive(row).cell;
    Table::centred(&public(row.format), row.dev2, cell, File::read(&file(name)).unwrap())
}

pub fn attempt(d: &mut Draw, row: &Row) -> ([u8; 64], Vec<[u16; 256]>) {
    let mut mu = [0; 64];
    d.fill(&mut mu);
    let cell = |d: &mut Draw| (d.u64() % (1 << row.cell_bits)) as u16;
    (mu, (0..row.format.k()).map(|_| core::array::from_fn(|_| cell(d))).collect())
}

pub fn test_rest(format: Format, a: [i64; 2]) -> Vec<[i64; 256]> {
    let mut d = Draw::new("glaze/test-rest", &[&[byte(format)]]);
    let mut x = vec![[0; 256]; format.l() + format.k()];
    for j in 0..x.len() {
        let a = a[(j >= format.l()) as usize];
        for i in 0..256 {
            let v = d.below(2 * a as u64 + 1) as i64 - a;
            x[j][i] = if format == Format::MlDsa87 && j >= format.l() && i % 3 == 2 { 0 } else { v };
        }
    }
    x
}
