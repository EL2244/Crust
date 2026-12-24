use super::*;

pub fn exhaust<T>(t: &mut Table<T>) {
    t.serial = SERIALS;
}

/// runs: 1
pub fn full(x: &[u64; 16]) -> Vec<u64> {
    let mut t = Table::new();
    let mut out = Vec::new();
    let mut i = 0;
    while i < 18 {
        out.push(t.add(x[i % 16]).is_some() as u64);
        i += 1;
    }
    out
}
