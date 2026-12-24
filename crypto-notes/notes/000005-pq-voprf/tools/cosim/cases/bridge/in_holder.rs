use super::*;

struct Empty;

impl Rand for Empty {
    fn draw(&mut self, _n: usize) -> Option<Vec<u8>> {
        None
    }
}

/// runs: 1
pub fn no_key(x: &[u64; 16]) -> Vec<u64> {
    let mut list = Vec::new();
    list.push(Vec::new());
    let mut h = crate::cosim::module::fresh::<scheme::Plain>(3, 1, 1, true, list);
    let mut out = Vec::new();
    match blind::<scheme::Plain, Empty>(&mut h, &mut Empty, x[0], &[], Vec::new()) {
        Reply::Fail(_) => out.push(1),
        _ => out.push(0),
    }
    out
}
