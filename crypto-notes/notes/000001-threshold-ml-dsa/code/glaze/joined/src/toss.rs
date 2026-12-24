//! What the toss seed gives, and the names of blocks.
use glaze::draw::Draw;
use glaze::params::P;
use glaze_proof::Fp;

/// The context of a block: sid, party and block. The key block has the number u32::MAX.
pub fn context(sid: &[u8; 64], party: usize, block: u32) -> [u8; 70] {
    let mut out = [0u8; 70];
    out[..64].copy_from_slice(sid);
    out[64..66].copy_from_slice(&(party as u16).to_le_bytes());
    out[66..].copy_from_slice(&block.to_le_bytes());
    out
}

/// lambda', by place in a quartet.
pub fn lambda(toss: &[u8; 64]) -> [[Fp; 4]; 4] {
    let mut d = Draw::new("glaze-joined/link", &[toss]);
    let mut out = [[Fp::ZERO; 4]; 4];
    for p in 0..4 {
        for j in 0..4 {
            out[p][j] = Fp::new(d.below(P));
        }
    }
    out
}

/// Upsilon of a party.
pub fn upsilon(toss: &[u8; 64], party: usize) -> [[Fp; 128]; 4] {
    let mut d = Draw::new("glaze-joined/tie", &[toss, &(party as u16).to_le_bytes()]);
    let mut out = [[Fp::ZERO; 128]; 4];
    for j in 0..4 {
        for i in 0..128 {
            out[j][i] = Fp::new(d.below(P));
        }
    }
    out
}

/// The shifts of a party and an attempt.
pub fn shifts(toss: &[u8; 64], party: usize, attempt: usize) -> [u8; 2] {
    let (party, attempt) = ((party as u16).to_le_bytes(), (attempt as u32).to_le_bytes());
    let mut b = [0u8; 2];
    Draw::new("glaze-joined/shifts", &[toss, &party, &attempt]).fill(&mut b);
    [b[0] & 31, b[1] & 31]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_value_reads_all_its_names() {
        let (s, t) = ([1u8; 64], [2u8; 64]);
        assert!(lambda(&s) == lambda(&s) && lambda(&s) != lambda(&t));
        assert!(lambda(&s)[0] != lambda(&s)[1]);
        assert!(upsilon(&s, 0) != upsilon(&s, 1) && upsilon(&s, 0) != upsilon(&t, 0));
        let list = |seed: &[u8; 64], party| (0..64).map(|k| shifts(seed, party, k)).collect::<Vec<_>>();
        assert!(list(&s, 0) != list(&s, 1) && list(&s, 0) != list(&t, 0));
        assert!(list(&s, 0).iter().all(|x| x[0] < 32 && x[1] < 32) && list(&s, 0)[0] != list(&s, 0)[1]);
        assert!(context(&s, 1, 2) != context(&t, 1, 2) && context(&s, 1, 2) != context(&s, 2, 2));
        assert!(context(&s, 1, 2) != context(&s, 2, 1) && context(&s, 1, u32::MAX) != context(&s, 1, 0));
    }
}
