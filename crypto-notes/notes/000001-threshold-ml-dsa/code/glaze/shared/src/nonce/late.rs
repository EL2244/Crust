//! The nonce under late binding: veils that cancel among the active signers are added to the image before it is cut
//! into cells.
use super::cells;
use super::centres;
use super::secret;
use crate::key::Group;
use crate::key::Key;
use crate::key::Turn;
use crate::params::K;
use crate::params::L;
use crate::stream::Four;
use crate::stream::LANES;
use crate::stream::Label;
use crate::stream::WORDS;
use glaze::draw::Draw;
use glaze::nonce::Nonce;
use mldsa::ring;
use mldsa::ring::Poly;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Values of a veil.
const VALUES: usize = 256 * K;

/// Bytes of a stream that wait for their tries: two at most from the block before, and one block.
type Waiting = [u8; 8 * WORDS + 2];

/// Appends the next block of each stream.
fn refill(four: &mut Four, bytes: &mut [Waiting; LANES], left: usize) {
    let block = Zeroizing::new(*four.next());
    for l in 0..LANES {
        for w in 0..WORDS {
            bytes[l][left + 8 * w..left + 8 * w + 8].copy_from_slice(&block[w][l].to_le_bytes());
        }
    }
}

/// The tries on the first bytes of one stream. It gives the new count of kept values.
fn tries(bytes: &mut Waiting, end: usize, up: bool, mut count: usize, out: &mut [Poly]) -> usize {
    for at in 0..end / 3 {
        let x =
            bytes[3 * at] as u32 | (bytes[3 * at + 1] as u32) << 8 | (bytes[3 * at + 2] as u32 & 0x7f) << 16;
        if count < VALUES && ct::open(x < ring::Q) {
            let y = out[count / 256][count % 256];
            out[count / 256][count % 256] = if up { ring::add(y, x) } else { ring::sub(y, x) };
            count += 1;
        }
    }
    for i in 0..end % 3 {
        bytes[i] = bytes[end - end % 3 + i];
    }
    count
}

/// Adds or subtracts the vectors of up to four pair keys. A stream gives 3 bytes a try, with the top bit cleared. A
/// value that is kept does not depend on the places of rejected ones, which are opened.
fn add(mut four: Four, up: &[bool], out: &mut [Poly]) {
    let mut bytes = Zeroizing::new([[0u8; 8 * WORDS + 2]; LANES]);
    let (mut count, mut left, mut least) = ([0; LANES], 0, 0);
    while least < VALUES {
        refill(&mut four, &mut bytes, left);
        let end = left + 8 * WORDS;
        least = VALUES;
        for l in 0..up.len() {
            count[l] = tries(&mut bytes[l], end, up[l], count[l], out);
            least = least.min(count[l]);
        }
        left = end % 3;
    }
}

/// The streams of the pair keys with the signers at four places.
fn toward(key: &Key, label: &Label, at: [usize; LANES], input: &[u8]) -> Four {
    let seeds = [&key.pairs[at[0]], &key.pairs[at[1]], &key.pairs[at[2]], &key.pairs[at[3]]];
    Four::new(label, seeds, [key.pair(at[0]), key.pair(at[1]), key.pair(at[2]), key.pair(at[3])], input)
}

/// The sum of this signer's veils for one attempt: plus toward an active signer at a higher place, minus toward one at
/// a lower place. input is pid, block and attempt.
pub fn veil(key: &Key, label: &Label, actives: &[usize], input: &[u8]) -> Zeroizing<Vec<Poly>> {
    let mut out = Zeroizing::new(vec![[0; 256]; K]);
    let mut others = Vec::with_capacity(actives.len());
    for a in 0..actives.len() {
        if actives[a] != key.place {
            others.push(actives[a]);
        }
    }
    for from in (0..others.len()).step_by(LANES) {
        let used = LANES.min(others.len() - from);
        let (mut at, mut up) = ([0; LANES], [false; LANES]);
        for l in 0..LANES {
            at[l] = others[from + l.min(used - 1)];
            up[l] = at[l] > key.place;
        }
        add(toward(key, label, at, input), &up[..used], &mut out);
    }
    out
}

/// The label of veils.
pub fn label() -> Label {
    Label::new("pingo/veil")
}

/// Builds the nonce as build does. The test for q - 1, the second draw and the cells read the image plus the veil.
pub fn build(r: &mut Draw, g: &Group, t: &Turn, g0: &[i128], veil: &[Poly]) -> Nonce {
    let s = &g.samplers;
    loop {
        let c = centres(&t.shape, &s.variances, g0, &s.draw(r));
        let mut out = Nonce { y: vec![[0; 256]; L + K], cells: vec![[0; 256]; K] };
        s.rounder.all(&secret(r), &c, &mut out.y);
        let mut w = g.public.image(&out.y);
        for j in 0..K {
            ring::add_assign(&mut w[j], &veil[j]);
        }
        let top = cells(&w, &mut out.cells);
        w.zeroize();
        if !ct::open(top) {
            return out;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::Seed;
    use crate::stream;

    /// Each lane gives the values of its one stream, by rejection, with its sign.
    #[test]
    fn lanes_follow_their_streams() {
        let seeds: [Seed; LANES] = core::array::from_fn(|l| [l as u8; 32]);
        let mut rejected = 0;
        for count in 1..=LANES {
            let up: Vec<bool> = (0..count).map(|l| l % 2 == 0).collect();
            let mut got = vec![[5; 256]; K];
            add(Four::new(&label(), seeds.each_ref(), [3, 5, 6, 9], &[7; 68]), &up, &mut got);
            let mut want = vec![[5; 256]; K];
            for l in 0..count {
                let mut s = stream::one("pingo/veil", &seeds[l], [3, 5, 6, 9][l], &[7; 68]);
                let mut c = 0;
                while c < VALUES {
                    let x = u32::from_le_bytes([s.byte(), s.byte(), s.byte() & 0x7f, 0]);
                    if x >= ring::Q {
                        rejected += 1;
                        continue;
                    }
                    let y = want[c / 256][c % 256];
                    want[c / 256][c % 256] = (y + if up[l] { x } else { ring::Q - x }) % ring::Q;
                    c += 1;
                }
            }
            assert_eq!(got, want);
        }
        assert!(rejected > 0);
    }
}
