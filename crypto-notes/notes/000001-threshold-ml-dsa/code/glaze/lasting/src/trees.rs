//! Punctured trees, and the sums of their leaves' streams.
//!
//! A level lies in an order in which no address reads a digit. Place p of level l holds the node whose index is that
//! of p with its l bits reversed, XOR the first l bits of the digit. So the children of place p lie at p and p + 2^l,
//! the missing node lies at place 0, and its sibling at place 2^(l - 1). A grower takes the digit 0.
use crate::lanes::{DOMAIN, LANES, Prefix, Sponges, prefix_bytes, word};
use crate::zq::{FOLD, Zq};
use core::hint::black_box;
use mldsa::keccak::Xof;
use moulin_core::secret::Secret;
use zeroize::Zeroizing;

/// A node.
pub type Node = [u8; 32];
/// Bytes of the stack that a call on secrets overwrites when it ends.
const WIPE: usize = 1 << 14;
/// The fewest places of a level in memory, so that each group of lanes has room.
const ROOM: usize = 16;

/// What names the trees from one grower to one holder: a name of 64 bytes, both numbers and the use. In
/// glaze-lasting columns take sid of the set-up and the use 0, and the two runs psid and the uses 1 and 2.
pub struct Names {
    node: Prefix,
    mark: Prefix,
    pad: Prefix,
    check: Vec<u8>,
}

impl Names {
    /// The names.
    pub fn new(sid: &[u8; 64], grower: usize, holder: usize, using: u8) -> Names {
        let fields: [&[u8]; 2] = [sid, &[grower as u8, holder as u8, using]];
        Names {
            node: Prefix::new("glaze-lasting/node", &fields),
            mark: Prefix::new("glaze-lasting/mark", &fields),
            pad: Prefix::new("glaze-lasting/level-pad", &fields),
            check: prefix_bytes("glaze-lasting/tree-check", &fields),
        }
    }
}

/// What a holder keeps of its trees: the missing leaf of each, and the nodes beside the path to it, from the top.
pub struct Punctured {
    /// The digits.
    pub digits: Secret<Vec<u16>>,
    /// depth nodes of 32 bytes for each tree.
    pub paths: Secret<Vec<u8>>,
}

/// Bytes of the message of one tree: two padded sums for each level, the sum of the marks and their hash.
pub const fn message_bytes(depth: usize) -> usize {
    64 * depth + 128
}

/// The word that names tree, level and index.
fn head(tree: usize, level: usize, index: u64) -> u64 {
    tree as u64 | (level as u64) << 8 | index << 16
}

/// The place of y in a level of so many bits, and the other way round.
fn reversed(y: usize, bits: usize) -> usize {
    let mut out = 0;
    for i in 0..bits {
        out |= (y >> i & 1) << (bits - 1 - i);
    }
    out
}

/// One level of a tree. Word w of the node at place p stands at w size + p, and its index at 4 size + p.
struct Level {
    tree: usize,
    level: usize,
    size: usize,
    words: Secret<Vec<u64>>,
}

impl Level {
    fn new(depth: usize) -> Level {
        let size = if 1 << depth < ROOM { ROOM } else { 1 << depth };
        Level { tree: 0, level: 0, size, words: Secret::new(vec![0; 5 * size]) }
    }

    /// Level 0 of a tree, with this node.
    fn restart(&mut self, tree: usize, node: &[u8]) {
        (self.tree, self.level) = (tree, 0);
        self.put(0, node);
        self.words[4 * self.size] = 0;
    }

    fn put(&mut self, place: usize, node: &[u8]) {
        for w in 0..4 {
            self.words[w * self.size + place] = word(node, w);
        }
    }

    fn get(&self, place: usize, out: &mut [u8]) {
        for w in 0..4 {
            out[8 * w..8 * w + 8].copy_from_slice(&self.words[w * self.size + place].to_le_bytes());
        }
    }

    /// L words of row w from place p on.
    #[inline(always)]
    fn lanes<const L: usize>(&self, w: usize, p: usize) -> [u64; L] {
        let mut out = [0; L];
        out.copy_from_slice(&self.words[w * self.size + p..w * self.size + p + L]);
        out
    }

    /// The first block of the streams of L nodes from place p on. It gives their indices.
    #[inline(always)]
    fn start<const L: usize>(&self, four: &mut Sponges<L>, prefix: &Prefix, p: usize) -> [u64; L] {
        let (index, mut heads) = (self.lanes::<L>(4, p), [0; L]);
        for l in 0..L {
            heads[l] = head(self.tree, self.level, index[l]);
        }
        four.start(prefix, &heads, &[self.lanes(0, p), self.lanes(1, p), self.lanes(2, p), self.lanes(3, p)]);
        index
    }

    /// The next level, where the path to the missing leaf takes the side bit.
    fn grow<const L: usize>(&mut self, four: &mut Sponges<L>, names: &Names, bit: u64) {
        let (n, size, turn) = (1 << self.level, self.size, black_box(bit.wrapping_neg()));
        let mut p = 0;
        while p < n {
            let (index, mut halves) = (self.start(four, &names.node, p), [[[0u64; L]; 5]; 2]);
            for l in 0..L {
                for w in 0..4 {
                    let swap = (four.state[w][l] ^ four.state[4 + w][l]) & turn;
                    (halves[0][w][l], halves[1][w][l]) =
                        (four.state[w][l] ^ swap, four.state[4 + w][l] ^ swap);
                }
                (halves[0][4][l], halves[1][4][l]) = (index[l] << 1 | bit, index[l] << 1 | (bit ^ 1));
            }
            // Below L places the second copy covers what the first one wrote past them.
            for w in 0..5 {
                self.words[w * size + p..w * size + p + L].copy_from_slice(&halves[0][w]);
                self.words[w * size + p + n..w * size + p + n + L].copy_from_slice(&halves[1][w]);
            }
            p += L;
        }
        self.level += 1;
    }

    /// The XOR of the nodes at the places from first up to end.
    fn sum(&self, first: usize, end: usize) -> Zeroizing<Node> {
        let mut out = Zeroizing::new([0u8; 32]);
        for w in 0..4 {
            let mut x = 0;
            for p in first..end {
                x ^= self.words[w * self.size + p];
            }
            out[8 * w..8 * w + 8].copy_from_slice(&x.to_le_bytes());
        }
        out
    }

    /// The last level from a root.
    fn of_root<const L: usize>(
        &mut self,
        four: &mut Sponges<L>,
        names: &Names,
        depth: usize,
        tree: usize,
        root: &[u8],
    ) {
        self.restart(tree, root);
        for _ in 0..depth {
            self.grow(four, names, 0);
        }
    }

    /// The last level from a digit and a path, with zeros at place 0.
    fn of_path<const L: usize>(
        &mut self,
        four: &mut Sponges<L>,
        names: &Names,
        depth: usize,
        tree: usize,
        held: &Punctured,
    ) {
        self.restart(tree, &[0; 32]);
        for l in 0..depth {
            self.grow(four, names, (held.digits[tree] >> (depth - 1 - l)) as u64 & 1);
            self.put(0, &[0; 32]);
            self.put(1 << l, &held.paths[32 * (depth * tree + l)..32 * (depth * tree + l + 1)]);
        }
    }

    /// The nodes as bytes, in the order of y.
    fn bytes(&self) -> Secret<Vec<u8>> {
        let mut out = Secret::new(vec![0u8; 32 << self.level]);
        for y in 0..1 << self.level {
            self.get(reversed(y, self.level), &mut out[32 * y..32 * (y + 1)]);
        }
        out
    }

    /// The marks of the nodes, eight words each, in the order of y.
    fn marks(&self, four: &mut Sponges<LANES>, names: &Names) -> Secret<Vec<u64>> {
        let (n, mut out) = (1 << self.level, Secret::new(vec![0u64; 8 << self.level]));
        let mut p = 0;
        while p < n {
            self.start(four, &names.mark, p);
            for l in 0..LANES {
                if p + l < n {
                    let y = reversed(p + l, self.level);
                    for w in 0..8 {
                        out[8 * y + w] = four.state[w][l];
                    }
                }
            }
            p += LANES;
        }
        out
    }
}

/// The XOR of the marks from number first on.
fn folded(marks: &[u64], first: usize) -> [u64; 8] {
    let mut out = [0; 8];
    for i in 8 * first..marks.len() {
        out[i % 8] ^= marks[i];
    }
    out
}

/// The hash of the marks of a tree, in the order of the leaves.
fn check(names: &Names, depth: usize, tree: usize, marks: &[u64]) -> [u8; 64] {
    let mut x = Xof::turbo_shake256(DOMAIN).with(&names.check).with(&head(tree, depth, 0).to_le_bytes());
    let mut bytes = Zeroizing::new([0u8; 64]);
    for i in 0..marks.len() / 8 {
        for w in 0..8 {
            bytes[8 * w..8 * w + 8].copy_from_slice(&marks[8 * i + w].to_le_bytes());
        }
        x.absorb(&bytes[..]);
    }
    x.digest64()
}

/// The pad on the sum of one side of a level.
fn pad(names: &Names, tree: usize, level: usize, side: u64, string: &Node) -> Zeroizing<Node> {
    let mut out = Zeroizing::new([0u8; 32]);
    names.pad.squeeze(head(tree, level, side), string, &mut out[..]);
    out
}

/// The message for trees on these roots. Transfer depth t + l serves level l + 1 of tree t.
pub fn grow(names: &Names, depth: usize, roots: &[Node], strings: &[[Node; 2]]) -> Zeroizing<Vec<u8>> {
    ct::wiped!(WIPE, {
        let (mut level, mut four) = (Level::new(depth), Sponges::<LANES>::empty());
        let mut out = Zeroizing::new(Vec::with_capacity(roots.len() * message_bytes(depth)));
        for t in 0..roots.len() {
            level.restart(t, &roots[t]);
            for l in 0..depth {
                level.grow(&mut four, names, 0);
                for side in 0..2 {
                    let sum = level.sum(side << l, (side + 1) << l);
                    let cover = pad(names, t, l + 1, side as u64, &strings[depth * t + l][side]);
                    for i in 0..32 {
                        out.push(sum[i] ^ cover[i]);
                    }
                }
            }
            let marks = level.marks(&mut four, names);
            let all = folded(&marks, 0);
            for w in 0..8 {
                out.extend_from_slice(&all[w].to_le_bytes());
            }
            out.extend_from_slice(&check(names, depth, t, &marks));
        }
        out
    })
}

/// Moves mark y to place y XOR digit, by swaps under masks.
fn turn(marks: &mut [u64], depth: usize, digit: u64) {
    for i in 0..depth {
        let (mask, apart) = (black_box((digit >> i & 1).wrapping_neg()), 8 << i);
        for block in 0..marks.len() / (2 * apart) {
            let (low, high) = marks[2 * apart * block..2 * apart * (block + 1)].split_at_mut(apart);
            for k in 0..apart {
                let swap = (low[k] ^ high[k]) & mask;
                low[k] ^= swap;
                high[k] ^= swap;
            }
        }
    }
}

/// The holder's side, from its choices and strings, and 0 just if all trees pass their check. It runs in fixed time.
/// The caller has tested the length.
pub fn puncture(
    names: &Names,
    depth: usize,
    message: &[u8],
    choices: &[u8],
    strings: &[Node],
) -> (Punctured, u64) {
    ct::wiped!(WIPE, {
        let (count, size) = (choices.len() / depth, message_bytes(depth));
        let (mut level, mut four, mut off) = (Level::new(depth), Sponges::<LANES>::empty(), 0);
        let (digits, paths) = (Secret::new(vec![0; count]), Secret::new(vec![0; 32 * depth * count]));
        let mut held = Punctured { digits, paths };
        for t in 0..count {
            let (m, mut digit) = (&message[size * t..size * (t + 1)], 0u64);
            level.restart(t, &[0; 32]);
            for l in 0..depth {
                let (k, side) = (depth * t + l, choices[depth * t + l] as u64 & 1);
                level.grow(&mut four, names, side ^ 1);
                let (known, cover) =
                    (level.sum((1 << l) + 1, 2 << l), pad(names, t, l + 1, side, &strings[k]));
                let second = black_box(0u8.wrapping_sub(side as u8));
                for i in 0..32 {
                    let sent = m[64 * l + i] ^ (second & (m[64 * l + i] ^ m[64 * l + 32 + i]));
                    held.paths[32 * k + i] = sent ^ cover[i] ^ known[i];
                }
                level.put(0, &[0; 32]);
                level.put(1 << l, &held.paths[32 * k..32 * (k + 1)]);
                digit = digit << 1 | (side ^ 1);
            }
            let mut marks = level.marks(&mut four, names);
            let others = folded(&marks, 1);
            for w in 0..8 {
                marks[w] = word(&m[64 * depth..], w) ^ others[w];
            }
            turn(&mut marks, depth, digit);
            let hash = check(names, depth, t, &marks);
            for i in 0..64 {
                off |= (hash[i] ^ m[64 * depth + 64 + i]) as u64;
            }
            held.digits[t] = digit as u16;
        }
        (held, off)
    })
}

/// All leaves of one tree, leaf x at place x.
pub fn leaves(names: &Names, depth: usize, tree: usize, root: &Node) -> Secret<Vec<u8>> {
    ct::wiped!(WIPE, {
        let mut level = Level::new(depth);
        level.of_root(&mut Sponges::<LANES>::empty(), names, depth, tree, root);
        level.bytes()
    })
}

/// The leaves that a holder knows: leaf y XOR digit at place y, and zeros at place 0.
pub fn turned_leaves(names: &Names, depth: usize, tree: usize, held: &Punctured) -> Secret<Vec<u8>> {
    ct::wiped!(WIPE, {
        let mut level = Level::new(depth);
        level.of_path(&mut Sponges::<LANES>::empty(), names, depth, tree, held);
        level.bytes()
    })
}

/// Word j of a block, as its low and high 64 bits and its top four bits.
#[inline(always)]
fn value<const L: usize>(block: &[[u64; L]; 25], j: usize) -> [[u64; L]; 3] {
    let mut top = [0; L];
    for l in 0..L {
        top[l] = block[16][l] >> (4 * j) & 15;
    }
    [block[2 * j], block[2 * j + 1], top]
}

/// Adds a word, or the spare where it is Q or more, to five sums of pieces of 32 bits, and x times it to five more.
/// The word zero is 0, which the compiler does not know, so no branch takes the place of the mask.
#[inline(always)]
fn add<const L: usize>(
    sums: &mut [[u64; L]],
    v: &[[u64; L]; 3],
    spare: &[[u64; L]; 3],
    x: &[u64; L],
    zero: u64,
) {
    let sums = &mut sums[..10];
    for l in 0..L {
        // 2^132 - 1 - v lies below FOLD just if v is Q or more.
        let high = !v[1][l] | (v[2][l] ^ 15) | !v[0][l] >> 14;
        let near = high.wrapping_sub(1) & !high & (!v[0][l] & 0x3fff).wrapping_sub(FOLD);
        let over = (near >> 63 ^ zero).wrapping_neg();
        let a = v[0][l] ^ (over & (v[0][l] ^ spare[0][l]));
        let b = v[1][l] ^ (over & (v[1][l] ^ spare[1][l]));
        let c = v[2][l] ^ (over & (v[2][l] ^ spare[2][l]));
        let (pieces, weight) = ([a & 0xffff_ffff, a >> 32, b & 0xffff_ffff, b >> 32, c & 15], x[l] & 0xffff);
        for k in 0..5 {
            sums[k][l] = sums[k][l].wrapping_add(pieces[k]);
            sums[5 + k][l] = sums[5 + k][l].wrapping_add(pieces[k].wrapping_mul(weight));
        }
    }
}

/// The residue of five sums of pieces over all lanes. Each total lies below 2^55.
fn joined<const L: usize>(sums: &[[u64; L]]) -> Zq {
    let mut s = [0u64; 5];
    for k in 0..5 {
        for l in 0..L {
            s[k] = s[k].wrapping_add(sums[k][l]);
        }
    }
    let low = (s[0] as u128).wrapping_add((s[1] as u128) << 32).wrapping_add((s[2] as u128) << 64);
    let high = s[3].wrapping_add(s[4] << 32);
    let (low, carry) = low.overflowing_add(((high & 0xffff_ffff) as u128) << 96);
    Zq::from_words(low, (high >> 32).wrapping_add(carry as u64))
}

/// For each place, the sum of the residues of all leaves of a level, and their sum with the indices as weights. Word 0
/// of a stream is the spare, and place p reads word p + 1.
fn add_leaves<const L: usize>(
    level: &Level,
    four: &mut Sponges<L>,
    label: &Prefix,
    sums: &mut [[u64; L]],
    plain: &mut [Zq],
    weighted: &mut [Zq],
) {
    let (n, count, zero) = (1 << level.level, plain.len(), black_box(0));
    sums.fill([0; L]);
    let mut p = 0;
    while p < n {
        let x = level.start(four, label, p);
        let spare = value(&four.state, 0);
        for i in 1..count + 1 {
            if i % 8 == 0 {
                four.next();
            }
            add(&mut sums[10 * (i - 1)..10 * i], &value(&four.state, i % 8), &spare, &x, zero);
        }
        p += L;
    }
    // A tree of fewer than L leaves leaves lanes idle.
    for k in 0..sums.len() {
        for l in n..L {
            sums[k][l] = 0;
        }
    }
    for i in 0..count {
        (plain[i], weighted[i]) = (joined(&sums[10 * i..10 * i + 5]), joined(&sums[10 * i + 5..10 * i + 10]));
    }
}

fn zeros(count: usize) -> Secret<Vec<Zq>> {
    Secret::new(vec![Zq::ZERO; count])
}

/// [grower_sums] on L lanes.
pub fn grower_sums_on<const L: usize>(
    names: &Names,
    label: &Prefix,
    depth: usize,
    roots: &[Node],
    count: usize,
) -> [Secret<Vec<Zq>>; 2] {
    ct::wiped!(WIPE, {
        let (mut level, mut four) = (Level::new(depth), Sponges::<L>::empty());
        let mut sums = Zeroizing::new(vec![[0u64; L]; 10 * count]);
        let (mut u, mut tags) = (zeros(roots.len() * count), zeros(roots.len() * count));
        for c in 0..roots.len() {
            level.of_root(&mut four, names, depth, c, &roots[c]);
            let at = c * count..(c + 1) * count;
            add_leaves(&level, &mut four, label, &mut sums, &mut u[at.clone()], &mut tags[at]);
        }
        [u, tags]
    })
}

/// [holder_sums] on L lanes. The stream at place 0 has the weight digit - digit.
pub fn holder_sums_on<const L: usize>(
    names: &Names,
    label: &Prefix,
    depth: usize,
    held: &Punctured,
    count: usize,
) -> Secret<Vec<Zq>> {
    ct::wiped!(WIPE, {
        let (mut level, mut four) = (Level::new(depth), Sponges::<L>::empty());
        let mut sums = Zeroizing::new(vec![[0u64; L]; 10 * count]);
        let (mut out, mut weighted) = (zeros(held.digits.len() * count), zeros(count));
        for c in 0..held.digits.len() {
            level.of_path(&mut four, names, depth, c, held);
            add_leaves(
                &level,
                &mut four,
                label,
                &mut sums,
                &mut out[c * count..(c + 1) * count],
                &mut weighted,
            );
            let digit = Zq::from_u64(held.digits[c] as u64);
            for p in 0..count {
                out[c * count + p] = digit * out[c * count + p] - weighted[p];
            }
        }
        out
    })
}

/// For each tree c and place p below count, at c count + p: u, the sum of the residues of all leaves, and the tag,
/// their sum with the weights x.
pub fn grower_sums(
    names: &Names,
    label: &Prefix,
    depth: usize,
    roots: &[Node],
    count: usize,
) -> [Secret<Vec<Zq>>; 2] {
    grower_sums_on::<LANES>(names, label, depth, roots, count)
}

/// The same for a holder: the sum with the weights digit - x. Time and addresses show no digit.
pub fn holder_sums(
    names: &Names,
    label: &Prefix,
    depth: usize,
    held: &Punctured,
    count: usize,
) -> Secret<Vec<Zq>> {
    holder_sums_on::<LANES>(names, label, depth, held, count)
}

/// For tests: the nodes beside the path to a leaf, from the top.
#[cfg(feature = "lab")]
pub fn path(names: &Names, depth: usize, tree: usize, root: &Node, digit: u16) -> Vec<u8> {
    let (mut node, mut both, mut out) = (*root, [0u8; 64], Vec::new());
    for l in 0..depth {
        names.node.squeeze(head(tree, l, digit as u64 >> (depth - l)), &node, &mut both);
        let side = (digit >> (depth - 1 - l) & 1) as usize;
        node.copy_from_slice(&both[32 * side..32 * side + 32]);
        out.extend_from_slice(&both[32 - 32 * side..64 - 32 * side]);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The residue that one word gives beside a spare, and the same with the weight 2,047.
    fn taken(word: (u128, u64), spare: (u128, u64)) -> (Zq, Zq) {
        let (mut block, mut sums) = ([[0u64; 1]; 25], [[0u64; 1]; 10]);
        for (j, w) in [(0, spare), (5, word)] {
            (block[2 * j], block[2 * j + 1]) = ([w.0 as u64], [(w.0 >> 64) as u64]);
            block[16][0] |= w.1 << (4 * j);
        }
        block[16][0] |= 0xabcd << 40 | 7 << 4 | 9 << 24;
        add(&mut sums, &value(&block, 5), &value(&block, 0), &[2047], 0);
        (joined(&sums[..5]), joined(&sums[5..]))
    }

    #[test]
    fn a_word_of_q_or_more_takes_the_spare() {
        let (q, spare) = (0u128.wrapping_sub(FOLD as u128), (0x1234_5678_9abc_def0 << 60 | 99, 6));
        let kept =
            [(q - 1, 15), (u128::MAX, 14), (u128::MAX, 7), (0, 0), (q - (1 << 14), 15), (q - (1 << 64), 15)];
        let more =
            [(u128::MAX >> 1, 15), (u128::MAX - (1 << 63), 15), (u128::MAX - (1 << 14), 15), (1 << 127, 8)];
        let both = |w: (u128, u64)| (Zq::from_words(w.0, w.1), Zq::from_words(w.0, w.1) * Zq::from_u64(2047));
        for w in kept.into_iter().chain(more) {
            assert!(taken(w, spare) == both(w), "{w:?}");
        }
        for w in [(q, 15), (q + 1, 15), (u128::MAX, 15)] {
            assert!(taken(w, spare) == both(spare), "{w:?}");
            assert!(taken(w, (q + 5, 15)).0 == Zq::from_u64(5));
        }
    }

    #[test]
    fn pieces_that_pass_128_bits_carry() {
        let two = |k: u32| Zq::from_big(moulin_mpc::ring::I192::pow2(k));
        let due = two(104) + Zq::from_u64(0xffff_ffff) * two(96);
        assert!(joined(&[[0], [0], [1 << 40], [0xffff_ffff], [0]]) == due);
    }

    #[test]
    fn sums_of_the_largest_words_do_not_wrap() {
        let (word, mut sums) = ([[u64::MAX - FOLD; 4], [u64::MAX; 4], [15; 4]], [[0u64; 4]; 10]);
        for _ in 0..512 {
            add(&mut sums, &word, &word, &[2047; 4], 0);
        }
        assert!(
            joined(&sums[..5]) == -Zq::from_u64(2048) && joined(&sums[5..]) == -Zq::from_u64(2048 * 2047)
        );
    }
}
