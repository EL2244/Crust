//! Builds the tables `T` and `Kc` of the Boolean half from the slot circuit, as files of decision diagrams.
//! The tables are those of aggregate-inner-proof.md, section 8, and moraine-flat.md, section 4, says how the
//! flat forms use them.
use crate::boolean::slot_circuit;
use engine::boolean::circuit::Circuit;
use engine::boolean::circuit::Term;
use engine::boolean::circuit::WordExpr;
use engine::det::HashMap;

/// Encodes the reduced ordered decision diagram of a table as a file of little-endian 32-bit words.
///
/// `ones` lists the table's ones, bit `k` of an entry being coordinate `k`. An entry listed twice cancels, so a
/// place set by an even number of terms is 0. `order` lists the coordinates from the root's down.
fn diagram(ones: &[u64], order: &[usize]) -> Vec<u8> {
    // Each key lists the coordinates in `order`, the root's highest, so sorting groups every subtree.
    let mut keys: Vec<u64> = ones.iter().map(|x| order.iter().fold(0, |k, c| k << 1 | x >> c & 1)).collect();
    keys.sort_unstable();
    let mut level: Vec<(u64, u32)> = vec![];
    for k in keys {
        if level.last().is_some_and(|l| l.0 == k) {
            level.pop();
        } else {
            level.push((k, 1))
        }
    }
    // Ids 0 and 1 are the leaves; node i of the list has id i + 2.
    // The head holds the count of coordinates, then for each level from the leaves up its coordinate and its count
    // of new nodes, then the root's id.
    let (mut head, mut nodes) = (vec![order.len() as u32], Vec::<[u32; 2]>::new());
    for coordinate in order.iter().rev() {
        let (mut seen, before) = (HashMap::<[u32; 2], u32>::default(), nodes.len());
        let up = level.chunk_by(|a, b| a.0 >> 1 == b.0 >> 1).map(|pair| {
            let mut children = [0; 2];
            for (k, v) in pair {
                children[(k & 1) as usize] = *v
            }
            // A node with equal children is skipped, and equal nodes on one level are shared.
            let value = if children[0] == children[1] {
                children[0]
            } else {
                *seen.entry(children).or_insert_with(|| {
                    nodes.push(children);
                    nodes.len() as u32 + 1
                })
            };
            (pair[0].0 >> 1, value)
        });
        level = up.collect();
        head.extend([*coordinate as u32, (nodes.len() - before) as u32])
    }
    head.push(level.first().map_or(0, |x| x.1));
    head.iter().chain(nodes.as_flattened()).flat_map(|w| w.to_le_bytes()).collect()
}
/// The set bits of `m`, rising.
fn bits(m: u64) -> impl Iterator<Item = u64> {
    (0..64).filter(move |b| m >> b & 1 == 1)
}
/// The ones of `T` and of `Kc`, each a list that may repeat entries.
///
/// A row index has the bits (b': 6, c: 1, idx: 13), and a column index above it the bits (word: 13, bit: 6).
/// At `c = 0`, `idx = 8 g + e` names expression `e` of generic row `g`; at `c = 1`, `idx = 32 u + l` names input
/// `l` of unit `u`.
fn ones(c: &Circuit) -> (Vec<u64>, Vec<u64>) {
    let (mut terms, mut constants) = (vec![], vec![]);
    let mut put = |row: usize, x: &WordExpr| {
        let row = (row as u64) << 6;
        for t in &x.terms {
            match *t {
                // A rotation puts bit b of the word on bit b + rot of the expression.
                Term::Rot { word, mask, rot } => terms.extend(
                    bits(mask).map(|b| ((b + rot as u64) % 64) | row | (word as u64) << 20 | b << 33),
                ),
                // A spread puts one bit of the word on each set bit of the mask.
                Term::Spread { word, bit, mask } => {
                    terms.extend(bits(mask).map(|b| b | row | (word as u64) << 20 | (bit as u64) << 33))
                }
            }
        }
        constants.extend(bits(x.konst).map(|b| b | row))
    };
    for (g, r) in c.gen_rows.iter().enumerate() {
        for (e, x) in [&r.a1, &r.b1, &r.c1, &r.a2, &r.b2, &r.c2].into_iter().enumerate() {
            put(2 * (8 * g + e), x)
        }
    }
    for (u, unit) in c.units.iter().enumerate() {
        for (l, x) in unit.input.iter().enumerate() {
            put(1 + 2 * (32 * u + l), x)
        }
    }
    (terms, constants)
}
/// An order of the 39 coordinates of `T`, from the root's down.
///
/// `c` comes first, the bits of `idx` and of the word interleave with the word's moved by `shift`, and the two bit
/// positions interleave last. With `low` 1 the three low bits of `idx` sit just above the bit positions, with
/// `low` 2 just below `c`, and otherwise they interleave with the rest.
fn order(shift: i32, low: usize) -> Vec<usize> {
    let index = |k: i32| match low {
        1 if k < 3 => k - 300,
        2 if k < 3 => k + 800,
        _ => 4 * k + 1,
    };
    let mut by_weight = vec![(900, 6)];
    by_weight.extend((0..13).map(|k| (index(k), 7 + k as usize)));
    by_weight.extend((0..13).map(|j| (4 * (j - shift), 20 + j as usize)));
    by_weight.extend((0..6).flat_map(|k| [(4 * k - 399, k as usize), (4 * k - 400, 33 + k as usize)]));
    by_weight.sort_unstable();
    by_weight.into_iter().rev().map(|x| x.1).collect()
}
/// Returns the files of `T` and of `Kc`, in that order. `T` takes the shortest diagram among a few orders of coordinates.
pub fn slot_tables() -> [Vec<u8>; 2] {
    let (terms, constants) = ones(&slot_circuit().0);
    let orders = (-6..3).flat_map(|shift| (0..3).map(move |low| order(shift, low)));
    [
        orders.map(|o| diagram(&terms, &o)).min_by_key(Vec::len).unwrap(),
        diagram(&constants, &(0..20).rev().collect::<Vec<_>>()),
    ]
}
