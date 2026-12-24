//! A dealer and ideal kits, for the crate's own tests.
use crate::describe::Description;
use crate::frame::h;
use crate::group::{Group, matrix};
use crate::link::{Link, places};
use crate::piece::{image, piece};
use crate::pool::{Kit, Pool};
use crate::seen::Seen;
use crate::wipe::Wiped;
use crate::{Form, Parties, Row, Signer, describe, sets};
use harness::seed::fixed;

/// A description with stand-ins for identity keys.
pub(crate) fn description(form: Form, row: u8, t: u8, n: usize, team: Parties) -> Description {
    let keys: Vec<Vec<u8>> = (0..n).map(|i| vec![i as u8; crate::ext::IDENTITY]).collect();
    Description::read(&describe(form, &Row::find(row).unwrap(), t, team, b"lab", &keys)).unwrap()
}
/// The group and the signers of a dealt key, with no key check.
pub(crate) fn deal(d: &Description, label: &str) -> (Group, Vec<Signer>) {
    let (terms, rho, sid, gid) = (&d.terms, fixed(label, 0), fixed(label, 1), fixed(label, 2));
    let seed = |c: Parties| fixed::<32>(label, 100 + u64::from(c));
    let a = matrix(&rho).unwrap();
    let images =
        || terms.blocks.iter().map(|&c| image(&a, &piece(terms, &seed(c), &sid, c).unwrap()).0.to_vec());
    let group = || Group::new(terms, &d.did, &gid, &rho, &sid, Vec::new(), images().collect()).unwrap();
    let signer = |i: u16| {
        let held = sets::without(&terms.blocks, i);
        let key = |l: u16| h(terms.form, b"lab").part(&gid).word(i.min(l)).word(i.max(l)).secret();
        Signer {
            g: group(),
            i,
            keys: (1..=terms.n).map(key).collect(),
            seeds: Wiped::new(held.iter().flat_map(|&c| seed(c)).collect()),
            pieces: held.iter().map(|&c| piece(terms, &seed(c), &sid, c).unwrap()).collect(),
            held,
            _fill: [0; _],
        }
    };
    (group(), (1..=terms.n).map(signer).collect())
}

/// The number E of an ideal kit: the least of hi and a geometric number of ratio 2^(-1 / 2^g).
fn geometric(row: &Row, word: u64) -> u32 {
    let u = ((word >> 11) as f64 + 0.5) / (1u64 << 53) as f64;
    ((-u.log2() * f64::from(1 << row.g)) as u32).min(row.circle() as u32 - 1 - row.lo())
}
/// An ideal kit: the masks and the pieces of the verdict bits of the three groups.
fn kit(row: &Row, label: &str, n: u16) -> ([u8; 3], [u128; 3]) {
    let (b, size): ([u8; 48], _) = (fixed(&format!("{label}/kit"), n.into()), row.circle() as u32);
    let masks = [0, 1, 2].map(|g| (u32::from(b[g]) % size) as u8);
    let top = geometric(row, u64::from_le_bytes(b[8..16].try_into().unwrap())) + row.lo();
    let from: u32 = masks.iter().map(|&x| u32::from(x)).sum();
    let bits: u128 = (0..size).map(|v| u128::from((v + 3 * size - from) % size <= top) << v).sum();
    let piece = |at: usize| u128::from_le_bytes(b[at..at + 16].try_into().unwrap()) >> (128 - size);
    (masks, [piece(16), piece(32), bits ^ piece(16) ^ piece(32)])
}
/// The pools of a set by place, with ideal kits and no rounds, and their public record. signers holds all parties.
pub(crate) fn ideal(signers: &[Signer], s: Parties, j: u16, kits: u16, label: &str) -> (Vec<Pool>, Seen) {
    let terms = &signers[0].g.terms;
    let (list, pid, three) = (places(terms, s), fixed::<64>(label, 200), terms.form == Form::Three);
    let pool = |at: usize| {
        let p = &signers[usize::from(list[at]) - 1];
        let (next, back) = ((at + 1) % 3, (at + 2) % 3);
        let own = |n| {
            let (mask, bits) = kit(&terms.row, label, n);
            Kit { mask: [mask[at], mask[back]], bits: [bits[at], bits[back]] }
        };
        Pool {
            gid: p.g.gid,
            i: p.i,
            pid,
            set: s,
            places: list.clone(),
            at,
            toss: if three { fixed(label, 201) } else { pid },
            links: if three {
                vec![Link::new(p, list[next], &pid), Link::new(p, list[back], &pid)]
            } else {
                vec![Link::new(p, list[at ^ 1], &pid)]
            },
            shares: if three {
                vec![p.triple(s, list[back]), p.triple(s, list[next])]
            } else {
                vec![p.scaled()]
            },
            attempts: j,
            next: 0,
            common: if three { p.common(&pid, s) } else { Wiped::new([0; 32]) },
            kits: Wiped::new(if three { (0..kits).map(own).collect() } else { Vec::new() }),
            counter: 0,
            link: None,
            taken: [0; 32],
        }
    };
    let seen = Seen {
        gid: signers[0].g.gid,
        pid,
        set: s,
        places: list.clone(),
        attempts: j,
        kits: if three { kits } else { 0 },
    };
    ((0..list.len()).map(pool).collect(), seen)
}

/// Whether no two of these values are equal.
pub(crate) fn distinct<T: PartialEq>(values: &[T]) -> bool {
    (0..values.len()).all(|a| !values[..a].contains(&values[a]))
}
/// Whether x stands anywhere in b.
pub(crate) fn shows(b: &[u8], x: &[u8]) -> bool {
    b.windows(x.len()).any(|y| y == x)
}
