//! Premises of the Lean ties, played against the layouts of this crate, chain-locked and chain-prepared (lean/LAWS.md).
use bytes::Bytes;
use chain_prepared::{Announced, fields::Certificate};
use chain_relay::{Layout, Lists};
use chain_sim::forms::Cut;
use commonware_codec::Encode;
use harness::seed::fixed;

const SIGNATURE: usize = 3_309;
const SIZES: [usize; 8] = [1, 4, 7, 25, 128, 1_024, 1_025, 65_536];

fn number(label: &str, index: u64) -> usize {
    u32::from_le_bytes(fixed(label, index)) as usize
}

fn bytes(index: u64, length: usize) -> Vec<u8> {
    fixed::<64>("bytes", index).into_iter().cycle().take(length).collect()
}

/// The head of a list of the first count members.
fn head(n: usize, width: usize, count: usize) -> Vec<u8> {
    let bits = (0..n.div_ceil(8)).map(|at| (0xff_u16 >> (8 * (at + 1)).saturating_sub(count).min(8)) as u8);
    (n as u64).to_be_bytes()[8 - width..].iter().copied().chain(bits).collect()
}

fn prepared() -> [Announced; 4] {
    [Announced::of::<9>(), Announced::of::<13>(), Announced::of::<22>(), Announced::of::<34>()]
}

/// Bodies in the forms that the layouts read, for a quorum and for all, each also cut, longer and with a changed byte.
/// Only the lists of Ed25519 hold more than 1,024 signers.
fn bodies(n: usize) -> Vec<Vec<u8>> {
    let mut whole = vec![vec![], vec![2], bytes(0, 3_358), bytes(1, 70_000)];
    for count in [n - (n - 1) / 3, n].map(|count| count.min(1_024)) {
        let (list, signatures) = (head(n, 2, count), bytes(2, count * SIGNATURE));
        let mut voters = [0; 16];
        (0..count.min(128)).for_each(|i| voters[i / 8] |= 1 << (i % 8));
        let side = |seed, fields| Certificate { seed, voters, fields, ..Default::default() }.encode();
        for part in prepared().map(|layout| layout.part_len()) {
            let parts = bytes(3, count * part);
            whole.push([&side(Some([7; 32]), Bytes::new())[..], &list, &parts].concat());
            whole.push([&side(None, Bytes::new())[..], &list, &parts].concat());
        }
        whole.push([&side(None, Bytes::new())[..], &list, &signatures].concat());
        whole.push([&side(Some([7; 32]), vec![255; 32 * count].into())[..], &list, &signatures].concat());
        for before in [&[][..], &[0], &[1], &[9; 48], &[9; 96]] {
            whole.push([before, &list].concat());
            whole.push([before, &list, &signatures].concat());
            whole.push([before, &list, &signatures, &signatures[..SIGNATURE]].concat());
        }
    }
    whole.extend([n - (n - 1) / 3, n].map(|count| [head(n, 8, count), bytes(4, 64 * count)].concat()));
    let changed = |(k, body): (u64, &Vec<u8>)| {
        let (mut other, at) = (body.clone(), number("place", k) % body.len().clamp(1, 80));
        other.get_mut(at).into_iter().for_each(|byte| *byte ^= 1 << (k % 8));
        let cut = body[..number("cut", k) % (body.len() + 1)].to_vec();
        [body.clone(), other, cut, [body, &[0][..]].concat()]
    };
    (0..).zip(&whole).flat_map(changed).collect()
}

/// The layouts of all forms of the simulator, which hand over to Lists, to Announced and to the Cut of chain-locked.
fn layouts() -> Vec<Cut> {
    let after = |bytes| Cut::Fixed(Lists { before: bytes, offset: bytes, ..Lists::ML_DSA_65 });
    let fixed = [Cut::Fixed(Lists::ED25519), after(0), after(48), after(96), Cut::Locked];
    fixed.into_iter().chain(prepared().map(Cut::Prepared)).collect()
}

/// Runs a call on all bodies. Each layout must give an answer on some of them. The test takes both lengths.
fn bounded(call: impl Fn(&Cut, usize, &[u8]) -> Option<usize>, holds: impl Fn(usize, usize) -> bool) {
    let mut answers = vec![0; layouts().len()];
    for (n, bodies) in SIZES.map(|n| (n, bodies(n))) {
        for (i, layout) in layouts().iter().enumerate() {
            for body in &bodies {
                let Some(length) = call(layout, n, body) else { continue };
                assert!(holds(body.len(), length), "{layout:?} {n}: {length} from {}", body.len());
                answers[i] += 1;
            }
        }
    }
    assert!(answers.iter().all(|&count| count > 0), "{answers:?}");
}

/// Refine.ChainRelay.Spec.Layout.Sane, arrange: at most 2^40 bytes from fewer than 2^32. Here at most twice the input.
#[test]
fn law_sane_arrange() {
    bounded(|layout, n, body| Some(layout.arrange(n, body)?.len()), |from, to| to <= 2 * from);
}

/// The same premise, restore: at most 2^60 bytes from at most 2^50. Here at most four bytes more than the input.
#[test]
fn law_sane_restore() {
    bounded(|layout, n, body| Some(layout.restore(n, body)?.len()), |from, to| to <= from + 4);
}

/// The same premise, frame: at most 2^40 bytes from at most 2^40. Here no more than the input.
#[test]
fn law_sane_frame() {
    bounded(|layout, n, body| Some(layout.frame(n, body)?.len()), |from, to| to <= from);
}

/// The same premise, part: no longer than the signature, at each length up to 6,000 bytes under four first bytes.
#[test]
fn law_sane_part() {
    for layout in layouts() {
        let mut answers = 0;
        for (length, first) in (0..6_000).flat_map(|length| [0, 1, 2, 255].map(|first| (length, first))) {
            let found = layout.part(&vec![first; length]).map(<[u8]>::len);
            assert!(found.is_none_or(|found| found <= length), "{layout:?} {length}");
            answers += usize::from(found.is_some());
        }
        assert!(answers > 0);
    }
}
