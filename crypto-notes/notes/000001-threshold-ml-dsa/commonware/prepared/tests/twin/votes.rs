//! Fields, side certificates, kept seeds, leaders and parts in a second form, with iterators and closures,
//! from which the forms that translate to Lean derive. Both take the same honest, random and hostile inputs.

use super::*;
use crate::{codec, mocks, parts};
use chain_core::{SIGNATURE, list};
use varve::{Plan, field::packed_len, setup::TAIL};

mod alt {
    use super::super::{Certificate, KEPT, MOST, Prepared, Reads, Refusal, SET, Side, Value};
    use bytes::Bytes;
    use chain_core::{SIGNATURE, committee::faults, list};
    use commonware_codec::{Copying, Encode, EncodeSize, Read};
    use commonware_consensus::types::Round;
    use std::collections::BTreeMap;
    use varve::{
        Row, Voter,
        open::packed,
        setup::{WIDTH, place, set_bytes, set_of},
        wire::KEY,
    };

    fn len(p: &Prepared, j: u16) -> usize {
        match place(&p.table.head.dealers, j) {
            Some(_) => KEY,
            None => SET + KEY * (p.setup.f + 1),
        }
    }

    fn open(p: &Prepared, view: u64, row: &Row, voters: &[u16], fields: &[Vec<u8>]) -> Option<Value> {
        let (seed, value) = row.open_seed(&p.setup, &p.table.head, view, voters, fields)?;
        Some((seed, packed(&value[WIDTH..]).into()))
    }

    fn row(side: &Side, view: u64) -> Option<(&Prepared, &Row)> {
        match &side.reads {
            Reads::Table(p, _) => Some((p, p.table.rows.get(p.setup.plan.row(view)? - 1)?)),
            _ => None,
        }
    }

    pub fn field(size: usize, view: u64, keys: &[u8]) -> Option<Vec<u8>> {
        let mut out = [&view.to_be_bytes()[..], keys].concat();
        if out.len() > size {
            return None;
        }
        out.resize(size, 0);
        Some(out)
    }

    pub fn view(field: &[u8]) -> u64 {
        u64::from_be_bytes(field[..8].try_into().expect("a field has eight bytes"))
    }

    pub fn keys(field: &[u8], len: usize) -> Option<&[u8]> {
        let (keys, padding) = field[8..].split_at_checked(len)?;
        padding.iter().all(|byte| *byte == 0).then_some(keys)
    }

    pub fn fits(p: &Prepared, j: u16, voter: &Voter) -> bool {
        let (setup, head, row) = (&p.setup, &p.table.head, &p.table.rows[0]);
        voter.field(setup, head, row, 1).and_then(|field| row.check(setup, head, 1, j, &field)).is_some()
    }

    pub fn sign(side: &Side, size: usize, voter: Option<&Voter>, epoch: u64, view: u64) -> Option<Vec<u8>> {
        if epoch != side.epoch {
            return None;
        }
        let keys = row(side, view).and_then(|(p, row)| voter?.field(&p.setup, &p.table.head, row, view));
        field(size, view, &keys.unwrap_or_default())
    }

    pub fn passes(side: &Side, epoch: u64, round: u64, signer: u32, field: &[u8]) -> bool {
        let j = signer as usize + 1;
        if epoch != side.epoch || view(field) != round || j > side.members {
            return false;
        }
        let Some((p, row)) = row(side, view(field)) else {
            return matches!(side.reads, Reads::Nothing | Reads::Table(..)) && keys(field, 0).is_some();
        };
        let keys = keys(field, len(p, j as u16));
        keys.is_some_and(|keys| row.check(&p.setup, &p.table.head, view(field), j as u16, keys).is_some())
    }

    pub fn verify(side: &Side, epoch: u64, view: u64, certificate: &Certificate) -> Option<Option<Value>> {
        if epoch != side.epoch {
            return None;
        }
        let Some((p, row)) = row(side, view) else {
            let passes = matches!(side.reads, Reads::Unchecked) || *certificate == Certificate::default();
            return passes.then_some(None);
        };
        let voters = set_of(&certificate.voters, 0, p.setup.n)?;
        let mut rest = &certificate.fields[..];
        let mut fields = Vec::with_capacity(voters.len());
        for j in &voters {
            let (field, after) = rest.split_at_checked(len(p, *j))?;
            fields.push(field.to_vec());
            rest = after;
        }
        let (seed, tail) = open(p, view, row, &voters, &fields)?;
        if !rest.is_empty() || certificate.seed != Some(seed) || certificate.tail != tail {
            return None;
        }
        Some(Some((seed, tail)))
    }

    pub fn assemble(side: &Side, votes: &[(u32, Option<Bytes>)]) -> Result<(Certificate, u64), Refusal> {
        let mut held = BTreeMap::new();
        for (signer, field) in votes {
            let field = field.clone().ok_or(Refusal::Malformed(*signer))?;
            if *signer as usize >= side.members {
                return Err(Refusal::Unknown(*signer));
            }
            if held.insert(*signer as u16 + 1, field).is_some() {
                return Err(Refusal::Twice(*signer));
            }
        }
        let quorum = chain_core::committee::quorum(side.members);
        if held.len() < quorum {
            return Err(Refusal::Few(quorum as u32, held.len() as u32));
        }
        let view = held.values().next().map(|field| view(field)).ok_or(Refusal::Failed)?;
        let Some((p, row)) = row(side, view) else {
            return match side.reads {
                Reads::Unchecked => Err(Refusal::Failed),
                _ => Ok((Certificate::default(), view)),
            };
        };
        let mut voters: Vec<u16> = held.keys().copied().collect();
        voters.truncate(quorum);
        let fields: Option<Vec<Vec<u8>>> =
            voters.iter().map(|j| Some(keys(&held[j], len(p, *j))?.to_vec())).collect();
        let fields = fields.ok_or(Refusal::Failed)?;
        let (seed, tail) = open(p, view, row, &voters, &fields).ok_or(Refusal::Failed)?;
        let (voters, fields) = (set_bytes(&voters), fields.concat().into());
        Ok((Certificate { seed: Some(seed), tail, voters, fields }, view))
    }

    #[derive(Default)]
    pub struct Record {
        pub held: BTreeMap<Round, Value>,
        pub floor: Round,
        pub pinned: [Round; 2],
    }

    impl Record {
        pub fn put(&mut self, round: Round, value: Value) {
            let Record { held, floor, pinned } = self;
            held.insert(round, value);
            while held.len() > KEPT && held.keys().next().is_some_and(|first| first < floor) {
                held.pop_first();
            }
            if held.len() > MOST {
                let spare =
                    *held.keys().find(|at| *at != floor && !pinned.contains(at)).expect("many are held");
                held.remove(&spare);
            }
        }
    }

    pub fn elect(epoch: u64, view: u64, seed: Option<[u8; 32]>, n: u32) -> u32 {
        match seed {
            Some(seed) => (u128::from_be_bytes(seed[..16].try_into().unwrap()) % u128::from(n)) as u32,
            None => (epoch.wrapping_add(view) % u64::from(n)) as u32,
        }
    }

    fn cut(n: usize, bytes: &[u8]) -> Option<(Certificate, &[u8], usize, &[u8])> {
        let side = Certificate::read_cfg(&mut Copying(bytes), &n).ok()?;
        let (head, rest) = bytes[side.encode_size()..].split_at_checked(list::head(n))?;
        let signers = head.get(2..)?.iter().map(|byte| byte.count_ones() as usize).sum();
        Some((side, head, signers, rest))
    }

    fn long(n: usize) -> usize {
        16 + KEY * (faults(n) + 1)
    }

    pub fn before(n: usize, bytes: &[u8]) -> Option<usize> {
        let (side, ..) = cut(n, bytes)?;
        side.fields.is_empty().then_some(side.encode_size())
    }

    pub fn arrange(part: usize, n: usize, body: &[u8]) -> Option<Vec<u8>> {
        let (mut side, head, count, signatures) = cut(n, body)?;
        let signers = list::signers(n, count, &body[side.encode_size()..])?;
        let voters = set_of(&side.voters, 0, n)?.into_iter().map(|j| usize::from(j) - 1);
        if side.seed.is_some() && !voters.eq(signers) {
            return None;
        }
        let fields = std::mem::take(&mut side.fields);
        // The one rule taken from the crate: one long field for each place at which one could begin.
        let helped = |rest: &[u8]| {
            rest.len() >= long(n) && set_of(rest, 0, n).is_some_and(|set| set.len() == faults(n) + 1)
        };
        let starts = (0..fields.len()).step_by(16).filter(|at| helped(&fields[*at..])).count();
        if side.seed.is_some() && fields.len() != KEY * count + starts * (long(n) - KEY) {
            return None;
        }
        let (mut out, mut rest) = ([&side.encode()[..], head].concat(), &fields[..]);
        for signature in signatures.chunks(SIGNATURE) {
            let helped =
                rest.len() >= long(n) && set_of(rest, 0, n).is_some_and(|set| set.len() == faults(n) + 1);
            let (field, after) = rest.split_at(rest.len().min(if helped { long(n) } else { KEY }));
            let padding = part.checked_sub(field.len() + SIGNATURE)?;
            out.extend(field.iter().chain(&vec![0; padding]).chain(signature));
            rest = after;
        }
        Some(out)
    }

    pub fn restore(part: usize, n: usize, arranged: &[u8]) -> Option<Vec<u8>> {
        let (mut side, head, signers, parts) = cut(n, arranged)?;
        (parts.len() == signers * part).then_some(())?;
        let (mut fields, mut signatures) = (Vec::new(), Vec::with_capacity(signers * SIGNATURE));
        for one in parts.chunks(part) {
            let (field, signature) = one.split_at(part - SIGNATURE);
            let len = if field[KEY..].iter().any(|byte| *byte != 0) { long(n) } else { KEY };
            fields.extend(field.get(..len).filter(|_| side.seed.is_some()).unwrap_or_default());
            signatures.extend_from_slice(signature);
        }
        side.fields = fields.into();
        Some([&side.encode()[..], head, &signatures].concat())
    }
}

/// A small generator with a fixed start.
struct Coins(u64);

impl Coins {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let x = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }

    /// The bytes as they are, or with a changed, missing or added byte, or cut.
    fn spoil(&mut self, mut bytes: Vec<u8>, head: usize) -> Vec<u8> {
        let at = self.below(bytes.len().min(head).max(1));
        match self.below(9) {
            0 if !bytes.is_empty() => bytes[at] ^= 1 << self.below(8),
            1 if !bytes.is_empty() => drop(bytes.remove(at)),
            2 => bytes.insert(at, self.next() as u8),
            3 => bytes.truncate(self.below(bytes.len() + 1)),
            _ => {}
        }
        bytes
    }
}

const N: usize = 7;
const SIZE: usize = 8 + SET + KEY * 3;

/// A table with a late party, a keyed view and spare rows, its voters, and the three kinds of halves.
fn world() -> (Arc<Prepared>, Vec<Option<Arc<Voter>>>, [Side; 3]) {
    let plan = Plan { spare: 2, first: 2, count: 1, ..Plan::plain(3) };
    let (prepared, identities, joins) = mocks::table(N as u16, plan, &[3], 5);
    let voter = |(j, me)| mocks::voter(&prepared, &joins, j, me).map(Arc::new);
    let voters = (1..).zip(&identities).map(voter).collect();
    let prepared = Arc::new(prepared);
    let side = |reads| Side { epoch: 4, members: N, reads };
    let sides = [side(Reads::table(prepared.clone())), side(Reads::Nothing), side(Reads::Unchecked)];
    (prepared, voters, sides)
}

/// Counts inputs that pass, or gives the step where the forms differ. The second takes `shift` more members.
fn votes(shift: usize) -> Result<[usize; 4], usize> {
    let ((prepared, voters, sides), mut coins, mut seen) = (world(), Coins(1), [0; 4]);
    for step in 0..600 {
        let lib = &sides[[0, 0, 0, 0, 1, 2][coins.below(6)]];
        let alt = Side { members: lib.members + shift, ..lib.clone() };
        let (epoch, view) = (4 + u64::from(coins.below(12) == 0), coins.below(8) as u64);
        let mut all = Vec::new();
        for _ in 0..6 + coins.below(8) {
            let i = coins.below(N);
            let voter = if coins.below(20) > 0 { &voters[i] } else { &None };
            let size = if coins.below(40) > 0 { SIZE } else { 8 + KEY };
            let field = lib.sign(size, voter, epoch, view);
            let other = voters[coins.below(N)].as_ref().unwrap();
            let mut same = field == alt::sign(&alt, size, voter.as_deref(), epoch, view)
                && prepared.fits(i as u16 + 1, other) == alt::fits(&prepared, i as u16 + 1, other);
            let mut field = field.unwrap_or(vec![0; SIZE]);
            if coins.below(25) == 0 {
                let at = coins.below(field.len());
                field[at] ^= 1;
            }
            let signer = if coins.below(30) > 0 { i } else { coins.below(N + 2) } as u32;
            let passes = lib.passes(epoch, view, signer, &field);
            let len = coins.below(SIZE);
            same &= passes == alt::passes(&alt, epoch, view, signer, &field)
                && view_of(&field) == alt::view(&field)
                && ends_at(&field, len) == alt::keys(&field, len).is_some();
            if !same {
                return Err(step);
            }
            seen[0] += usize::from(passes);
            if coins.below(40) == 0 || all.iter().all(|(other, _)| *other != signer) {
                all.push((signer, (coins.below(40) > 0).then(|| Bytes::from(field))));
            }
        }
        let made = lib.assemble(&all);
        if made != alt::assemble(&alt, &all) {
            return Err(step);
        }
        let Ok((mut certificate, view)) = made else { continue };
        seen[1] += 1;
        match coins.below(10) {
            0 => certificate.seed = Some([1; 32]),
            1 => certificate.seed = None,
            2 => certificate.tail = coins.spoil(certificate.tail.to_vec(), 400).into(),
            3 => certificate.voters[coins.below(2)] ^= 1 << coins.below(8),
            4 => certificate.fields = coins.spoil(certificate.fields.to_vec(), 400).into(),
            _ => {}
        }
        for side in &sides {
            let opened = side.verify(epoch, view, &certificate);
            if opened != alt::verify(side, epoch, view, &certificate) {
                return Err(step);
            }
            seen[2] += usize::from(matches!(opened, Some(Some(_))));
            seen[3] += usize::from(opened.is_none());
        }
    }
    Ok(seen)
}

#[test]
fn both_forms_of_votes_agree() {
    let seen = votes(0).unwrap();
    assert!(seen[0] > 900 && seen[1] > 60 && seen[2] > 15 && seen[3] > 40, "{seen:?}");
    assert!(votes(1).is_err());
}

/// A side certificate within the bounds of the codec, and the signers that it names.
fn side(coins: &mut Coins) -> (Certificate, Vec<usize>) {
    let who: Vec<usize> = (0..N).filter(|_| coins.below(5) > 0).collect();
    let mut fields = Vec::new();
    for _ in 0..who.len().min(5 + coins.below(3)) {
        if coins.below(4) == 0 && fields.len() + 112 <= max_fields(N) - 4 * KEY {
            fields.extend(set_bytes(&[1, 2 + coins.below(3) as u16, 7]));
            fields.extend(if coins.below(6) > 0 { coins.bytes(96) } else { vec![0; 96] });
        } else {
            fields.extend(coins.bytes(KEY));
        }
    }
    let voters = set_bytes(&who.iter().map(|i| *i as u16 + 1).collect::<Vec<_>>());
    let tail = [0, packed_len(TAIL)][coins.below(2)];
    let side =
        Certificate { seed: Some([7; 32]), tail: coins.bytes(tail).into(), voters, fields: fields.into() };
    (if coins.below(6) > 0 { side } else { Certificate::default() }, who)
}

fn orders(shift: usize) -> Result<[usize; 3], usize> {
    let (mut coins, mut seen) = (Coins(2), [0; 3]);
    for step in 0..3000 {
        let (side, who) = side(&mut coins);
        let part = SIZE - 8 + SIGNATURE - [0, 0, 0, 64][coins.below(4)];
        let signatures = coins.bytes(who.len() * SIGNATURE);
        let body = [codec::encoded(&side), list::encode_head(N, &who).unwrap(), signatures].concat();
        let body = coins.spoil(body, 800);
        let arranged = parts::arrange(part, N, &body);
        if arranged != alt::arrange(part + shift, N, &body)
            || parts::before(N, &body) != alt::before(N, &body)
        {
            return Err(step);
        }
        let arranged = coins.spoil(arranged.unwrap_or(body.clone()), 4000);
        let restored = parts::restore(part, N, &arranged);
        if restored != alt::restore(part, N, &arranged)
            || parts::before(N, &arranged) != alt::before(N, &arranged)
        {
            return Err(step);
        }
        seen[0] += usize::from(restored.as_ref() == Some(&body));
        seen[1] += usize::from(restored.is_none());
        seen[2] += usize::from(parts::before(N, &arranged).is_some());
    }
    Ok(seen)
}

#[test]
fn both_forms_of_parts_agree() {
    let seen = orders(0).unwrap();
    assert!(seen.iter().all(|count| *count > 100), "{seen:?}");
    assert!(orders(1).is_err());
}

/// A dealer's key that reads as a set of helpers, ahead of a missing voter, would shift the parts off their votes.
#[test]
fn keys_that_look_like_helpers_travel_whole() {
    let body = |first: [u8; 16]| {
        let fields = [&first[..], &[9; 16], &set_bytes(&[1, 3]), &[200; 64], &[201; 32]].concat().into();
        let side =
            Certificate { seed: Some([7; 32]), voters: set_bytes(&[1, 2, 3]), fields, ..Default::default() };
        [codec::encoded(&side), list::encode_head(4, &[0, 1, 2]).unwrap(), vec![5; 3 * SIGNATURE]].concat()
    };
    let part = SET + 2 * KEY + SIGNATURE;
    let honest = parts::arrange(part, 4, &body([201; 16])).unwrap();
    assert_eq!(parts::restore(part, 4, &honest), Some(body([201; 16])));
    assert_eq!(parts::arrange(part, 4, &body(set_bytes(&[1, 2]))), None);
}

/// What the proofs take from the library's codec: it reads just the encodings of certificates within the bounds.
#[test]
fn the_codec_reads_just_its_own_encodings() {
    let (mut coins, mut refused) = (Coins(3), 0);
    let length = |n: usize| if n < 128 { vec![n as u8] } else { vec![n as u8 | 128, (n >> 7) as u8] };
    for _ in 0..20_000 {
        let (side, _) = side(&mut coins);
        let seed = side.seed.map_or(vec![0], |seed| [&[1], &seed[..]].concat());
        let (tail, fields) = (length(side.tail.len()), length(side.fields.len()));
        let bytes = [&seed[..], &tail, &side.tail, &side.voters, &fields, &side.fields].concat();
        assert_eq!(codec::encoded(&side), bytes);
        let longer = [&bytes[..], &coins.bytes(3)].concat();
        assert_eq!(codec::first(N, &longer), Some((side, bytes.len())));
        let spoiled = coins.spoil(longer, 400);
        match codec::first(N, &spoiled) {
            Some((read, size)) => {
                assert_eq!(codec::encoded(&read), spoiled[..size]);
                assert!(read.tail.len() <= packed_len(TAIL) && read.fields.len() <= max_fields(N));
            }
            None => refused += 1,
        }
    }
    assert!(refused > 1000);
    let long = |tail, fields| Certificate {
        tail: vec![0; tail].into(),
        fields: vec![0; fields].into(),
        ..Default::default()
    };
    for side in [long(packed_len(TAIL) + 1, 0), long(0, max_fields(N) + 1)] {
        assert_eq!(codec::first(N, &codec::encoded(&side)), None);
    }
    let most = codec::encoded(&long(packed_len(TAIL), max_fields(N)));
    assert_eq!(codec::first(N, &most), Some((long(packed_len(TAIL), max_fields(N)), most.len())));
    // A length with a needless byte is refused.
    assert_eq!(codec::first(N, &[&[0, 128, 0][..], &[0; 17]].concat()), None);
}

#[test]
fn both_forms_keep_the_same_seeds_and_name_the_same_leaders() {
    use commonware_consensus::types::{Epoch, Round, View};
    let round = |(epoch, view): At| Round::new(Epoch::new(epoch), View::new(view));
    let (mut coins, mut lib, mut alt, mut full) = (Coins(4), Record::default(), alt::Record::default(), 0);
    for step in 0..150_000u64 {
        let at = (step / 120_000, step.saturating_sub(coins.below(300) as u64));
        match coins.below(if step < 5000 { 40 } else { 30_000 }) {
            0 if step < 5000 || step > 110_000 => (lib.floor, alt.floor) = (at, round(at)),
            1 => (lib.tested, alt.pinned[0]) = (at, round(at)),
            2 => (lib.built, alt.pinned[1]) = (at, round(at)),
            _ => {
                lib.put(at, ([step as u8; 32], Bytes::new()));
                alt.put(round(at), ([step as u8; 32], Bytes::new()));
            }
        }
        full += usize::from(lib.held.len() == MOST);
        assert_eq!(lib.held.len(), alt.held.len());
        if step % 997 == 0 {
            assert!(
                lib.held
                    .iter()
                    .map(|(at, value)| (round(*at), value))
                    .eq(alt.held.iter().map(|(at, v)| (*at, v)))
            );
        }
        let (seed, n) =
            (coins.bytes(32).try_into().ok().filter(|_| step % 2 == 0), 1 + coins.below(200) as u32);
        let (epoch, view) = (coins.next(), coins.next());
        assert_eq!(elect(epoch, view, &seed, n), alt::elect(epoch, view, seed, n));
    }
    assert!(full > 1000, "{full}");
}
