//! The deals of a packed batch, section 2 of the packed form (Algorithms 1 and 2): the layout of the working,
//! output and full-degree mask deals, a dealer's corrections and offsets, the coordinator's sums and a
//! party's shares.
//!
//! All parties of S deal, with m - f outputs in each dealing. The working deal reaches S at degree f + k - 1.
//! The output deal reaches the signers W at degree f, modulo P and modulo q. The full-degree masks reach S at
//! degree m - 1. A dealer sends the coordinator its corrections and its offsets in one message of round 2.
//! The coordinator sends each party its sums, and keeps the sums of the offsets.
use std::sync::Arc;

use crate::End;
use crate::engine::Data;
use crate::engine::check::pieces;
use crate::field::{Fp, Fq, Scalar};
use crate::hash::draws_into;
use crate::link::{Link, Received};
use crate::packed::cover::cover;
use crate::packed::program::Layout as ProgramLayout;
use crate::packed::routes::Packing;
use crate::packed::sizes::PackedSizes;
use crate::packed::sums::{Layout, cover_sums_part};
use crate::packed::units::{OVER_256, mix_units};
use crate::prep::Running;
use crate::quorum::{Quorum, Side};
use crate::secret::Secret;
use crate::wire::{Field, Vector, len, read_values};

/// The number of groups of `width` values that hold `count` values.
fn per(count: usize, width: usize) -> usize {
    count.div_ceil(width)
}

/// The slot points: 0, then 129, 130 and on.
fn slot_points(k: usize) -> Vec<Fp> {
    let mut out = Vec::with_capacity(k);
    out.push(Fp::ZERO);
    for s in 1..k {
        out.push(Fp::small(128 + s as i64));
    }
    out
}

/// The deals of a packed batch, as `pack_field` lays them out.
#[derive(Clone)]
pub struct PackedDeals {
    /// The parties of S in rising order.
    parties: Vec<u8>,
    pub plain: Layout,
    pub kept: Layout,
    pub kept_q: Layout,
    pub covers: Layout,
    pub k: usize,
    /// The outputs of one dealing: m - f.
    pub width: usize,
    /// The dealings of mixing masks. They come first in the working deal, and their full-degree masks come
    /// first in the mask deal.
    pub mixing: usize,
    /// The full-degree mask dealings that unpack, after the mixing ones. Such dealing g takes as its target
    /// in slot s the value at 0 of output dealing k g + s.
    pub tied: usize,
    /// The unpacking masks that hide the masks x-hat of the rounding pairs, which come first among the
    /// unpacking masks; the count of signs; and the attempts of the batch.
    cx: usize,
    signs: usize,
    attempts: usize,
}

/// What a dealer made in the deal of a packed batch. It keeps this until it takes its shares.
pub struct Made {
    pub plain: Secret<Vec<Fp>>,
    pub kept: Secret<Vec<Fp>>,
    pub kept_q: Secret<Vec<Fq>>,
    pub covers: Secret<Vec<Fp>>,
}

/// A party's shares of all dealt values, in the order of the specification, with the counts that the programs
/// read. At the coordinator each part is empty, and at a helper `kept` and `kept_q` hold zeros.
pub struct PackedPoints {
    pub plain: Secret<Vec<Fp>>,
    pub kept: Secret<Vec<Fp>>,
    pub kept_q: Secret<Vec<Fq>>,
    pub covers: Secret<Vec<Fp>>,
    pub layout: ProgramLayout,
}

impl PackedDeals {
    /// The deals of a packed batch of `attempts` attempts over S, with signers W (`signers`) and these sizes.
    pub fn new(
        parties: &[u8],
        signers: &[u8],
        f: usize,
        k: usize,
        attempts: usize,
        sizes: &PackedSizes,
        candidates: usize,
    ) -> Self {
        let [k1, k2] = pieces(sizes.products);
        let width = parties.len() - f;
        let mixing = sizes.c * per(11 * attempts, width);
        let tied = per(sizes.cx + 242 * sizes.groups, width);
        let plain =
            Layout::new(parties, parties, f + k - 1, width, width * mixing + sizes.signs + sizes.masks + 24);
        let rest = 2856 + 256 * attempts + 16 * k1 + 16 * k2;
        let kept = Layout::new(parties, signers, f, width, width * k * tied + rest);
        let kept_q = Layout::new(parties, signers, f, width, 2816 * candidates + 32);
        let covered = width * (mixing + tied) + sizes.signs + sizes.masks + 2 * sizes.groups;
        let covers = Layout::new(parties, parties, parties.len() - 1, width, covered);
        Self {
            parties: parties.to_vec(),
            plain,
            kept,
            kept_q,
            covers,
            k,
            width,
            mixing,
            tied,
            cx: sizes.cx,
            signs: sizes.signs,
            attempts,
        }
    }

    /// A dealer's corrections in the three parts, followed by its offsets, k - 1 for each full-degree mask
    /// dealing.
    pub fn entries_form(&self, dealer: u8) -> Vec<Vector> {
        vec![
            Vector::values(self.plain.entries(dealer)),
            Vector::values(self.kept.entries(dealer)),
            Vector::values_q(self.kept_q.entries(dealer)),
            Vector::values((self.k - 1) * self.covers.dealings()),
        ]
    }

    /// The coordinator's sums for a party in the three parts.
    pub fn sums_form(&self, party: u8) -> Vec<Vector> {
        vec![
            Vector::values(self.plain.sum_count(party)),
            Vector::values(self.kept.sum_count(party)),
            Vector::values_q(self.kept_q.sum_count(party)),
        ]
    }

    /// The length in bytes of a dealer's corrections and offsets.
    pub fn entry_bytes(&self, dealer: u8) -> usize {
        len(&self.entries_form(dealer))
    }

    /// A dealer's targets, k for each full-degree mask dealing. Mixing masks take the inverse Hadamard
    /// matrix, H/256, of the dealer's working values at the slots in the mixing dealings. Unpacking masks
    /// take its output values at 0, and the remaining masks take 0.
    pub fn ties(&self, plain_slots: &[Fp], kept_zero: &[Fp]) -> Secret<Vec<Fp>> {
        let k = self.k;
        let mut ties = Secret::new(vec![Fp::ZERO; k * self.covers.dealings()]);
        ties[..k * self.mixing].copy_from_slice(&plain_slots[..k * self.mixing]);
        mix_units(k, &mut ties[..k * self.mixing], OVER_256);
        ties[k * self.mixing..k * (self.mixing + self.tied)].copy_from_slice(&kept_zero[..k * self.tied]);
        ties
    }

    /// The counts that the programs read, the same at a party and at the coordinator.
    pub fn program_layout(&self) -> ProgramLayout {
        ProgramLayout {
            k: self.k,
            attempts: self.attempts,
            width: self.width,
            mixing: self.mixing,
            tied: self.tied,
            cx: self.cx,
            covers: self.covers.count(),
            plain: self.plain.count(),
            kept: self.kept.count(),
            signs: self.signs,
        }
    }
}

/// The corrections and offsets of all dealers in round 2, decoded as each message arrives. Each part holds
/// the values of all dealers in place order, as `sums_part` reads them, so that the coordinator keeps no
/// message once it has read it.
pub struct Decoded {
    plain: Vec<Fp>,
    kept: Vec<Fp>,
    kept_q: Vec<Fq>,
    told: Vec<Fp>,
}

impl Decoded {
    /// Room for the values of all dealers, each part in place order, with none read yet.
    pub fn room(deals: &PackedDeals) -> Self {
        let mut counts = [0; 4];
        for i in 0..deals.parties.len() {
            let form = deals.entries_form(deals.parties[i]);
            for v in 0..form.len() {
                counts[v] += form[v].count;
            }
        }
        let [plain, kept, kept_q, told] = counts;
        Self {
            plain: vec![Fp::ZERO; plain],
            kept: vec![Fp::ZERO; kept],
            kept_q: vec![Fq::ZERO; kept_q],
            told: vec![Fp::ZERO; told],
        }
    }
}

/// Reads the message of the dealer at place `i` into its places among all dealers' values.
pub fn decode_entry(deals: &PackedDeals, i: usize, bytes: &[u8], dealt: &mut Decoded) {
    let mut starts = [0; 4];
    for before in 0..i {
        let form = deals.entries_form(deals.parties[before]);
        for v in 0..form.len() {
            starts[v] += form[v].count;
        }
    }
    let form = deals.entries_form(deals.parties[i]);
    let mut at = 0;
    for v in 0..form.len() {
        let (piece, count, start) = (&bytes[at..at + form[v].len()], form[v].count, starts[v]);
        at += form[v].len();
        if v == 2 {
            dealt.kept_q[start..start + count].copy_from_slice(&read_values::<Fq>(piece)[..count]);
        } else if v == 0 {
            dealt.plain[start..start + count].copy_from_slice(&read_values::<Fp>(piece)[..count]);
        } else if v == 1 {
            dealt.kept[start..start + count].copy_from_slice(&read_values::<Fp>(piece)[..count]);
        } else {
            dealt.told[start..start + count].copy_from_slice(&read_values::<Fp>(piece)[..count]);
        }
    }
}

/// The private sums for the parties at places p with p % parts == part, and the offset sums for the same
/// places, from the values that all dealers sent.
pub fn sums_part(deals: &PackedDeals, dealt: &Decoded, part: usize, parts: usize) -> (Vec<Vec<u8>>, Vec<Fp>) {
    let m = deals.parties.len();
    let mut private = Vec::with_capacity(m);
    for j in 0..m {
        let (party, mut out) = (deals.parties[j], Vec::new());
        if j % parts != part {
            private.push(out);
            continue;
        }
        let form = deals.sums_form(party);
        form[0].write_values(&mut out, &deals.plain.sums(party, &dealt.plain));
        form[1].write_values(&mut out, &deals.kept.sums(party, &dealt.kept));
        form[2].write_values(&mut out, &deals.kept_q.sums(party, &dealt.kept_q));
        private.push(out);
    }
    (
        private,
        cover_sums_part(&deals.parties, deals.width, deals.covers.count(), deals.k, &dealt.told, part, parts),
    )
}

/// The working place of mixing polynomial `p`, which is also the place of its full-degree mask. Polynomial i
/// of unit u lies in dealing c (u / width) + i at output u % width. So the c polynomials of a unit lie in c
/// consecutive dealings at one output, and `width` units share each group of c dealings.
pub fn mixing_at(width: usize, c: usize, p: usize) -> usize {
    width * (c * (p / c / width) + p % c) + p / c % width
}

/// The output place of slot `s` of an unpacking mask, as `hidden` reads it: mask width (mixing + g) + r hides
/// slot s of output dealing k g + s, output r.
pub fn hidden_place(width: usize, k: usize, mixing: usize, cover: usize, s: usize) -> usize {
    let (g, r) = (cover / width - mixing, cover % width);
    width * (k * g + s) + r
}

/// The deals of a packed batch of `attempts` attempts for the parties of this run.
pub fn of(quorum: &Quorum, attempts: usize) -> PackedDeals {
    let (parties, signers) = (quorum.points(Side::Old), quorum.points(Side::Signers));
    let sizes = PackedSizes::new(attempts, quorum.k);
    PackedDeals::new(
        &parties,
        &signers,
        quorum.f,
        quorum.k,
        attempts,
        &sizes,
        crate::audit::candidates(quorum.kind, attempts),
    )
}

/// The length in bytes of the message of the last party of S, which is the deal size that Test::TaskForm
/// checks. No party sends more: working corrections and offsets have the same count at every party, and a
/// party outside W sends one more output correction in each dealing than a signer.
pub fn entry_bytes(quorum: &Quorum, attempts: usize) -> usize {
    let parties = quorum.points(Side::Old);
    of(quorum, attempts).entry_bytes(parties[parties.len() - 1])
}

/// Reads the stream values of these pairs of places into rows of `count` values, one row for each pair in
/// turn, four streams at a time.
fn streams<F: Scalar>(
    link: &Link,
    label: &str,
    name: &[u8],
    pairs: &[[usize; 2]],
    count: usize,
) -> Secret<Vec<F>> {
    let modulus = F::MODULUS.to_le_bytes();
    let mut into = Secret::new(vec![F::ZERO; count * pairs.len()]);
    let mut first = 0;
    while first < pairs.len() {
        let last = if pairs.len() - first < 4 { pairs.len() } else { first + 4 };
        let (mut lanes, mut starts) = (Vec::with_capacity(last - first), Vec::with_capacity(last - first));
        for k in first..last {
            lanes.push(link.stream_of_two(label, pairs[k][0], pairs[k][1], name, &modulus));
            starts.push(count * (k - first));
        }
        draws_into(lanes, count, &mut into[count * first..count * last], &starts, &[true; 4][..last - first]);
        first = last;
    }
    into
}

/// The pairs from this place to each other place of a side, or from each of them to it.
fn pairs(quorum: &Quorum, side: Side, me: usize, from_me: bool) -> Vec<[usize; 2]> {
    let places = quorum.places(side);
    let mut out = Vec::with_capacity(places.end - places.start);
    for j in places.start..places.end {
        if j != me {
            out.push(if from_me { [me, j] } else { [j, me] });
        }
    }
    out
}

/// A dealer's part of the deal in round 2 of a packed batch: what it made, and its corrections and offsets as
/// bytes.
pub fn deal_packed(link: &Link, deals: &PackedDeals) -> (Made, Vec<u8>) {
    let (made, entry, _) = dealing(link, deals);
    (made, entry)
}

/// Does the work of `deal_packed`, and also returns the dealer's targets.
pub(super) fn dealing(link: &Link, deals: &PackedDeals) -> (Made, Vec<u8>, Secret<Vec<Fp>>) {
    let (quorum, me, party) = (&*link.quorum, link.place, link.party());
    let slots = slot_points(deals.k);
    let to_s = pairs(quorum, Side::Old, me, true);
    let to_w = pairs(quorum, Side::Signers, me, true);
    let w = streams::<Fp>(link, "point", b"plain", &to_s, deals.plain.dealings());
    let plain = deals.plain.tell(party, &w, &slots);
    drop(w);
    let w = streams::<Fp>(link, "point", b"kept", &to_w, deals.kept.dealings());
    let kept = deals.kept.tell(party, &w, &[Fp::ZERO]);
    drop(w);
    let w = streams::<Fq>(link, "point", b"kept", &to_w, deals.kept_q.dealings());
    let kept_q = deals.kept_q.tell(party, &w, &[]);
    drop(w);
    let ties = deals.ties(&plain.at, &kept.at);
    let z = streams::<Fp>(link, "deal", b"plain", &to_s, deals.covers.dealings());
    let covered = cover(&deals.parties, party, &z, &ties, &slots);
    drop(z);
    let form = deals.entries_form(party);
    let mut out = Vec::with_capacity(len(&form));
    form[0].write_values(&mut out, &plain.entries);
    form[1].write_values(&mut out, &kept.entries);
    form[2].write_values(&mut out, &kept_q.entries);
    form[3].write_values(&mut out, &covered.told);
    (Made { plain: plain.own, kept: kept.own, kept_q: kept_q.own, covers: covered.own }, out, ties)
}

/// A party's shares of each part, from its own values, the streams of the other dealers and the coordinator's
/// sums in its private part of the reply, and its shares of the full-degree masks.
pub fn take_packed(link: &Link, deals: &PackedDeals, made: &Made, sums: &[u8]) -> PackedPoints {
    let (quorum, me, party) = (&*link.quorum, link.place, link.party());
    let from_s = pairs(quorum, Side::Old, me, false);
    let form = deals.sums_form(party);
    let (first, second) = (form[0].len(), form[0].len() + form[1].len());
    let plain_sums = read_values::<Fp>(&sums[..first]);
    let kept_sums = read_values::<Fp>(&sums[first..second]);
    let kept_q_sums = read_values::<Fq>(&sums[second..second + form[2].len()]);
    let w = streams::<Fp>(link, "point", b"plain", &from_s, deals.plain.dealings());
    let plain = deals.plain.points(party, &made.plain, &w, &plain_sums[..form[0].count]);
    drop(w);
    // A helper holds no output shares, so it reads no output streams.
    let from_w = if deals.kept.receives(party) { from_s.clone() } else { Vec::new() };
    let w = streams::<Fp>(link, "point", b"kept", &from_w, deals.kept.dealings());
    let kept = deals.kept.points(party, &made.kept, &w, &kept_sums[..form[1].count]);
    drop(w);
    let w = streams::<Fq>(link, "point", b"kept", &from_w, deals.kept_q.dealings());
    let kept_q = deals.kept_q.points(party, &made.kept_q, &w, &kept_q_sums[..form[2].count]);
    drop(w);
    let z = streams::<Fp>(link, "deal", b"plain", &from_s, deals.covers.dealings());
    let covers = deals.covers.points(party, &made.covers, &z, &[]);
    PackedPoints { plain, kept, kept_q, covers, layout: deals.program_layout() }
}

/// The field of the deal of a packed batch: each party's corrections and offsets go to the coordinator, and
/// the coordinator sends each party its sums.
pub fn pack_field(quorum: &Quorum, deals: &Arc<PackedDeals>) -> Field {
    let parties = quorum.points(Side::Old);
    let (mut sent, mut private) = (Vec::with_capacity(parties.len()), Vec::with_capacity(parties.len()));
    for i in 0..parties.len() {
        sent.push(deals.entries_form(parties[i]));
        private.push(deals.sums_form(parties[i]));
    }
    Field::pack(Packing { sent, private, k: deals.k, deals: Some(deals.clone()), ..Default::default() })
}

/// Runs the deal of a packed batch in round 2, beside these fields and their data. Returns the party's
/// shares, which are empty at the coordinator, and what was received.
pub async fn exchange_packed_deal(
    role: &mut impl Running,
    attempts: usize,
    more: Vec<Field>,
    data: Data,
) -> Result<(PackedPoints, Received), End> {
    // One copy of the deals serves the steps and the field. The coordinator's replays of all parties share
    // one copy, since a replay holds the steps of many parties at once.
    let deals = match role.shared_deals() {
        Some(deals) => deals,
        None => Arc::new(of(role.quorum(), attempts)),
    };
    let mut fields = Vec::with_capacity(more.len() + 1);
    fields.push(pack_field(role.quorum(), &deals));
    fields.extend_from_slice(&more);
    let (made, entry) = packed_dealing(role, &deals);
    let mut all = Vec::with_capacity(data.len() + 1);
    all.push(entry);
    crate::prep::append(&mut all, data);
    let received = role.carry(fields, all).await?;
    let points = packed_taking(role, &deals, made, &received);
    Ok((points, received))
}

/// A party's own deal and its message in the deal's field. The coordinator deals nothing and leaves its
/// message empty.
fn packed_dealing(role: &impl Running, deals: &PackedDeals) -> (Option<Made>, Vec<u8>) {
    match role.link() {
        Some(link) => {
            let (made, entry) = clearing!(deal_packed(link, deals));
            (Some(made), entry)
        }
        None => (None, Vec::new()),
    }
}

/// A party's shares from what it made and its private part of the reply. The coordinator holds none.
fn packed_taking(
    role: &impl Running,
    deals: &PackedDeals,
    made: Option<Made>,
    received: &Received,
) -> PackedPoints {
    match made {
        Some(made) => match role.link() {
            Some(link) => clearing!(take_packed(link, deals, &made, received.private(0))),
            None => no_points(deals),
        },
        None => no_points(deals),
    }
}

/// The shares of a party that holds none, with the counts that the programs read.
fn no_points(deals: &PackedDeals) -> PackedPoints {
    PackedPoints {
        plain: Secret::new(Vec::new()),
        kept: Secret::new(Vec::new()),
        kept_q: Secret::new(Vec::new()),
        covers: Secret::new(Vec::new()),
        layout: deals.program_layout(),
    }
}
