//! Rows of helpers, shares of signers and sums of the coordinator.
use crate::Abort;
use crate::batch::Made;
use crate::forms::Both;
use crate::forms::Enrolled;
use crate::forms::KEY_PRODUCTS;
use crate::forms::KEY_WIRES;
use crate::four;
use crate::key;
use crate::key::Share;
use crate::order::Order;
use crate::profile::Holders;
use crate::profile::Profile;
use crate::profile::set;
use crate::rule;
use crate::streams;
use crate::streams::Label;
use crate::view;
use crate::view::Name;
use frazil::commit;
use frazil::key::Group;
use frazil::profile::PLACES;
use mldsa::Poly;
use mldsa::Q;
use mldsa::ring;
use moulin_core::gauss;
use moulin_core::hash::seeded;
use seed_engine::fq;
use seed_engine::gr;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::large;
use seed_engine::small::Small;
use seed_engine::wire;
use zeroize::Zeroizing;

type Residues = Zeroizing<Vec<u32>>;

/// Bytes of values modulo P and in K.
pub fn bytes(lens: [usize; 2]) -> usize {
    wire::bytes(lens[0], 49) + 32 * lens[1]
}

/// Appends public values.
pub fn put(x: &Both, out: &mut Vec<u8>) {
    ct::open_slice(&x.p);
    wire::put_wide(out, &x.p, 49);
    for i in 0..x.k.len() {
        x.k[i].encode(out);
    }
}

/// Reads them from bytes of this length.
pub fn take(b: &[u8], lens: [usize; 2]) -> Result<Both, Abort> {
    let (at, mut k) = (wire::bytes(lens[0], 49), Vec::with_capacity(lens[1]));
    if b.len() != bytes(lens) {
        return Err(Abort::Malformed);
    }
    for i in 0..lens[1] {
        k.push(K::decode(&b[at + 32 * i..at + 32 * (i + 1)]));
    }
    Ok(Both { p: large::take(&b[..at], lens[0])?, k })
}

/// Adds the streams of helper a and signer j for a pair of vectors, or takes them off.
fn mix(key: &Key, label: &Label, vectors: [u8; 2], (a, j): (usize, usize), x: &mut Both, add: bool) {
    streams::mix_p(&mut streams::stream(key, label, vectors[0], a, j), &mut x.p, add);
    if !x.k.is_empty() {
        streams::mix_k(&mut streams::stream(key, label, vectors[1], a, j), &mut x.k);
    }
}

/// Adds rows of sender a to values that go round the slots, each of width coordinates.
fn spread(p: &Profile, senders: &[usize], a: usize, rows: &[u64], width: usize, out: &mut [u64]) {
    for s in 0..p.slots() {
        let weight = streams::weight(p, set(senders), a, s).0;
        for t in 0..(256 + p.slots() - 1 - s) / p.slots() {
            for c in 0..width {
                let to = &mut out[width * (p.slots() * t + s) + c];
                *to = large::add(*to, large::mul(rows[width * t + c], weight));
            }
        }
    }
}

/// The shares of signer me of values in one slot, from its layer keys.
pub fn shares(
    p: &Profile,
    (layer, me): (&[Key], usize),
    (label, vectors): (&Label, [u8; 2]),
    senders: &[usize],
    slot: usize,
    lens: [usize; 2],
) -> Both {
    let mut out = Both::zeros(lens);
    for i in 0..senders.len() {
        let mut x = Both::zeros(lens);
        mix(&layer[senders[i]], label, vectors, (senders[i], me), &mut x, true);
        out.add(&x, &streams::weight(p, set(senders), senders[i], slot));
    }
    out
}

/// Its shares of u (width 1) or lambda u (width 4) of an attempt.
pub fn round(
    p: &Profile,
    (layer, me): (&[Key], usize),
    name: &Name,
    senders: &[usize],
    width: usize,
) -> Zeroizing<Vec<u64>> {
    let vectors = if width == 1 { streams::WIRES } else { streams::PRODUCTS };
    let mut out = Zeroizing::new(vec![0; 256 * width]);
    for i in 0..senders.len() {
        let mut x = Both::zeros([width * p.rows(), 0]);
        mix(&layer[senders[i]], &Label::Hand(*name), vectors, (senders[i], me), &mut x, true);
        spread(p, senders, senders[i], &x.p, width, &mut out);
    }
    out
}

/// Its shares of the key.
pub fn keyed(p: &Profile, (layer, me): (&[Key], usize), kid: &Digest, signers: Holders) -> Enrolled {
    let (all, label) = (p.enrollers(signers), Label::Enrol(*kid, signers));
    let (first, mut x) = (&all[..p.keepers()], Zeroizing::new(vec![0; PLACES[0]]));
    let wires = shares(p, (layer, me), (&label, streams::WIRES), first, 0, KEY_WIRES);
    let products = shares(p, (layer, me), (&label, streams::PRODUCTS), &all, 0, KEY_PRODUCTS);
    let mut out = Enrolled { s1: vec![0; PLACES[0]], wires, products };
    for i in 0..first.len() {
        let mut s = streams::stream(&layer[first[i]], &label, streams::LONG, first[i], me);
        hash::residues(&mut s, &mut x);
        scaled(&x, fq::lagrange_at(set(first), first[i], 1), &mut out.s1);
    }
    out
}

fn scaled(x: &[u32], weight: u32, to: &mut [u32]) {
    for i in 0..x.len() {
        to[i] = ring::add(to[i], ring::mul(x[i], weight));
    }
}

/// Appends a row of helper me toward these signers.
fn row(
    (layer, me): (&[Key], usize),
    signers: &[usize],
    (label, vectors): (&Label, [u8; 2]),
    mut x: Both,
    out: &mut Vec<u8>,
) {
    for i in 0..signers.len() {
        mix(&layer[signers[i]], label, vectors, (me, signers[i]), &mut x, false);
    }
    put(&x, out);
}

/// Takes the streams with all signers off residues modulo q.
fn hide((layer, me): (&[Key], usize), signers: &[usize], label: &Label, x: &mut [u32]) {
    for i in 0..signers.len() {
        let mut s = streams::stream(&layer[signers[i]], label, streams::LONG, me, signers[i]);
        streams::mix_q(&mut s, x, false);
    }
}

/// Coordinate 0 of the product of point i of m planes of len words with the element that has these columns.
#[inline(always)]
fn first(x: &[u64], (m, len): (usize, usize), i: usize, by: &[gr::Element; 8]) -> u64 {
    let mut out = 0u64;
    for d in 0..m {
        out = out.wrapping_add(x[d * len + i].wrapping_mul(by[d][0]));
    }
    out
}

/// (q a + e + 2^(n - 1)) / 2^n modulo q, for the low n bits of a.
#[inline(always)]
fn rounded(a: u64, e: i64, n: usize) -> u32 {
    let centre = (a & gr::mask(n)).wrapping_mul(Q as u64) as i64;
    ring::reduce_signed(centre.wrapping_add(e).wrapping_add(1 << (n - 1)) >> n)
}

/// The noise of one part around the own term of the nonce.
fn noise(
    share: &Share,
    x: &[u64],
    (part, slot): (usize, usize),
    makers: &[usize],
    seed: &Digest,
) -> Vec<u32> {
    let (p, from) = (&share.record.profile.inner, 4 * part as u64);
    let streams = [
        seeded(seed, b"", from),
        seeded(seed, b"", from + 1),
        seeded(seed, b"", from + 2),
        seeded(seed, b"", from + 3),
    ];
    let drawn = gauss::sample(streams, commit::noise(p, part, makers.len() - p.f), PLACES[part]);
    let (e, n, scale, mut out) = (p.small(), p.ring(part), p.scale(part), vec![0; PLACES[part]]);
    let by = gr::columns(e, &gr::lagrange(e, set(makers), share.me, p.slot(slot)));
    for i in 0..out.len() {
        out[i] = rounded(first(x, (e.m, PLACES[part]), i, &by).wrapping_mul(scale), drawn[i], n);
    }
    out
}

/// Adds the pad among makers.
fn pad(
    (layer, me): (&[Key], usize),
    (name, vector): (&Name, u8),
    makers: &[usize],
    without: u64,
    x: &mut [u32],
) {
    let count = if rule::holds(without, rule::MAKER_PADS) { makers.len() } else { 0 };
    for i in 0..count {
        let (l, low) = (makers[i], me < makers[i]);
        if l != me {
            let tail = if low { [vector, me as u8, l as u8] } else { [vector, l as u8, me as u8] };
            let mut s = hash::prf(&layer[l], "frazil-outside/makers", &[&name.bytes(), &tail]);
            streams::mix_q(&mut s, x, low);
        }
    }
}

/// The tokens of a keeper.
fn tokens((layer, me): (&[Key], usize), signers: &[usize], name: &Name, without: u64) -> Both {
    let mut out = Both::zeros([6, 2]);
    for i in 0..signers.len() {
        streams::tokens(&layer[signers[i]], name, (me, signers[i]), without, &mut out.p, &mut out.k);
    }
    out
}

/// A y.
fn image(group: &Group, y: &[u32]) -> Zeroizing<Vec<Poly>> {
    let (mut mask, mut out) = (Zeroizing::new(vec![[0; 256]; 5]), Zeroizing::new(vec![[0; 256]; 6]));
    mask.as_flattened_mut().copy_from_slice(y);
    group.matrix().times(&mask, &mut out);
    out
}

/// The noise of a maker: y, which is empty outside R_1, and y' + A y.
fn nonce(share: &Share, made: &Made, y: usize, makers: &[usize], fresh: &[u8; 48]) -> (Residues, Residues) {
    let (p, me, name) = (&share.record.profile, share.me, Name { rid: made.rid, kind: 0, index: y });
    let input: [&[u8]; 5] = [fresh, &share.own[..], &[me as u8], &made.digest, &name.bytes()];
    let seed = Zeroizing::new(hash::digest("frazil-outside/noise", &input));
    let mut narrow = Zeroizing::new(noise(share, &made.x[y][1], (1, y % p.slots()), makers, &seed));
    let first = &makers[..p.makers[0]];
    if !first.contains(&me) {
        return (Zeroizing::new(Vec::new()), narrow);
    }
    let wide = Zeroizing::new(noise(share, &made.x[y][0], (0, y % p.slots()), first, &seed));
    scaled(image(&share.record.group, &wide).as_flattened(), 1, &mut narrow);
    (wide, narrow)
}

/// The top digits of each residue.
fn tops(x: &mut [u32], digits: usize) {
    for i in 0..x.len() {
        x[i] = ((((x[i] as u64) << digits) as u128).wrapping_mul(commit::OVER) >> 64) as u32;
    }
}

/// Takes the streams with the signers and the cover off y, at a keeper.
fn cover(
    (share, layer): (&Share, &[Key]),
    signers: &[usize],
    (name, tokens): (&Name, &Both),
    without: u64,
    y: &mut [u32],
) {
    hide((layer, share.me), signers, &Label::Hand(*name), y);
    let mut s = streams::cover(&share.record.kid, name, share.me, (&tokens.p, &tokens.k[1]), without);
    streams::mix_q(&mut s, y, false);
}

/// Appends what a maker sends for attempt y.
fn terms(
    (share, layer): (&Share, &[Key]),
    (made, y, fresh): (&Made, usize, &[u8; 48]),
    (makers, signers): (&[usize], &[usize]),
    tokens: &Both,
    without: u64,
    out: &mut Vec<u8>,
) {
    let (p, me, name) = (&share.record.profile, share.me, Name { rid: made.rid, kind: 0, index: y });
    let (mut wide, mut narrow) = nonce(share, made, y, makers, fresh);
    pad((layer, me), (&name, streams::NARROW), makers, without, &mut narrow);
    tops(&mut narrow, p.digits);
    ct::open_slice(&narrow);
    wire::put_values(out, &narrow, p.digits);
    if makers[..p.makers[0]].contains(&me) {
        pad((layer, me), (&name, streams::LONG), &makers[..p.makers[0]], without, &mut wide);
        if makers[..p.keepers()].contains(&me) {
            cover((share, layer), signers, (&name, tokens), without, &mut wide);
        }
        ct::open_slice(&wide);
        wire::put_values(out, &wide, 23);
    }
}

/// Adds u times the lock key.
#[inline(always)]
fn add_locked(u: u64, lock: &[u64], to: &mut [u64]) {
    for c in 0..4 {
        to[c] = large::add(to[c], large::mul(u, lock[c]));
    }
}

/// Adds the coefficients of slot s to the rows of u and lambda u.
fn pack(share: &Share, u: &[u64], s: usize, wires: &mut [u64], products: &mut [u64]) {
    let p = &share.record.profile;
    let by = streams::indicator(p, s, share.me).0;
    for t in 0..(256 + p.slots() - 1 - s) / p.slots() {
        let x = large::mul(u[p.slots() * t + s], by);
        wires[t] = large::add(wires[t], x);
        add_locked(x, &share.locks[s].p, &mut products[4 * t..]);
    }
}

/// Appends these rows.
fn second((share, layer): (&Share, &[Key]), signers: &[usize], (made, y): (&Made, usize), out: &mut Vec<u8>) {
    let (p, label) = (&share.record.profile, Label::Hand(Name { rid: made.rid, kind: 0, index: y }));
    let (mut wires, mut products) = (Both::zeros([p.rows(), 0]), Both::zeros([4 * p.rows(), 0]));
    for s in 0..p.slots() {
        pack(share, &made.u[y], s, &mut wires.p, &mut products.p);
    }
    if p.senders(made.order.turn, y).contains(&share.me) {
        row((layer, share.me), signers, (&label, streams::WIRES), wires, out);
    }
    row((layer, share.me), signers, (&label, streams::PRODUCTS), products, out);
}

/// Appends the wrap of a keeper, and both commitments.
fn wrap(
    (share, layer): (&Share, &[Key]),
    signers: &[usize],
    (name, tokens): (&Name, &Both),
    out: &mut Vec<u8>,
    shown: &mut Vec<u8>,
) {
    let (kid, me) = (&share.record.kid, share.me);
    let mut wraps = Both::zeros([0, 2 * share.record.profile.keepers()]);
    streams::mix_k(&mut streams::wrap(kid, name, me, &tokens.p), &mut wraps.k);
    row((layer, me), signers, (&Label::Hand(*name), [streams::WRAP; 2]), wraps, out);
    shown.extend_from_slice(&streams::show(kid, name, me, 0, &tokens.k[0]));
    shown.extend_from_slice(&streams::show(kid, name, me, 1, &tokens.k[1]));
}

/// All that a helper sends for an attempt, with its commitments apart.
fn attempt(
    (share, layer): (&Share, &[Key]),
    (made, y, fresh): (&Made, usize, &[u8; 48]),
    signers: &[usize],
    without: u64,
    out: &mut Vec<u8>,
    shown: &mut Vec<u8>,
) {
    let (p, me, name) = (&share.record.profile, share.me, Name { rid: made.rid, kind: 0, index: y });
    let makers = p.makers_of(made.order.turn, y);
    let keeps = makers[..p.keepers()].contains(&me);
    let count = if keeps { signers.len() } else { 0 };
    let tokens = tokens((layer, me), &signers[..count], &name, without);
    if makers.contains(&me) {
        terms((share, layer), (made, y, fresh), (&makers, signers), &tokens, without, out);
    }
    second((share, layer), signers, (made, y), out);
    if keeps {
        wrap((share, layer), signers, (&name, &tokens), out, shown);
    }
}

/// The products of the factors of each place.
fn guarded(wires: &Both, lock: &K, keepers: usize, out: &mut Both) {
    for i in 0..keepers {
        out.p[4 + 6 * i..][..6].copy_from_slice(&four::circ(&wires.p[5 + 8 * i..], &wires.p[1..5]));
        out.k[2 * i] = wires.k[1 + 2 * i].times(&wires.k[0].plus(lock));
        out.k[2 * i + 1] = wires.k[2 + 2 * i].times(&wires.k[0]);
    }
}

/// lambda' times the point of each verdict bit.
fn locked(e: Small, lock: &K, bits: &[u8], out: &mut [K]) {
    let (mut by, mut planes, z) = (Both::zeros([0, 8]), Both::zeros([0, 8]), K::powers(e));
    for c in 0..8 {
        by.k[c] = z[c].times(lock);
    }
    for j in 0..bits.len() {
        for c in 0..8 {
            planes.k[c].0[0] = (bits[j] as u64 >> c) & 1;
        }
        out[j] = K::dot(&by.k, &planes.k);
    }
}

/// The products of a kit in its slot.
fn products(share: &Share, wires: &Both, bits: &[u8], slot: usize) -> Both {
    let (p, lock) = (&share.record.profile, &share.locks[slot]);
    let mut out = Both::zeros(p.products());
    for c in 0..4 {
        out.p[c] = large::mul(lock.p[c], wires.p[0]);
    }
    guarded(wires, &lock.k[0], p.keepers(), &mut out);
    locked(p.inner.small(), &lock.k[0], bits, &mut out.k[2 * p.keepers()..]);
    out
}

/// Appends the rows of bundle b.
fn bundle((share, layer): (&Share, &[Key]), signers: &[usize], (made, b): (&Made, usize), out: &mut Vec<u8>) {
    let (p, me) = (&share.record.profile, share.me);
    let label = Label::Hand(Name { rid: made.rid, kind: view::KIT, index: b });
    let (mut wires, mut all) = (Both::zeros(p.wires()), Both::zeros(p.products()));
    for s in 0..p.slots() {
        let (y, by) = (p.slots() * b + s, streams::indicator(p, s, me));
        wires.add(&made.wires[y], &by);
        all.add(&products(share, &made.wires[y], &made.bits[y], s), &by);
    }
    if p.senders(made.order.turn, b).contains(&me) {
        row((layer, me), signers, (&label, streams::WIRES), wires, out);
    }
    row((layer, me), signers, (&label, streams::PRODUCTS), all, out);
}

/// The commitment of a keeper to its seed for a coin.
fn sealed((share, layer): (&Share, &[Key]), signers: &[usize], name: &Name) -> Digest {
    let (me, mut seed) = (share.me, Both::zeros([0, 1]));
    for k in 0..signers.len() {
        let mut s = streams::stream(&layer[signers[k]], &Label::Hand(*name), streams::SEED, me, signers[k]);
        streams::mix_k(&mut s, &mut seed.k);
    }
    let mut bytes = Zeroizing::new(Vec::with_capacity(32));
    seed.k[0].encode(&mut bytes);
    streams::commit(&share.record.kid, name, me, &bytes)
}

/// Bytes that helper a sends for an attempt and for a bundle, without commitments.
fn sizes(p: &Profile, turn: usize, y: usize, a: usize) -> [usize; 7] {
    let (makers, sends) = (p.makers_of(turn, y), p.senders(turn, y).contains(&a) as usize);
    let within =
        [makers.contains(&a), makers[..p.makers[0]].contains(&a), makers[..p.keepers()].contains(&a)];
    [
        within[0] as usize * wire::bytes(PLACES[1], p.digits),
        within[1] as usize * 3680,
        sends * bytes([p.rows(), 0]),
        bytes([4 * p.rows(), 0]),
        within[2] as usize * 64 * p.keepers(),
        sends * bytes(p.wires()),
        bytes(p.products()),
    ]
}

/// Bytes of the hand-off of helper a.
pub fn sent_bytes(p: &Profile, order: &Order, a: usize) -> usize {
    let mut sum = 32 * p.t;
    for y in 0..order.counts[0] {
        let each = sizes(p, order.turn, y, a);
        sum += each[0] + each[1] + each[2] + each[3] + each[4] + each[4] / p.keepers();
    }
    for b in 0..order.counts[1] / p.slots() {
        sum += sizes(p, order.turn, b, a)[5] + bytes(p.products());
    }
    for i in 0..order.counts[2] {
        sum += 64 * p.keepers_of(order.turn, i).contains(&a) as usize;
    }
    sum
}

/// The MAC of helper a on its commitments.
pub fn verdict(key: &Key, rid: &Digest, shown: &[u8], (a, j): (usize, usize), without: u64) -> Key {
    let shown = if rule::holds(without, rule::VERDICT) { shown } else { &[] };
    streams::mac(key, "frazil-outside/verdict", rid, &hash::digest("frazil-outside/shown", &[shown]), a, j)
}

/// The hand-off.
pub fn send(share: &Share, layer: &[Key], made: &Made, fresh: &[u8; 48], without: u64) -> Vec<u8> {
    let (p, me, order) = (&share.record.profile, share.me, &made.order);
    let signers = p.numbers(order.signers);
    let mut out = Vec::with_capacity(sent_bytes(p, order, me) + 16);
    let mut shown = Vec::with_capacity(64 * (order.counts[0] + order.counts[2]));
    for y in 0..order.counts[0] {
        attempt((share, layer), (made, y, fresh), &signers, without, &mut out, &mut shown);
    }
    for b in 0..order.counts[1] / p.slots() {
        bundle((share, layer), &signers, (made, b), &mut out);
    }
    for i in 0..order.counts[2] {
        if p.keepers_of(order.turn, i).contains(&me) {
            let name = Name { rid: made.rid, kind: view::COIN, index: i };
            shown.extend_from_slice(&sealed((share, layer), &signers, &name));
        }
    }
    ct::open_slice(&shown);
    out.extend_from_slice(&shown);
    for k in 0..signers.len() {
        out.extend_from_slice(&verdict(&layer[signers[k]], &made.rid, &shown, (me, signers[k]), without));
    }
    ct::open_slice(&out);
    out
}

/// Appends the rows of s_1 and of the wires of an enrolment.
fn enrol_wires((share, layer): (&Share, &[Key]), signers: &[usize], label: &Label, out: &mut Vec<u8>) {
    let (mut s1, mut wires) = (Zeroizing::new(share.s1.clone()), Both::zeros(KEY_WIRES));
    hide((layer, share.me), signers, label, &mut s1);
    ct::open_slice(&s1);
    wire::put_values(out, &s1, 23);
    wires.p[..share.gamma.len()].copy_from_slice(&share.gamma);
    wires.p[share.gamma.len()..].copy_from_slice(&share.locks[0].p);
    wires.k[0] = share.locks[0].k[0];
    row((layer, share.me), signers, (label, streams::WIRES), wires, out);
}

/// The same for its products.
fn enrol_products((share, layer): (&Share, &[Key]), signers: &[usize], label: &Label, out: &mut Vec<u8>) {
    let mut products = Both::zeros(KEY_PRODUCTS);
    for i in 0..products.p.len() {
        products.p[i] = large::mul(share.gamma[i / 4], share.locks[0].p[i % 4]);
    }
    row((layer, share.me), signers, (label, streams::PRODUCTS), products, out);
}

/// The rows of an enrolment.
pub fn enrol(share: &Share, layer: &[Key], signers: Holders) -> Vec<u8> {
    let (p, label) = (&share.record.profile, Label::Enrol(share.record.kid, signers));
    let (all, numbers, mut out) = (p.enrollers(signers), p.numbers(signers), Vec::with_capacity(8192));
    if all[..p.keepers()].contains(&share.me) {
        enrol_wires((share, layer), &numbers, &label, &mut out);
    }
    if all.contains(&share.me) {
        enrol_products((share, layer), &numbers, &label, &mut out);
    }
    ct::open_slice(&out);
    out
}

/// Adds the rows of helper a for s_1 and the wires. No bytes add nothing.
fn add_wires(p: &Profile, (first, a): (&[usize], usize), b: &[u8], out: &mut Enrolled) -> Result<(), Abort> {
    if !b.is_empty() {
        let s1 = wire::take_residues(&b[..3680], PLACES[0])?;
        scaled(&s1, fq::lagrange_at(set(first), a, 1), &mut out.s1);
        out.wires.add(&take(&b[3680..], KEY_WIRES)?, &streams::weight(p, set(first), a, 0));
    }
    Ok(())
}

/// The same for the products.
fn add_products(p: &Profile, (all, a): (&[usize], usize), b: &[u8], out: &mut Both) -> Result<(), Abort> {
    if !b.is_empty() {
        out.add(&take(b, KEY_PRODUCTS)?, &streams::weight(p, set(all), a, 0));
    }
    Ok(())
}

/// Adds the rows of helper a, unless an earlier message was refused.
fn enrolled_by(
    before: Result<(), Abort>,
    p: &Profile,
    (all, a): (&[usize], usize),
    b: &[u8],
    out: &mut Enrolled,
) -> Result<(), Abort> {
    before?;
    let first = &all[..p.keepers()];
    let at = first.contains(&a) as usize * (3680 + bytes(KEY_WIRES));
    if b.len() != at + all.contains(&a) as usize * bytes(KEY_PRODUCTS) {
        return Err(Abort::Malformed);
    }
    add_wires(p, (first, a), &b[..at], out)?;
    add_products(p, (all, a), &b[at..], &mut out.products)
}

/// The sums of an enrolment, from the messages of all helpers.
pub fn enrolled(p: &Profile, signers: Holders, messages: &[Vec<u8>]) -> Result<Enrolled, Abort> {
    let (all, wires, products) = (p.enrollers(signers), Both::zeros(KEY_WIRES), Both::zeros(KEY_PRODUCTS));
    let (mut out, mut result) = (Enrolled { s1: vec![0; PLACES[0]], wires, products }, Ok(()));
    if messages.len() != p.m {
        return Err(Abort::Order);
    }
    for a in 0..p.m {
        result = enrolled_by(result, p, (&all, a), &messages[a], &mut out);
    }
    result?;
    Ok(out)
}

/// The sums of an attempt.
pub struct Kept {
    /// y less its masks.
    pub y: Vec<u32>,
    /// The commitment.
    pub w: Vec<u16>,
    /// u and lambda u.
    pub u: [Vec<u64>; 2],
    /// The wraps.
    pub wraps: Both,
    /// The commitments to the tokens, by place.
    pub shown: Vec<u8>,
}

/// The sums of a batch.
pub struct Handed {
    /// By attempt.
    pub attempts: Vec<Kept>,
    /// By kit its wires and products.
    pub kits: Vec<[Both; 2]>,
    /// By coin the commitments, by place.
    pub coins: Vec<Vec<u8>>,
    /// By signer the sum of its MACs.
    pub macs: Vec<Vec<u8>>,
}

/// Adds digits of this many bits. No bytes add nothing.
fn add_digits(b: &[u8], bits: usize, to: &mut [u32]) -> Result<(), Abort> {
    if !b.is_empty() {
        scaled(&wire::take_values(b, PLACES[1], bits)?, 1, to);
    }
    Ok(())
}

/// The same for residues modulo q.
fn add_long(b: &[u8], to: &mut [u32]) -> Result<(), Abort> {
    if !b.is_empty() {
        scaled(&wire::take_residues(b, PLACES[0])?, 1, to);
    }
    Ok(())
}

/// The same for count elements of K.
fn add_wraps(b: &[u8], count: usize, to: &mut Both) -> Result<(), Abort> {
    if !b.is_empty() {
        to.add(&take(b, [0, count])?, &(1, K::ONE));
    }
    Ok(())
}

/// The same for rows of sender a that go round the slots.
fn add_rows(
    p: &Profile,
    (senders, a): (&[usize], usize),
    b: &[u8],
    width: usize,
    to: &mut [u64],
) -> Result<(), Abort> {
    if !b.is_empty() {
        spread(p, senders, a, &large::take(b, width * p.rows())?, width, to);
    }
    Ok(())
}

/// Adds what helper a sends for attempt y from place before on, and gives the next place.
fn add_attempt(
    before: Result<usize, Abort>,
    p: &Profile,
    (turn, y, a): (usize, usize, usize),
    b: &[u8],
    kept: &mut Kept,
    digits: &mut [u32],
) -> Result<usize, Abort> {
    let (at, each) = (before?, sizes(p, turn, y, a));
    let (wide, wires) = (at + each[0], at + each[0] + each[1]);
    let (products, wraps) = (wires + each[2], wires + each[2] + each[3]);
    add_digits(&b[at..wide], p.digits, digits)?;
    add_long(&b[wide..wires], &mut kept.y)?;
    add_rows(p, (&p.senders(turn, y), a), &b[wires..products], 1, &mut kept.u[0])?;
    add_rows(p, (&p.arc(0, p.m), a), &b[products..wraps], 4, &mut kept.u[1])?;
    add_wraps(&b[wraps..wraps + each[4]], 2 * p.keepers(), &mut kept.wraps)?;
    Ok(wraps + each[4])
}

/// Adds a row of sender a to the wires (side 0) or products (side 1) of the kits of a bundle. No bytes add nothing.
fn add_kits(
    p: &Profile,
    (senders, a): (&[usize], usize),
    b: &[u8],
    (side, lens): (usize, [usize; 2]),
    kits: &mut [[Both; 2]],
) -> Result<(), Abort> {
    if !b.is_empty() {
        let x = take(b, lens)?;
        for s in 0..kits.len() {
            kits[s][side].add(&x, &streams::weight(p, set(senders), a, s));
        }
    }
    Ok(())
}

/// Adds what helper a sends for a bundle from place before on, and gives the next place.
fn add_bundle(
    before: Result<usize, Abort>,
    p: &Profile,
    (turn, bundle, a): (usize, usize, usize),
    b: &[u8],
    kits: &mut [[Both; 2]],
) -> Result<usize, Abort> {
    let (at, each) = (before?, sizes(p, turn, bundle, a));
    let (products, end) = (at + each[5], at + each[5] + each[6]);
    add_kits(p, (&p.senders(turn, bundle), a), &b[at..products], (0, p.wires()), kits)?;
    add_kits(p, (&p.arc(0, p.m), a), &b[products..end], (1, p.products()), kits)?;
    Ok(end)
}

/// Copies the commitments of helper a on an item to its place, if it keeps the item, and gives the next place.
fn add_shown(
    p: &Profile,
    (turn, index, a): (usize, usize, usize),
    b: &[u8],
    at: usize,
    to: &mut [u8],
) -> usize {
    let place = (a + p.m - (turn + index) % p.m) % p.m;
    if place < p.keepers() {
        to[64 * place..64 * (place + 1)].copy_from_slice(&b[at..at + 64]);
        at + 64
    } else {
        at
    }
}

/// Adds the hand-off of helper a, unless an earlier one was refused. The sums of MACs hold its MACs until all are read.
fn add_helper(
    before: Result<(), Abort>,
    (p, order): (&Profile, &Order),
    a: usize,
    b: &[u8],
    out: &mut Handed,
    digits: &mut [Vec<u32>],
) -> Result<(), Abort> {
    before?;
    if b.len() != sent_bytes(p, order, a) {
        return Err(Abort::Malformed);
    }
    let (slots, mut next) = (p.slots(), Ok(0));
    for y in 0..out.attempts.len() {
        next = add_attempt(next, p, (order.turn, y, a), b, &mut out.attempts[y], &mut digits[y]);
    }
    for i in 0..out.kits.len() / slots {
        next = add_bundle(next, p, (order.turn, i, a), b, &mut out.kits[slots * i..slots * (i + 1)]);
    }
    let mut at = next?;
    for y in 0..out.attempts.len() {
        at = add_shown(p, (order.turn, y, a), b, at, &mut out.attempts[y].shown);
    }
    for i in 0..out.coins.len() {
        at = add_shown(p, (order.turn, i, a), b, at, &mut out.coins[i]);
    }
    out.macs.push(b[at..].to_vec());
    Ok(())
}

/// Sums of zero.
fn blank(p: &Profile, order: &Order) -> Handed {
    let ([attempts, kits, coins], n) = (order.counts, p.keepers());
    let coins = vec![vec![0; 64 * n]; coins];
    let mut out = Handed { attempts: Vec::new(), kits: Vec::new(), coins, macs: Vec::with_capacity(p.m) };
    for _ in 0..attempts {
        let (u, wraps) = ([vec![0; 256], vec![0; 1024]], Both::zeros([0, 2 * n]));
        out.attempts.push(Kept { y: vec![0; PLACES[0]], w: Vec::new(), u, wraps, shown: vec![0; 64 * n] });
    }
    for _ in 0..kits {
        out.kits.push([Both::zeros(p.wires()), Both::zeros(p.products())]);
    }
    out
}

/// The commitment from the sums of the digits.
fn commitment(p: &Profile, digits: &mut [u32]) -> Vec<u16> {
    for i in 0..PLACES[1] {
        let twice = 2 * (digits[i] & ((1 << p.digits) - 1)) as u64 + p.makers[1] as u64;
        digits[i] = ring::reduce((Q as u64 * twice + (1 << p.digits)) >> (p.digits + 1));
    }
    frazil::view::phases(digits)
}

/// From the hand-offs of all helpers.
pub fn add(p: &Profile, order: &Order, messages: &[Vec<u8>]) -> Result<Handed, Abort> {
    if messages.len() != p.m {
        return Err(Abort::Order);
    }
    let (mut out, mut digits) = (blank(p, order), vec![vec![0u32; PLACES[1]]; order.counts[0]]);
    let mut result = Ok(());
    for a in 0..p.m {
        result = add_helper(result, (p, order), a, &messages[a], &mut out, &mut digits);
    }
    result?;
    for y in 0..out.attempts.len() {
        out.attempts[y].w = commitment(p, &mut digits[y]);
    }
    out.macs = key::sums(&out.macs, p.m, p.t)?;
    Ok(out)
}
