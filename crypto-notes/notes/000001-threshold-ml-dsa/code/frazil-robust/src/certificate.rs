//! Certificates, which any judge can test.
use crate::Abort;
use crate::Group;
use crate::Holders;
use crate::holder;
use crate::items::Name;
use crate::letter;
use crate::letter::Reader;
use crate::story;
use crate::story::Open;
use crate::story::Quarrel;
use crate::story::Step;
use crate::story::Story;
use frazil::profile::MOST_POSITIONS;
use frazil::view;
use seed_engine::Set;
use seed_engine::firm::certificate;
use seed_engine::firm::claims::Roster;
use seed_engine::firm::crew;
use seed_engine::firm::sketch;
use seed_engine::hash::Digest;
use seed_engine::keys::Terms;
use seed_engine::program::members;
use seed_engine::wire;

/// The sketch that the opened key and mask of a pair give.
pub(crate) fn sketch_of(
    group: &Group,
    (story, q): (&Story, &Quarrel),
    (ends, ring): ((usize, usize), usize),
    opened: &sketch::Opened,
) -> Vec<u8> {
    let (bunches, kid, mut out) = (story.bunches(group, q.height), &group.kid, Vec::new());
    let pads =
        Open::pads(&crew::layer(kid, 1 << ends.0 | 1 << ends.1, &opened.key), kid, &bunches, ends.0, ends.1);
    let (k, p) = pads.under(&q.weights(story::counts(&bunches)));
    if ring == 0 {
        k.plus(&opened.mask.k()[0]).encode(&mut out);
    } else {
        p.minus(&opened.mask.large()[0]).encode(&mut out);
    }
    out
}

/// What d_1 hashes beside kid and the signers: mu, the coin, and d_a with the kit for each position.
pub(crate) type Listed<'a> = (&'a Digest, &'a Name, &'a [(Digest, Name)]);

/// Appends step number s, after these counts of masked and released positions.
fn put_step(
    (story, picks): (&Story, &[view::Picked]),
    s: usize,
    (masked, released): (usize, usize),
    out: &mut Vec<u8>,
) {
    let step = story.steps[s];
    out.push(step.masked as u8);
    for i in masked..masked + step.masked {
        view::challenge(&picks[i].pick, out);
    }
    if s == 0 {
        out.extend_from_slice(&story.shown);
    }
    wire::put_wide(out, &story.numbers[released..released + step.released], 49);
}

/// The ring, the height, dl, all that d_1 hashes but kid, and for each step its count, challenges and reply.
pub(crate) fn preface(
    (story, picks): (&Story, &[view::Picked]),
    (mu, coin, positions): Listed,
    q: &Quarrel,
    ring: usize,
) -> Vec<u8> {
    let (mut out, mut masked, mut released) = (Vec::new(), 0, 0);
    out.extend_from_slice(&[ring as u8, q.height as u8]);
    out.extend_from_slice(&q.dl);
    out.extend_from_slice(&story.signers.to_le_bytes());
    out.extend_from_slice(mu);
    coin.put(64, &mut out);
    out.push(positions.len() as u8);
    for i in 0..positions.len() {
        out.extend_from_slice(&positions[i].0);
        positions[i].1.put(64, &mut out);
    }
    for s in 0..story.steps.len() {
        put_step((story, picks), s, (masked, released), &mut out);
        masked += story.steps[s].masked;
        released += story.steps[s].released;
    }
    out
}

/// d_a and the kit of a position, from 130 bytes.
fn position(b: &[u8]) -> (Digest, Name) {
    let (mut d, mut batch) = ([0; 64], [0; 64]);
    d.copy_from_slice(&b[..64]);
    batch.copy_from_slice(&b[64..128]);
    (d, Name { batch, index: b[128] as usize + 256 * b[129] as usize })
}

/// All positions.
fn positions(b: &[u8]) -> Vec<(Digest, Name)> {
    let mut out = Vec::new();
    for i in 0..b.len() / 130 {
        out.push(position(&b[130 * i..130 * (i + 1)]));
    }
    out
}

/// Takes the next step, after one that has masked waits positions, and gives its count.
fn take_step(story: &mut Story, b: &[u8], r: &mut Reader, waits: usize) -> Result<usize, Abort> {
    let masked = r.number(b, 1)?;
    let challenges = r.take(b, 52 * masked)?;
    let len = if story.steps.is_empty() { 64 } else { wire::bytes(waits, 49) };
    let d = view::step(&story.d(), masked, challenges, r.take(b, len)?);
    story.steps.push(Step { d, masked, released: waits });
    Ok(masked)
}

/// Takes steps until the bytes end. False if one is cut short.
fn take_steps(story: &mut Story, b: &[u8], r: &mut Reader) -> bool {
    let (mut waits, mut good) = (0, true);
    while good && r.0 < b.len() && story.steps.len() <= 2 * MOST_POSITIONS {
        match take_step(story, b, r, waits) {
            Ok(masked) => waits = masked,
            Err(_) => good = false,
        }
    }
    good
}

/// The story, the ring, the height and dl of a preface.
fn prefaced(group: &Group, b: &[u8]) -> Result<(Story, usize, usize, Digest), Abort> {
    let (mut r, mut story) = (Reader(0), Story::new(0));
    let (ring, height, dl) = (r.number(b, 1)?, r.number(b, 1)?, r.digest(b)?);
    let (signers, mu) = (r.number(b, 4)? as Set, r.digest(b)?);
    let coin = Name { batch: r.digest(b)?, index: r.number(b, 2)? };
    let count = r.number(b, 1)?;
    let positions = positions(r.take(b, 130 * count)?);
    story.first = view::list(group, signers, &mu, &coin, &positions);
    if !take_steps(&mut story, b, &mut r) {
        return Err(Abort::Malformed);
    }
    r.end(b)?;
    if ring > 1 {
        return Err(Abort::Malformed);
    }
    Ok((story, ring, height, dl))
}

/// After the byte 2, the preface and the engine's form, joined.
fn on_pair(group: &Group, terms: &Terms, roster: &Roster, b: &[u8]) -> Result<Set, Abort> {
    let parts = letter::split(b, 2)?;
    let (story, ring, height, dl) = prefaced(group, &parts[0])?;
    let (pair, on, claim, opened) = sketch::judge(terms, roster, story::RINGS[ring], &parts[1])?;
    let (q, ends) = (Quarrel { d: story.d(), height, dl }, members(pair));
    let count = story::counts(&story.bunches(group, height))[ring];
    if q.digest(&group.kid, (ends[0], ends[1]), ring, count) != on {
        return Err(Abort::Test);
    }
    let wrong = sketch_of(group, (&story, &q), ((ends[0], ends[1]), ring), &opened) != claim.values;
    let named = opened.off | (wrong as Set) << claim.by;
    if named == 0 { Err(Abort::Test) } else { Ok(named) }
}

pub(crate) fn judged(group: &Group, terms: &Terms, roster: &Roster, b: &[u8]) -> Result<Set, Abort> {
    if !b.is_empty() && b[0] == 2 {
        on_pair(group, terms, roster, &b[1..])
    } else {
        certificate::judge(terms, &group.setup, roster, b)
    }
}

/// The holders that a certificate names, for a judge with the group, the terms and the keys for claims.
pub fn judge(group: &Group, terms: &Terms, claims: &Holders, b: &[u8]) -> Result<Set, Abort> {
    judged(group, terms, &holder::roster(group, terms, claims)?, b)
}
