//! Access to a coordinator and its sessions, for tests.
#![allow(missing_docs)]
use super::*;

/// The echo that the session expects at a place.
pub fn expected(s: &Session, place: usize) -> [u8; ECHO] {
    s.echoes[place]
}
/// Changes the context and the message under which a signature must verify.
pub fn set_message(s: &mut Session, ctx: &[u8], msg: &[u8]) {
    (s.ctx, s.msg) = (ctx.to_vec(), msg.to_vec());
}
/// Session::opened as a liar runs it: it names the index of least score, whatever its offset does to row 0.
pub fn opened_by_a_liar(
    mut s: Session,
    c: &Coordinator,
    replies: &[Vec<u8>],
) -> Result<(Session, Vec<Vec<u8>>), Abort> {
    s.advance(c, Stage::Open, Stage::Refine, replies.len())?;
    let seeds = bodies(&s.echoes, replies)?;
    require(&s.signers, misfit(&seeds, SEED))?;
    s.low_seeds = concat(&seeds, SEED);
    s.sums = view::unpadded(&c.g, &s.signers, &s.list, &s.low_seeds, &s.sums)?;
    let (g, mut offsets, mut named) = (c.group(), Vec::new(), Vec::new());
    for (j, base) in s.sums.chunks(g.row.places()).enumerate() {
        let x = c.steering.steer(g, &c.file, base).and_then(|index| {
            let offset = c.file.off(g, index, base);
            let places = view::places(&g.row, &s.vw, &s.low_seeds, j as u16, base, &offset.o)?;
            Some(Box::new(Attempt {
                index,
                offset,
                places,
                sum: vec![0; g.row.refined()],
                pick: None,
                _fill: [0; FILL],
            }))
        });
        offsets.extend(x.iter().flat_map(|x| x.index.to_le_bytes()));
        s.attempts.push(x);
    }
    pack::put_bits(&mut named, &s.playing());
    s.vw = view::second(&g.row, &s.vw, &s.low_seeds, &named, &offsets);
    let requests = s.requests(wire::REFINE, &g.gid, &[&s.low_seeds[..], &named, &offsets].concat());
    s.expect(&requests, &[]);
    Ok((s, requests))
}
/// The bytes of an attempt that no field holds.
pub fn padding() -> usize {
    let parts =
        size_of::<Offset>() + size_of::<Places>() + size_of::<Vec<u16>>() + size_of::<Option<Box<Pick>>>();
    size_of::<Attempt>() - size_of::<u16>() - parts - FILL
}
