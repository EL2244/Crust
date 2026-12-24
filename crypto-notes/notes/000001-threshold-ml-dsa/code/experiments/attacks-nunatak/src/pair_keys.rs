//! What pair keys give beside public messages. Only from_key_tags reads more, the share of a corrupt E2.
use crate::frame::{self, Kind};
use crate::insider::{Insider, nonce_of};
use crate::ring::{SET, inverse, matrix_times, minus, plus, poly, scaled, solve, times, unpack};
use mldsa::encode::sig_decode;
use mldsa::ring::{from_signed, intt, ntt, sub};
use mldsa::{PublicKey, Q};
use nunatak::adder::{Side, index};
use nunatak::engine::{self, Plan};
use nunatak::hash::{self, Key, Sid};
use nunatak::keygen::{COEFFS, Job, length};
use nunatak::params::G;
use nunatak::pieces::{AttemptPiece, NoncePiece};
use nunatak::{Roles, draw, tags};

/// s1 from all three pair keys, the request of a batch, the frames of a session on it and its signature. The keys
/// give the three pieces of the nonce and of the masks, so they give y.
pub fn from_a_signature(
    pair: &[Key; 3],
    pk: &[u8],
    request: &[u8],
    frames: &[Vec<u8>],
    signature: &[u8],
) -> Option<Vec<u32>> {
    let plain = &request[..request.len() - 2 * engine::REQUEST_TAG];
    let (plan, _, _) = engine::read_request(&PublicKey::expand(SET, pk)?.tr, plain)?;
    let items: Vec<frame::Item> = frames.iter().flat_map(|f| frame::read(f)).collect();
    let position = items.iter().find(|item| item.kind == Kind::Release)?.number as usize;
    let attempt = items.iter().filter(|item| item.kind == Kind::Start).nth(position)?.number;
    let sid = hash::sid(plain);
    let nonce = nonce_of(&plan, &sid, attempt as usize);
    let pieces = pair.each_ref().map(|key| NoncePiece::expand(key, &nonce.sid, nonce.number));
    let rounding = |i| (pieces.iter().map(|p| index(Side::Nonce, p.x(i))).sum::<u32>() + 1) >> 16 & 7;
    let mut y = minus(&[0; 1280], &(0..1280).map(|i| (2 * rounding(i) + 1) * G).collect::<Vec<u32>>());
    for (key, piece) in pair.iter().zip(&pieces) {
        let mask =
            AttemptPiece::expand(key, &sid, attempt).mask.iter().map(|&m| from_signed(m)).collect::<Vec<_>>();
        y = plus(&y, &minus(&piece.y, &mask));
    }
    let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
    let c = sig_decode(SET, signature, &mut z, &mut h).then(|| mldsa::sample::challenge(SET, signature))?;
    Some(times(&inverse(&c)?, &minus(z.as_flattened(), &y)))
}

/// The body of the message from one party to another in a round of a generation, opened with their pair key.
fn opened(
    key: &Key,
    sid: &Sid,
    roles: Roles,
    replies: &[Vec<u8>],
    step: usize,
    from: usize,
    to: usize,
) -> Vec<u8> {
    let job = Job::Generate(roles);
    let at: usize = (0..to).map(|other| length(job, step, from, other)).sum();
    let (body, tag) =
        replies[from][at..at + length(job, step, from, to)].split_at(length(job, step, from, to) - 32);
    let mut pad = vec![0; body.len()];
    let name = hash::sid(&[sid, tag].concat());
    hash::stream(key, &name, b"nunatak/keygen-pad", (3 * step + from) as u32).squeeze(&mut pad);
    body.iter().zip(pad).map(|(b, p)| b ^ p).collect()
}

/// Piece j of a generated key, s1 and then s2, from its pair key, the run's name and the replies of each round.
pub fn first_piece(key: &Key, j: usize, roles: Roles, sid: &Sid, record: &[Vec<Vec<u8>>]) -> Vec<u32> {
    if j != roles.c() {
        let mut stream = hash::stream(key, sid, b"nunatak/keygen-piece", 0);
        return (0..COEFFS).map(|_| draw::below_q(&mut stream)).collect();
    }
    let d1 = unpack(&opened(key, sid, roles, &record[2], 2, roles.first, roles.second)[64..], COEFFS, 23);
    let d2 = unpack(&opened(key, sid, roles, &record[3], 3, roles.second, roles.first)[64..], COEFFS, 23);
    let mut stream = hash::stream(key, sid, b"nunatak/keygen-digit", 0);
    let mut digit = || draw::below(&mut stream, 3, 3);
    let digits: Vec<u32> = (0..COEFFS).map(|_| 3 * digit() + digit() + Q - 4).map(|x| x % Q).collect();
    plus(&plus(&d1, &d2), &digits)
}

/// A request under both tags, for a holder of keys that may serve as K_A and K_B.
pub fn request(tr: &[u8; 64], roles: Roles, a: &Key, b: &Key) -> Vec<u8> {
    let plan = Plan { roles, fresh: 1, old: Vec::new(), attempts: vec![0] };
    let plain = engine::request(tr, &plan, &[1; 32], &[2; 32]);
    let sid = hash::sid(&plain);
    [&plain[..], &engine::request_tag(a, &sid, true), &engine::request_tag(b, &sid, false)].concat()
}

/// s1 from one reply of the dealer, for a corrupt E2 that also knows K_A. The key tags in the part for E1 give nine
/// equations over R_q in the eleven polynomials of piece A, and t gives six more.
pub fn from_key_tags(e2: &Insider, roles: Roles, a: &Key, request: &[u8], reply: &[u8]) -> Option<Vec<u32>> {
    let sid = hash::sid(&request[..request.len() - 2 * engine::REQUEST_TAG]);
    let end = 4 + u32::from_le_bytes(reply[..4].try_into().unwrap()) as usize - 32;
    let mut pad = vec![0; end - 4];
    hash::stream(a, &sid, b"nunatak/dealer", 0).squeeze(&mut pad);
    let plain: Vec<u8> = reply[4..end].iter().zip(pad).map(|(b, p)| b ^ p).collect();
    let (b, c) = (roles.b(), roles.c());
    let (chi, masks) = (hash::chi(&e2.pair[b], &sid), hash::key_masks(&e2.pair[b], &sid));
    // Six digests, a final pair and five tags on coins stand before the key tags.
    let at = |k: usize| 6 * 64 + 64 + 5 * 32 + tags::TAG_BYTES * k;
    let bare = |k: usize, r: usize| Some(sub(tags::decode(&plain, at(k))?[r], masks[k][r]));
    let mut rows = Vec::new();
    for r in 0..9 {
        // The inner product of a block x with X^k s is coefficient 0 of x* X^k s, for the adjoint x* of x.
        let adjoint =
            |v: Vec<u32>| (0..256).map(|j| if j == 0 { v[0] } else { sub(0, v[256 - j]) }).collect();
        let block = |p: usize| scaled(&poly(&chi[2816 * r..], p), if p < 5 { 8 } else { Q - 16 });
        let mut row: Vec<Vec<u32>> = (0..11).map(|p| adjoint(block(p))).collect();
        row.push(adjoint((0..256).map(|k| bare(k, r)).collect::<Option<Vec<u32>>>()?));
        rows.push(row.iter().map(|v| transformed(v)).collect::<Vec<_>>());
    }
    let image = |j: usize| plus(&matrix_times(&e2.public.a, &e2.s1[j]), &e2.s2[j]);
    let t = minus(&minus(&e2.t, &image(b)), &image(c));
    for r in 0..6 {
        let mut row: Vec<_> = e2.public.a.rows[r][..5].to_vec();
        row.extend((0..6).map(|p| [u32::from(p == r); 256]));
        row.push(transformed(&t[256 * r..256 * r + 256]));
        rows.push(row);
    }
    let mut piece = [[0; 256]; 5];
    for j in 0..256 {
        let mut at: Vec<Vec<u32>> = rows.iter().map(|row| row.iter().map(|p| p[j]).collect()).collect();
        let solution = solve(&mut at, 11)?;
        (0..5).for_each(|p| piece[p][j] = solution[p]);
    }
    piece.iter_mut().for_each(intt);
    Some(plus(&plus(piece.as_flattened(), &e2.s1[b]), &e2.s1[c]))
}

fn transformed(v: &[u32]) -> [u32; 256] {
    let mut p = poly(v, 0);
    ntt(&mut p);
    p
}
