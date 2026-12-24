//! A fault in the memory of a run, for tests alone.
use super::*;

/// Changes the value from which a run draws (0), its opening (1), its last body (2), its view of round 4 (3), or another
/// value under the guard (4 to 22), where 15 turns all seeds to zero.
pub fn slip(k: &mut KeyGen, which: u8) {
    match which {
        0 => k.root.0[0] ^= 1,
        1 => k.opening.0[0] ^= 1,
        2 => k.mine.0[0] ^= 1,
        3 => k.run.fourth[0] ^= 1,
        4 => k.seed.0[63] ^= 1,
        5 => k.i ^= 1,
        6 => k.run.round ^= 8,
        7 => k.pledge[63] ^= 1,
        8 => k.run.d.did[63] ^= 1,
        9 => k.run.view[63] ^= 1,
        10 => k.run.first[63] ^= 1,
        11 => k.run.salt[63] ^= 1,
        12 => k.run.rho[31] ^= 1,
        13 => k.run.d.row.nc ^= 1,
        14 => *k.pairs.0.last_mut().expect("a key") ^= 1,
        15 => k.seeds.0.fill(0),
        17 => k.run.holders[0] &= !2,
        18 => *k.run.holders.last_mut().expect("a set") ^= 1 << 63,
        19 => k.held[0] ^= 1,
        20 => *k.held.last_mut().expect("a place") ^= 1 << 63,
        21 => k.pairs.0[0] ^= 1,
        22 => k.seeds.0[0] ^= 1,
        _ => *k.seeds.0.last_mut().expect("a seed") ^= 1,
    }
}
/// The same in a run that waits for its check.
pub fn slip_search(s: &mut Search, which: u8) {
    slip(&mut s.run, which);
}
/// The secrets of a run between two rounds, with those that the round in hand formed and dropped.
pub fn secrets(k: &KeyGen) -> Vec<(&'static str, Vec<u8>)> {
    let others = || (1..k.run.d.n() + 1).filter(|&j| j != k.i);
    let mut out = vec![("run", k.root.0.to_vec())];
    out.push(("identity seed", ramp::sub_seed(&k.seed.0, b"identity").0.to_vec()));
    out.push(("dz", ramp::sub_seed64(&k.seed.0, b"kem").0.to_vec()));
    out.extend((1..9).map(|r| ("coin of a signature", k.draw(b"sig", r).0.to_vec())));
    out.extend(others().map(|j| ("coins", k.draw(b"kem-coins", u64::from(j)).0.to_vec())));
    out.extend(others().map(|j| ("shared key or pair key", k.pair(j).0.to_vec())));
    out.extend(k.seeds.0.chunks(32).filter(|x| *x != [0; 32]).map(|x| ("seed", x.to_vec())));
    if k.run.round >= 2 {
        let pads = |j| family::dealt(&k.run.holders, k.i, j).into_iter().map(move |at| (j, at));
        out.extend(others().flat_map(pads).map(|(j, at)| ("pad", ramp::seal(&k.pair(j).0, at).0.to_vec())));
    }
    if k.run.round >= 5 {
        let mask = |j| ramp::keygen_mask(&k.pair(j).0, &k.run.salt, 32).0.to_vec();
        out.extend(others().map(|j| ("mask", mask(j))));
        let (row, mut sigma) = (&k.run.d.row, vec![[0i32; 256]; k.run.d.row.both()]);
        for (seed, &at) in k.seeds.0.chunks(32).zip(&k.held) {
            assert!(shares::piece(row, &shares::piece_shape(row), seed, &k.run.salt, at, &mut sigma));
            out.push(("piece", sigma[0][..8].iter().flat_map(|v| v.to_le_bytes()).collect()));
        }
        sigma.fill([0; 256]);
        if k.add_dealt(&mut sigma) && sigma[0] != [0; 256] {
            let t = image(&matrix(k.run.d.row.set, &k.run.rho).unwrap(), &sigma);
            out.push(("sum of pieces", sigma[0][..8].iter().flat_map(|v| v.to_le_bytes()).collect()));
            let lifted = ring::lifted(&sigma[0]);
            out.push(("sum mod q", lifted[..8].iter().flat_map(|v| v.to_le_bytes()).collect()));
            out.push(("image", t.0[0][..8].iter().flat_map(|v| v.to_le_bytes()).collect()));
        }
    }
    out
}
