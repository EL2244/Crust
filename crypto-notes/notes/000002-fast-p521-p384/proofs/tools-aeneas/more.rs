
// Further cases, which more.py appends to copies of cases.rs and, from the mark on, public.rs.

fn first(x: Option<u64>, y: Option<u64>) -> Option<u64> {
    let a = x?;
    let b = y?;
    Some(a ^ b << 1)
}

fn odd(x: u64) -> Option<u64> {
    if x & 1 == 1 {
        Some(x)
    } else {
        None
    }
}

/// The functions of core that FunsExternal models.
fn modelled(x: &[u64], out: &mut [u64]) {
    let (a, b) = (x[1], x[2]);
    out[0] = match x[0] {
        0 => a.pow(x[3] as u32),
        1 => (a as u32).trailing_zeros() as u64,
        2 => a.trailing_zeros() as u64,
        3 => (a as i32).unsigned_abs() as u64,
        4 => (a as u32).ilog2() as u64,
        5 => (a as usize).next_multiple_of(b as usize) as u64,
        6 => (a as usize).next_multiple_of(x[3] as usize) as u64,
        7 => check(a < b).is_err() as u64,
        _ => match first(odd(a), odd(b)) {
            Some(z) => z,
            None => 2,
        },
    }
}

fn chosen(x: &[u64], out: &mut [u64]) {
    let f = Field::choose(if x[0] & 1 == 0 { 384 } else { 521 }, Cpu(x[1] as u32));
    put(out, 0, &[f.kind as u64, f.set as u64, f.last, f.choice(), f.either(BASE, 1, 2) as u64, f.either(TIMES, 1, 2) as u64]);
    put(out, 6, &[f.routed() as u64, f.sums() as u64, f.opens() as u64, f.divides() as u64, f.knows(x[2]) as u64]);
    let r = f.routine(BASE + x[3]);
    put(out, 11, &[r.number as u64, r.stack as u64, given(x[1], 5, 7), also(x[2], x[1], 10, 1)]);
}

fn settings(x: &[u64], out: &mut [u64]) {
    let c = Parameters::new(if x[0] & 1 == 0 { 384 } else { 521 }, Cpu(x[1] as u32), x[2] as usize);
    put(out, 0, &c.constants);
    for i in 0..4 {
        shape_words(&c.shapes[i], out, 180 + 27 * i);
        put(out, 205 + 27 * i, &[c.shapes[i].join as u64, c.shapes[i].shift as u64]);
    }
}

/// The programs for each field, method and layout.
fn methods(x: &[u64], out: &mut [u64]) {
    let mut f = field(if x[0] < 13 { x[0] } else { x[0] - 9 });
    if x[0] == 13 {
        f.kind = Kind::Narrow384;
    }
    if x[0] == 14 {
        f.kind = Kind::Narrow521;
    }
    let (mut k, mut w, method) = (Parameters::new(f.bits, Cpu(0), 0).constants, Work::new(), x[1] as usize);
    let n = PARAMETERS[f.bits / 521][1];
    let public = Shape::new(&f, method, PUBLIC, &n, &mut k);
    let secret = Shape::new(&f, method, SECRET, &n, &mut k);
    let once = Shape::new(&f, method, ONCE, &n, &mut k);
    let shapes = [public, secret, once, Shape { sides: 1, join: FROM_START, ..public }];
    let c = Parameters { field: f, method, shapes, constants: k, b: [0; 9] };
    w.p.open(f, false);
    let (start, made, windows) = w.p.write_programs(&c, &mut out[PROGRAMS + 4..]);
    for i in 0..PROGRAMS + 1 {
        out[i] = start[i] as u64;
    }
    put(out, PROGRAMS + 1, &[made as u64, windows[0] as u64, windows[1] as u64]);
}

fn step(x: &[u64], out: &mut [u64]) {
    let (code, s) = crate::chains::STEPS[x[0] as usize];
    put(out, 0, &[code, s[0] as u64, s[1] as u64, s[2] as u64, s[3] as u64, CHAINS[x[0] as usize / 14 % 10][x[0] as usize % 14] as u64]);
}

/// Functions of core that only the newer files call.
fn newer(x: &[u64], out: &mut [u64]) {
    let (mut sum, a, b) = (0u32, x[0], x[1]);
    for i in (x[2] as u32)..(x[3] as u32) {
        sum += i;
    }
    put(out, 0, &[a.leading_zeros() as u64, odd(a).is_some() as u64, x[4..4 + (a & 1) as usize].is_empty() as u64, ([a, b] != [b, a]) as u64]);
    put(out, 4, &[sum as u64, (a as i32 + b as i32) as u64, ((a as i32) < b as i32) as u64]);
}

/// The further programs for each field.
fn further(x: &[u64], out: &mut [u64]) {
    let (f, mut k, mut w) = (field(x[0]), [0; SLOT * CONSTANTS], Work::new());
    let n = PARAMETERS[f.bits / 521][1];
    let public = Shape::new(&f, 0, PUBLIC, &n, &mut k);
    let secret = Shape::new(&f, 0, SECRET, &n, &mut k);
    let once = Shape::new(&f, 0, ONCE, &n, &mut k);
    w.p.open(f, false);
    public::programs(&mut w.p, &[public, secret, once, Shape { sides: 1, join: FROM_START, ..public }], out);
}

fn eight<const L: usize>(x: &[u64], at: usize) -> public::Secrets<L, 8> {
    let mut s = [[0; L]; 8];
    for i in 0..8 {
        s[i] = bytes(x, at);
        s[i][L - 1] ^= i as u8;
    }
    public::Secrets(s)
}

fn product<const L: usize>(e: &public::Extra<L>, w: &mut Work, y: &[u64], q: &Point<L>, out: &mut [u64]) {
    let mut product = public::Secrets([[9; L]; 2]);
    out[0] |= 4 * e.multiply(w, &mut product, &Secret(bytes(y, 9)), q, &Secret(bytes(y, 18))).is_ok() as u64;
    put_bytes(out, 1, product.0.as_flattened());
}

fn eights<const L: usize>(e: &public::Extra<L>, w: &mut Work, y: &[u64], out: &mut [u64]) {
    let (mut points, mut signatures, digests) = ([[[9; L]; 2]; 8], [[[9; L]; 2]; 8], bytes::<80>(y, 22));
    out[0] |= 8 * e.public_keys8(w, &mut points, &eight(y, 0)).is_ok() as u64;
    out[0] |= 16 * e.sign8(w, &mut signatures, &eight(y, 0), &eight(y, 9), &digests[..y[32] as usize]).is_ok() as u64;
    put_bytes(out, 20, points[7].as_flattened());
    put_bytes(out, 40, signatures[7].as_flattened());
}

fn halves<const L: usize>(e: &public::Extra<L>, w: &mut Work, q: &Point<L>, digest: &[u8], rs: &Signature<L>, count: usize, out: &mut [u64]) {
    let (mut multiples, mut read, mut short) = ([*q; 6], [*q; 2], [0; 134]);
    out[0] |= 32 * e.multiples(w, &mut multiples[..count], q).is_ok() as u64;
    out[0] |= 64 * e.verify_multiples(w, &multiples[..count], digest, rs).is_ok() as u64;
    out[0] |= 128 * e.verify_even(w, q, digest, rs).is_ok() as u64;
    (short[0], short[L + 1]) = (2, 3);
    short[1..L + 1].copy_from_slice(&multiples[0].0[0]);
    short[L + 2..2 * L + 2].copy_from_slice(&multiples[1].0[0]);
    out[0] |= 256 * e.decompress(w, &mut read, &short[..2 * L + 2]).is_ok() as u64;
    put_bytes(out, 60, multiples[1].as_ref());
    put_bytes(out, 80, read[1].as_ref());
}

/// Claims [k]G = R + [h]A with R = [k]G and h = 0, under two keys.
fn claims<const L: usize>(e: &public::Extra<L>, w: &mut Work, q: &Point<L>, r: &Point<L>, k: [u8; L], random: [u8; 16], out: &mut [u64]) {
    let (claim, mut room) = (public::Claim { key: *q, r: *r, s: k, h: [0; L] }, [0; public::ROOM_WORDS]);
    let all = [claim, public::Claim { key: *r, ..claim }, claim];
    out[0] |= 512 * e.check_claim(w, &claim).is_ok() as u64;
    out[0] |= 1024 * e.check_claims(w, &mut room, &all, &[random, [1; 16], [200; 16]]).is_ok() as u64;
    out[100] = hash(&room);
}

fn calls<const L: usize>(c: &Curve<L>, e: &public::Extra<L>, w: &mut Work, y: &[u64], out: &mut [u64]) {
    let (d, k, all) = (Secret::<L>(bytes(y, 0)), Secret::<L>(bytes(y, 9)), bytes::<80>(y, 22));
    let digest = &all[..y[32] as usize];
    let mut q = or(c.public_key(w, &d), Point([[0; L]; 2]), &mut out[0], 1);
    let r = or(c.public_key(w, &k), Point([[0; L]; 2]), &mut out[0], 1);
    let mut rs = or(c.sign(w, &d, &k, digest), Signature([[0; L]; 2]), &mut out[0], 2);
    q = Point([flipped(q.0[0], y, 33), flipped(q.0[1], y, 42)]);
    rs = Signature([flipped(rs.0[0], y, 51), flipped(rs.0[1], y, 60)]);
    out[0] |= 2048 * c.check_point(w, &q).is_ok() as u64;
    product(e, w, y, &q, out);
    eights(e, w, y, out);
    halves(e, w, &q, digest, &rs, [2, 3, 6][y[18] as usize % 3], out);
    claims(e, w, &q, &r, flipped(k.0, y, 60), bytes(y, 19), out);
}

fn extended<const L: usize>(c: &Curve<L>, w: &mut Work, x: &[u64], out: &mut [u64]) {
    let mut words = [0; public::EXTRA_WORDS];
    if let Ok(e) = c.extend(&mut words, w) {
        calls(c, &e, w, x, out);
    }
}

fn extra<const L: usize>(x: &[u64], out: &mut [u64]) {
    let (mut words, mut w) = ([0; CURVE_WORDS], Work::new());
    if let Ok(c) = Curve::<L>::new(&mut words, &mut w, Cpu(0)) {
        extended(&c, &mut w, &x[1..], out);
    }
}

/// The word PACE, as each kind of call sets it.
fn paces(x: &[u64], out: &mut [u64]) {
    let (c, mut w) = (Parameters::new(if x[0] & 1 == 0 { 384 } else { 521 }, Cpu(x[1] as u32), x[2] as usize), Work::new());
    out[0] = c.memory_for_tables(&mut w.p).0[PACE];
    out[1] = c.memory_for_base(&mut w.p).0[PACE];
    c.pair(&mut w.p.m);
    out[2] = w.p.m.0[PACE];
    c.memory(&mut w.p);
    c.lean(&mut w.p.m, x[3]);
    out[3] = w.p.m.0[PACE];
    c.memory(&mut w.p);
    c.lean_for_sum(&mut w.p.m);
    out[4] = w.p.m.0[PACE];
    c.memory(&mut w.p);
    c.pace_two_combs(&mut w.p.m);
    out[5] = w.p.m.0[PACE];
}

/// A round of all calls under another method or layout.
fn other_round<const L: usize>(x: &[u64], out: &mut [u64]) {
    let (mut words, mut w) = ([0; CURVE_WORDS], Work::new());
    if let Ok(c) = Curve::<L>::with(&mut words, &mut w, Cpu(0), x[0] as usize) {
        put(out, 0, &[hash(c.programs), hash(c.public), hash(&c.secret[..c.c.shapes[SECRET].at[17]])]);
        round(&c, &mut w, &x[1..], &mut out[4..]);
    }
}

fn claim_at<const L: usize>(x: &[u64], at: usize) -> public::Claim<L> {
    let (key, r) = (Point([bytes(x, at), bytes(x, at + 9)]), Point([bytes(x, at + 18), bytes(x, at + 27)]));
    public::Claim { key, r, s: bytes(x, at + 36), h: bytes(x, at + 45) }
}

fn nine<const L: usize>(x: &[u64]) -> ([public::Claim<L>; 9], [[u8; 16]; 9]) {
    let (mut all, mut weights) = ([claim_at::<L>(x, 1); 9], [[0; 16]; 9]);
    for i in 0..9 {
        all[i] = claim_at(x, 1 + 56 * i);
        weights[i] = bytes(x, 55 + 56 * i);
    }
    (all, weights)
}

/// x holds a count, then nine claims with their weights.
fn any_claims<const L: usize>(e: &public::Extra<L>, w: &mut Work, x: &[u64], out: &mut [u64]) {
    let ((all, weights), mut room, count) = (nine::<L>(x), [0; public::ROOM_WORDS], x[0] as usize);
    out[0] |= e.check_claim(w, &all[0]).is_ok() as u64;
    out[1] = hash(&w.p.m.0);
    out[0] |= 2 * e.check_claims(w, &mut room, &all[..count], &weights[..count]).is_ok() as u64;
    out[2] = hash(&room);
}

fn put_points<const L: usize>(out: &mut [u64], points: &[Point<L>; 21]) {
    for i in 0..21 {
        put_bytes(out, 3 + 18 * i, &points[i].0[0]);
        put_bytes(out, 12 + 18 * i, &points[i].0[1]);
    }
}

/// x holds the numbers of points and of bytes, and the bytes.
fn roots<const L: usize>(e: &public::Extra<L>, w: &mut Work, x: &[u64], out: &mut [u64]) {
    let (mut points, all) = ([Point([[9; L]; 2]); 21], bytes::<1408>(x, 2));
    out[0] |= 4 * e.decompress(w, &mut points[..x[0] as usize], &all[..x[1] as usize]).is_ok() as u64;
    put_points(out, &points);
}

fn batches_of<const L: usize>(c: &Curve<L>, w: &mut Work, x: &[u64], out: &mut [u64]) {
    let mut words = [0; public::EXTRA_WORDS];
    if let Ok(e) = c.extend(&mut words, w) {
        roots(&e, w, x, out);
        any_claims(&e, w, &x[178..], out);
    }
}

fn batches<const L: usize>(x: &[u64], out: &mut [u64]) {
    let (mut words, mut w) = ([0; CURVE_WORDS], Work::new());
    if let Ok(c) = Curve::<L>::new(&mut words, &mut w, Cpu(0)) {
        batches_of(&c, &mut w, x, out);
    }
}

fn more(k: u64, x: &[u64], out: &mut [u64]) {
    match k {
        17 => modelled(x, out),
        18 => chosen(x, out),
        19 => settings(x, out),
        20 => methods(x, out),
        21 => step(x, out),
        22 => newer(x, out),
        23 => public::numbers(x, out),
        24 => further(x, out),
        25 => extra::<48>(x, out),
        26 => extra::<66>(x, out),
        27 => paces(x, out),
        28 => other_round::<48>(x, out),
        29 => other_round::<66>(x, out),
        30 => batches::<48>(x, out),
        _ => batches::<66>(x, out),
    }
}
// public.rs

#[cfg(cosim)]
pub(super) fn programs(p: &mut Program, shapes: &[Shape; 4], out: &mut [u64]) {
    let start = p.write_extra(shapes, &mut out[EXTRA + 1..]);
    for i in 0..EXTRA + 1 {
        out[i] = start[i] as u64;
    }
}

#[cfg(cosim)]
pub(super) fn numbers(x: &[u64], out: &mut [u64]) {
    let (mut a, b, i, j, n) = (number(x, 3), number(x, 12), x[1] as usize, x[2] as usize, PARAMETERS[x[2] as usize % 2][1]);
    match x[0] {
        0 => put(out, 0, &[length_of(&a) as u64, below(&a, &b) as u64, pitch(i) as u64, divides_six(j) as u64, first_share(j) as u64]),
        1 => put(out, 0, &[bits_at(&a, i), minus_row(i, j % 9) as u64, group_at(i, j % 9) as u64]),
        2 => {
            or_at(&mut a, i, b[0]);
            put(out, 0, &a)
        }
        3 => put(out, 0, &combine(a[0], &a, b[0], &b)),
        4 => put(out, 0, &shift_left(a, i)),
        5 => put(out, 0, quotients(a[0], b[0], 1 << 32 << (j % 31)).as_flattened()),
        6 => {
            a[8] = 0;
            let (u, v) = shorten(&n, &reduce(&shift_right(a, 1 + j % 60), &n), 100 + i / 4);
            put(out, 0, &u);
            put(out, 9, &v)
        }
        7 => put(out, 0, &minus(&size_of(&a), &b, &n)),
        8 => put(out, 0, &signs(&behind(a, &b, i / 2), i)),
        _ => put(out, 0, &from_bytes(&spare::<66>(j % 9).r.0[1])),
    }
}
