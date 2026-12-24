
/// Rank 1, short projections and few openings. Ids 12 to 15: plain, tagged, verifiable, batch; 0x80 to 0xbf: 16 of each.
pub fn toy(id: u8) -> Suite {
    let kind = if id < 16 { id - 12 } else { (id - 0x80) / 16 };
    let mut s = if kind < 2 { P192T } else { V192 };
    if kind == 0 {
        s.tau = 1;
        s.fh_sq = 0;
    }
    s.id = id;
    s.n = 1;
    s.m = 1;
    s.slots = s.s;
    s.fold = 3;
    if kind == 3 {
        s.mode = MODE_BATCH;
        s.cts = 2;
        s.slots = 16;
        s.n_main = 2;
        s.reps = 3;
    }
    let h = s.deg / 2;
    s.j1 = 8;
    s.j2 = 8;
    s.client = ClientNizk { log_d: 8, k: 48, rows: (s.cts * (1 + s.tau) * s.deg + 63) / 48, mu: 4 + s.cts, ell: 3, eta: 2, grind: 0 };
    s.pk.k = 32;
    s.pk.log_d = 8;
    s.pk.ell = 3;
    s.pk.eta = 2;
    s.pk.rho = 2;
    s.pk.grind = 0;
    s.pk.jg = 8;
    s.pk.groups[0] = Group { first: 0, count: 2 * s.tau, f2: 4000, fb: 12, spectral: true, nb: 22, bd: [(1 << 22) - 1; 128] };
    s.pk.groups[1] = Group { first: 2 * s.tau, count: s.tau, f2: 2000, fb: 11, spectral: false, nb: 0, bd: NO_BD };
    s.pk.groups[2] = Group { first: 3 * s.tau, count: s.tau, f2: 16000000, fb: 24, spectral: false, nb: 0, bd: NO_BD };
    s.pk.rows = (4 * s.tau * s.deg + 23 * h) / 32 + 3;
    s
}

pub fn suite(id: u8) -> Option<Suite> {
    if id / 4 == 3 || id / 64 == 2 { Some(toy(id)) } else { real_suite(id) }
}
