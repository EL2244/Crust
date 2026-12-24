//! The groups on which the plays on key generation run, and what the plays share.
#![allow(dead_code)]
pub use attacks_glaze::keygen::*;
pub use attacks_glaze::{forges, report};
pub use glaze::ring::Int;
pub use harness::seed::Seeds;
pub use mldsa::Poly;

/// Machines and their description.
pub struct Rig {
    pub machines: Vec<Machine>,
    pub plan: Plan,
    pub seeds: Seeds,
}

impl Rig {
    /// Seven machines on rows 1 and 101 (5 of 7, ML-DSA-65), which sign on row 101. With lab set, the key is recentred
    /// as those of 13 of 19 and above are.
    pub fn new(sets: &[u32], lab: bool) -> Rig {
        let seeds = Seeds::Fixed("attacks-glaze/keygen");
        let machines = machines(7, seeds);
        Rig { plan: Plan::new(&[1, 101], sets, lab, &machines), machines, seeds }
    }

    /// Nineteen machines on rows 7 and 107 (13 of 19, recentred), with two listed sets.
    pub fn large() -> Rig {
        let seeds = Seeds::Fixed("attacks-glaze/keygen-large");
        let machines = machines(19, seeds);
        Rig { plan: Plan::new(&[7, 107], &[0x1fff, 0x7ffc0], false, &machines), machines, seeds }
    }

    /// The count and the bytes of a numbered run at each party.
    pub fn starts(&self, run: u32) -> Vec<Start> {
        (0..self.plan.n()).map(|i| Start(run, self.seeds.get("run", i, run.into()))).collect()
    }

    /// Round 1 of a numbered run.
    pub fn ring(&self, run: u32) -> Ring<'_> {
        Ring::start(&self.plan, &self.machines, &self.starts(run)).expect("a run starts")
    }

    /// The machines of these parties.
    pub fn of(&self, parties: &[usize]) -> Vec<&Machine> {
        parties.iter().map(|&i| &self.machines[i]).collect()
    }

    /// All seeds of the runs of these parties.
    pub fn held(&self, parties: &[usize], run: u32, ring: &Ring) -> Held {
        let runs: Vec<_> = parties.iter().map(|&i| (&self.machines[i], self.starts(run)[i])).collect();
        self.plan.held(&runs, ring.sent(1))
    }

    /// The other parties.
    pub fn others(&self, parties: &[usize]) -> Vec<usize> {
        (0..self.plan.n()).filter(|i| !parties.contains(i)).collect()
    }

    /// The name of the class in a printed line.
    pub fn class(&self) -> &'static str {
        if self.plan.lab { "recentred" } else { "plain" }
    }

    /// The keys of a set on row 101, from strings by party.
    pub fn keys(
        &self,
        record: &[u8],
        cert: &[u8],
        set: &[usize],
        string: impl Fn(usize) -> Vec<u8>,
    ) -> Vec<glaze::session::Key> {
        let key = |&i: &usize| {
            keys(&self.plan.load(record, i, &string(i), cert).expect("a string loads"), 101, set)
        };
        set.iter().map(key).collect::<Result<_, _>>().expect("keys")
    }

    /// The group of a certified record on row 101, with blocks of two attempts.
    pub fn group(&self, record: &[u8], cert: &[u8]) -> std::sync::Arc<glaze::session::Group> {
        group(&self.plan, record, cert, 101, 2)
    }
}

/// A short vector of the adversary's choice.
pub fn short(polys: usize) -> Vec<Int> {
    let mut stream = hk("a vector of the adversary", &[]);
    (0..polys).map(|_| std::array::from_fn(|_| i64::from(stream.byte() % 9) - 4)).collect()
}

/// The judge of a planted or recovered key: whether the record passes (G8), and whether s1 signs under it.
pub fn judged(plan: &Plan, record: &[u8], certificate: &[u8], s1: &[Int]) -> String {
    match plan.verify(record, certificate) {
        None => "no certificate".into(),
        Some(public) if forges(&public.pk, s1) => "certified, and a forgery passes".into(),
        Some(_) => "certified, and no forgery".into(),
    }
}

/// The outcome of a play, or the refusal that ends it.
pub fn told(outcome: Result<String, Stop>) -> String {
    outcome.unwrap_or_else(|stop| stop.to_string())
}

/// These messages with the values for all of some parties replaced.
pub fn with(sent: &[Message], values: &[(usize, Vec<u8>)]) -> Vec<Message> {
    let mut out = sent.to_vec();
    values.iter().for_each(|(j, x)| out[*j].all = x.clone());
    out
}

/// The count of equal values.
pub fn equal(a: &[Int], b: &[Int]) -> usize {
    a.as_flattened().iter().zip(b.as_flattened()).filter(|(a, b)| a == b).count()
}

/// A shift of u_0 under its bound that clears the low 19 bits of each value of t, wherever there is one.
pub fn clearing(plan: &Plan, u0: &[Poly], t: &[Poly]) -> Vec<Poly> {
    let l = plan.row.format.l();
    let value = |r: usize, c: usize| {
        let (u, low) = (mldsa::ring::centre(u0[l + r][c]), (t[r][c] % (1 << 19)) as i32);
        let above = (low - (1 << 19)).max(t[r][c] as i32 - mldsa::Q as i32);
        [low, above].into_iter().find(|d| (u + d).abs() < BOUND).unwrap_or(0)
    };
    (0..t.len()).map(|r| std::array::from_fn(|c| mldsa::ring::from_signed(value(r, c)))).collect()
}

/// The count of values of t whose low 19 bits are zero.
pub fn cleared(plan: &Plan, record: &[u8], certificate: &[u8]) -> String {
    let t = plan.opened(record).1;
    let count = t.as_flattened().iter().filter(|&&x| x % (1 << 19) == 0).count();
    match plan.verify(record, certificate) {
        None => "no certificate".into(),
        Some(_) => format!("certified, and {count} of {} values of t end in 19 zero bits", 256 * t.len()),
    }
}

/// The rounds from 3 on, where cheaters who follow rounds 1 and 2 commit to changed openings. They see the honest
/// messages of round 3 first, so their own runs give them their openings. It gives the record and its certificate.
pub fn committed(
    g: &Rig,
    ring: &mut Ring,
    cheaters: &[usize],
    change: impl Fn(usize, &mut Vec<u8>),
) -> Result<(Vec<u8>, Vec<u8>), Stop> {
    let (honest, sid) = (g.others(cheaters), ring.until(3)?.names().sid);
    ring.truly(3, cheaters)?;
    let changed = |&c: &usize| {
        let mut opening = ring.sent(4)[c].all.clone();
        change(c, &mut opening);
        (c, opening)
    };
    let openings: Vec<_> = cheaters.iter().map(changed).collect();
    let coms: Vec<_> = openings.iter().map(|(c, op)| (*c, g.plan.com(&sid, *c, op))).collect();
    let shown = with(ring.sent(3), &coms);
    ring.some(3, &honest, |_| shown.clone())?;
    let shown = with(ring.sent(4), &openings);
    ring.some(4, &honest, |_| shown.clone())?;
    let record = ring.end(honest[0]).record.clone();
    let certificate = ring.certificate(&record, &g.of(cheaters));
    Ok((record, certificate))
}

/// A copy of the run of party 0 beside the recorded messages of parties 1 and 2. The cheaters deal it these seeds and
/// fit their tags. It gives the copy after round 3 with its message, or its refusal.
pub fn fed(g: &Rig, ring: &Ring, cheaters: &[usize], other: &Held) -> Result<(Run, Message), Stop> {
    let (p, starts, sid) = (&g.plan, g.starts(1), ring.names().sid);
    let (mut first, mut second) = (ring.sent(1).to_vec(), ring.sent(2).to_vec());
    for &c in cheaters {
        first[c].to[0] = p.seal(&g.machines[c], &starts[c], &first[c].all, 0, other);
        second[c].to[0] = p.same(&sid, &g.machines[c], 0, &first, other);
    }
    p.copy(&g.machines[0], &starts[0], &[reply(&first, 0), reply(&second, 0)])
}

/// c times each polynomial of a vector.
pub fn times(c: &Int, x: &[Int]) -> Vec<Int> {
    x.iter().map(|p| glaze::ring::mul_sparse(c, p)).collect()
}

/// The values modulo m.
pub fn modulo(x: &[Int], m: i64) -> Vec<Int> {
    x.iter().map(|p| p.map(|v| v.rem_euclid(m))).collect()
}

/// The part of the scaled share of party i in a set that these seeds give.
pub fn known_share(p: &Plan, names: &Names, held: &Held, i: usize, set: &[usize]) -> Vec<Int> {
    let scale = glaze::list::scale(&p.row);
    p.pieces(
        names,
        held,
        |h| if h >> i & 1 == 1 { scale / i64::from((h & set_of(set)).count_ones()) } else { 0 },
    )
}

/// The first release of these keys, on dealt coins that are moved into the window.
pub fn release(
    g: &Rig,
    record: &[u8],
    cert: &[u8],
    keys: Vec<glaze::session::Key>,
) -> Result<Release, glaze::session::Abort> {
    let group = g.group(record, cert);
    let signers = keys.into_iter().map(|k| glaze::session::Signer::new(group.clone(), k)).collect();
    Ok(releases(&group, signers, 3, true, b"approved", g.seeds)?.remove(0))
}
