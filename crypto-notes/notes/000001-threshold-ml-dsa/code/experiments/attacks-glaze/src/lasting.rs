//! Set-ups of a lasting store that are played again from a recording, and solvers for linear equations on integers.
//!
//! A first run stores. Then party 0 holds no store, as on a disk that is put back, and starts again on its old bytes
//! and count. The coordinator plays the recorded messages of all honest partners, which take no part, and one corrupt
//! partner runs live on its old bytes. It changes one draw, the root of its first tree of transfers toward party 0,
//! and so it holds other digits.

/// The party whose bytes and count repeat.
pub const VICTIM: usize = 0;

/// The store and the list of marks that a run leaves.
pub type Files = [Vec<u8>; 2];

/// What a party does after a reply.
pub enum Said {
    /// It sends this message.
    Send(Vec<u8>),
    /// It stores.
    Stored(Files),
}

/// A party after its start: the first message, and the call on each reply.
pub type Seat<'a> = (Vec<u8>, Box<dyn FnMut(&[u8]) -> Result<Said, String> + Send + 'a>);
/// The coordinator: the replies to the messages of a round, and at the end the name of the store.
pub type Hub<'a> = Box<dyn FnMut(&[Vec<u8>]) -> Result<(Vec<Vec<u8>>, Option<[u8; 64]>), String> + 'a>;

/// A run that passed.
pub struct Run {
    /// The messages, by round and party.
    pub sent: Vec<Vec<Vec<u8>>>,
    /// What each live party stored.
    pub files: Vec<Option<Files>>,
    /// The name of the store.
    pub name: [u8; 64],
}

impl Run {
    /// The files of a party that ran live.
    pub fn of(&self, party: usize) -> &Files {
        self.files[party].as_ref().expect("a live party")
    }
}

/// A run of the live seats, where the recording speaks for the empty ones. An error names round, party and refusal.
pub fn play(mut hub: Hub, seats: Vec<Option<Seat>>, recorded: Option<&Run>) -> Result<Run, String> {
    let taped = |round: usize, p: usize| recorded.expect("a recording").sent[round][p].clone();
    let (first, mut steps): (Vec<_>, Vec<_>) = seats.into_iter().map(Option::unzip).unzip();
    let mut live: Vec<Option<Vec<u8>>> = first;
    let mut sent = Vec::new();
    for round in 0.. {
        let fill = |(p, x): (usize, Option<Vec<u8>>)| x.unwrap_or_else(|| taped(round, p));
        let messages = Vec::from_iter(live.into_iter().enumerate().map(fill));
        let (replies, name) = hub(&messages).map_err(|why| format!("round {round}, coordinator: {why}"))?;
        sent.push(messages);
        let said = std::thread::scope(|s| {
            let mut running = Vec::new();
            for (step, reply) in steps.iter_mut().zip(&replies) {
                let thread = std::thread::Builder::new().stack_size(1 << 24);
                running.push(step.as_mut().map(|step| thread.spawn_scoped(s, move || step(reply))));
            }
            let end = |t: std::io::Result<std::thread::ScopedJoinHandle<_>>| t.expect("a thread").join();
            Vec::from_iter(running.into_iter().map(|t| t.map(|t| end(t).expect("a party ends"))))
        });
        let (mut next, mut files) = (Vec::new(), Vec::new());
        for (p, x) in said.into_iter().enumerate() {
            match x.transpose().map_err(|why| format!("round {round}, party {p}: {why}"))? {
                Some(Said::Send(message)) => next.push(Some(message)),
                Some(Said::Stored(left)) => files.push(Some(left)),
                None if name.is_some() => files.push(None),
                None => next.push(None),
            }
        }
        if let Some(name) = name {
            return Ok(Run { sent, files, name });
        }
        live = next;
    }
    unreachable!()
}

/// A start of a party on a count and 64 bytes.
pub type Start<'a> = &'a dyn Fn(usize, u64, &[u8; 64]) -> Seat<'a>;

/// The parties of one key.
pub struct Cast<'a> {
    /// N.
    pub parties: usize,
    /// A new coordinator.
    pub hub: &'a dyn Fn() -> Hub<'a>,
    /// A party on the crate.
    pub honest: Start<'a>,
    /// A party on the build with the changed draw.
    pub changed: Start<'a>,
}

/// The 64 bytes of a party in a run.
pub fn bytes(party: usize, run: u64) -> [u8; 64] {
    harness::seed::Seeds::Fixed("attacks-glaze/set-up").get("start", party, run)
}

impl Cast<'_> {
    /// All parties follow the steps.
    pub fn first(&self) -> Run {
        let seats = (0..self.parties).map(|i| Some((self.honest)(i, 0, &bytes(i, 0))));
        play((self.hub)(), seats.collect(), None).expect("a set-up passes")
    }

    /// The replay, with party 0 on this count and on the bytes of this run.
    pub fn replay(&self, first: &Run, cheater: usize, count: u64, run: u64) -> Result<Run, String> {
        let seat = |i| match i {
            VICTIM => Some((self.honest)(i, count, &bytes(i, run))),
            _ if i == cheater => Some((self.changed)(i, 0, &bytes(i, 0))),
            _ => None,
        };
        play((self.hub)(), (0..self.parties).map(seat).collect(), Some(first))
    }

    /// The replay on the old bytes and count, beside a partner that changes nothing.
    pub fn unchanged(&self, first: &Run, partner: usize) -> Run {
        Cast { changed: self.honest, ..*self }.replay(first, partner, 0, 0).expect("the replay passes")
    }

    /// A second set-up among live parties, in which the cheater alone keeps its bytes and count.
    pub fn second(&self, cheater: usize) -> Run {
        let seat = |i| match i == cheater {
            true => Some((self.changed)(i, 0, &bytes(i, 0))),
            false => Some((self.honest)(i, 1, &bytes(i, 1))),
        };
        play((self.hub)(), (0..self.parties).map(seat).collect(), None).expect("a set-up passes")
    }

    /// The refusals of the replay under the next count, and under new bytes.
    pub fn refusals(&self, first: &Run, cheater: usize) -> String {
        let end = |count, run| self.replay(first, cheater, count, run).err().unwrap_or("stored".into());
        format!("next count: {}; new bytes: {}", end(1, 0), end(0, 1))
    }
}

/// The count of entries that agree, and that of all entries, in words.
pub fn agree<T: PartialEq>(found: &[T], truth: &[T]) -> String {
    format!("{} of {}", found.iter().zip(truth).filter(|(a, b)| a == b).count(), truth.len())
}

/// x to the power e modulo p.
fn power(mut x: u128, mut e: u128, p: u128) -> u128 {
    let mut out = 1;
    while e > 0 {
        out = if e & 1 == 1 { out * x % p } else { out };
        (x, e) = (x * x % p, e >> 1);
    }
    out
}

/// The prime 2^58 - 27.
const PRIME: u64 = (1 << 58) - 27;

fn centred(x: u128) -> i128 {
    if x > PRIME as u128 / 2 { x as i128 - PRIME as i128 } else { x as i128 }
}

/// Elimination modulo the prime, on equations whose last entry is the right side. It gives one row for each of the
/// first unknowns.
fn eliminated(equations: &[Vec<i64>]) -> Result<Vec<Vec<u128>>, String> {
    let p = PRIME as u128;
    let residues = |row: &Vec<i64>| Vec::from_iter(row.iter().map(|x| x.rem_euclid(PRIME as i64) as u128));
    let (mut rows, unknowns) = (Vec::from_iter(equations.iter().map(residues)), equations[0].len() - 1);
    let rank = rows.len().min(unknowns);
    for c in 0..rank {
        let at = (c..rows.len()).find(|&r| rows[r][c] != 0).ok_or("some equations follow from others")?;
        rows.swap(c, at);
        let inverse = power(rows[c][c], p - 2, p);
        let top = Vec::from_iter(rows[c].iter().map(|x| x * inverse % p));
        for row in rows.iter_mut() {
            let factor = p - row[c];
            (c..=unknowns).for_each(|x| row[x] = (row[x] + factor * top[x]) % p);
        }
        rows[c] = top;
    }
    if rows[rank..].iter().any(|r| r[unknowns] != 0) {
        return Err("the equations contradict each other".into());
    }
    rows.truncate(rank);
    Ok(rows)
}

/// The integer solution of equations that fix all unknowns. An error tells what is missing.
pub fn solve(equations: &[Vec<i64>]) -> Result<Vec<i64>, String> {
    let (rows, unknowns) = (eliminated(equations)?, equations[0].len() - 1);
    if rows.len() < unknowns {
        return Err(format!("too few equations for {unknowns} unknowns"));
    }
    Ok(rows.iter().map(|r| centred(r[unknowns]) as i64).collect())
}

/// LLL on rows, with exact inner products and the orthogonal parts in floating point [Nguyen and Stehlé, Eurocrypt
/// 2005]. Sums may wrap on the way, since each result fits.
fn lll(b: &mut [Vec<i128>]) {
    let n = b.len();
    let dot = |x: &[i128], y: &[i128]| x.iter().zip(y).map(|(a, b)| a * b).sum::<i128>();
    let mut g = Vec::from_iter((0..n).map(|i| Vec::from_iter((0..n).map(|j| dot(&b[i], &b[j])))));
    let (mut r, mut mu, mut k) = (vec![vec![0f64; n]; n], vec![vec![0f64; n]; n], 1);
    r[0][0] = g[0][0] as f64;
    while k < n {
        loop {
            for j in 0..k {
                r[k][j] = g[k][j] as f64 - (0..j).map(|i| mu[j][i] * r[k][i]).sum::<f64>();
                mu[k][j] = r[k][j] / r[j][j];
            }
            if mu[k][..k].iter().all(|x| x.abs() <= 0.51) {
                break;
            }
            for j in (0..k).rev() {
                let x = mu[k][j].round();
                if x != 0.0 {
                    (0..j).for_each(|i| mu[k][i] -= x * mu[j][i]);
                    let (x, less) =
                        (x as i128, |a: i128, x: i128, b: i128| a.wrapping_sub(x.wrapping_mul(b)));
                    (0..b[k].len()).for_each(|i| b[k][i] = less(b[k][i], x, b[j][i]));
                    (0..n).for_each(|i| g[k][i] = less(g[k][i], x, g[j][i]));
                    (0..n).for_each(|i| g[i][k] = if i == k { less(g[k][k], x, g[k][j]) } else { g[k][i] });
                }
            }
        }
        let mut left = vec![g[k][k] as f64; k + 1];
        (0..k).for_each(|j| left[j + 1] = left[j] - mu[k][j] * r[k][j]);
        let mut to = k;
        while to > 0 && 0.99 * r[to - 1][to - 1] > left[to - 1] {
            to -= 1;
        }
        b[to..=k].rotate_right(1);
        g[to..=k].rotate_right(1);
        g.iter_mut().for_each(|row| row[to..=k].rotate_right(1));
        (r[to], mu[to]) = (r[k].clone(), mu[k].clone());
        r[to][to] = left[to];
        k = to + 1;
    }
}

/// The integer solution whose last entries have about this size, where the equations leave some unknowns free. The
/// lattice holds the free unknowns and the last of the fixed ones, as many as read says.
pub fn short(equations: &[Vec<i64>], read: usize, size: i128) -> Result<Vec<i64>, String> {
    let (rows, unknowns) = (eliminated(equations)?, equations[0].len() - 1);
    let (fixed, p) = (rows.len(), PRIME as u128);
    let (free, used) = (unknowns - fixed, &rows[fixed - read..]);
    let mut basis = vec![vec![0i128; read + free + 1]; read + free + 1];
    for i in 0..basis.len() {
        basis[i][i] = if i < read { PRIME as i128 } else { [1, size][(i == read + free) as usize] };
        for x in 0..if i < read { 0 } else { read } {
            let entry = used[x][fixed + i - read];
            basis[i][x] = centred(if i < read + free { (p - entry) % p } else { entry });
        }
    }
    lll(&mut basis);
    let found = basis.iter().find(|v| v[read + free].abs() == size && v.iter().all(|x| x.abs() < 32 * size));
    let found = found.ok_or("no short solution")?;
    let last = Vec::from_iter(found[read..read + free].iter().map(|x| x * found[read + free].signum()));
    let term = |row: &[u128], j: usize| row[fixed + j] * last[j].rem_euclid(PRIME as i128) as u128 % p;
    let first = |row: &Vec<u128>| centred((0..free).fold(row[unknowns], |x, j| (x + p - term(row, j)) % p));
    Ok(rows.iter().map(first).chain(last.iter().copied()).map(|x| x as i64).collect())
}
