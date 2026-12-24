//! Random plays with much freedom for the adversary. The corrupt party draws anew, refuses, shows marks, withholds
//! commits and is repaired. Honest parties are late for long, restart from their disks at any time, miss deliveries
//! or lose their writes after the end. Replies come late to a request with the same bytes behind its stamp, also
//! under its name, lost requests arrive late, old requests come again without end, and a replaced coordinator drops
//! views or goes on for a while. The coordinator is replaced or restarts from its disk. tests/drive says when a play
//! ends well.
mod common;
mod drive;

use drive::*;
use nunatak_stateless::Abort;
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::coordinator::Status;
use nunatak_stateless::keygen::key::VALUES;
use nunatak_stateless::keygen::seeds::{self, Purpose};
use nunatak_stateless::keygen::wire::{self, Reply, Request};

fn kind(q: &Request) -> usize {
    q.encode()[0] as usize
}

struct Play {
    dice: Dice,
    purpose: Purpose,
    c: usize,
    /// For each kind of request, how the corrupt party treats it: 0 true, 1 silent, 2 refuses, 3 to 6 twisted, 7 at random.
    mode: [u64; 15],
    /// The count of its requests after which the corrupt party is silent, apart from hellos and dealings unless dead
    /// holds. With a chance of sulks in 3 it quits soon after it claims to lack bytes or draws anew.
    quits: u64,
    dead: bool,
    sulks: u64,
    /// Marks that honest parties showed, which the corrupt party shows as its own.
    marks: Vec<Vec<u8>>,
    asked: u64,
    draw: u8,
    /// An honest party is late at one kind of request until another kind was seen, for 25 requests at most.
    slow: (usize, usize, usize, u64),
    seen: [bool; 15],
    rough: u64,
    held: Vec<(usize, Vec<u8>, Vec<u8>)>,
    /// Whether the corrupt party also replays replies that it heard on the links, and changes bytes.
    hostile: bool,
    heard: Vec<Vec<u8>>,
    /// Requests that were lost on the way to an honest party, which arrive later, each once.
    late: Vec<(usize, Vec<u8>)>,
    /// Requests that honest parties were sent, which the network or a replaced coordinator sends again.
    old: Vec<(usize, Vec<u8>)>,
    /// Before one request in this many, without end, an old request is repeated or the view is dropped (0: never).
    noise: u64,
}

impl Play {
    fn corrupt(&mut self, m: &[u8], parties: &mut [Party]) -> Out {
        let (c, q) = (self.c, bare(m).unwrap());
        self.asked += 1;
        let mut mode = self.mode[kind(&q)];
        if mode == 7 {
            mode = self.dice.below(7);
        }
        if self.asked > self.quits && (self.dead || !matches!(q, Request::Hellos(_) | Request::Start)) {
            mode = 1;
        }
        let to = self.dice.below(4) as usize;
        if self.hostile && self.dice.below(3) == 0 {
            let mut out = match self.heard.len() as u64 {
                n if n > 0 && self.dice.below(2) == 0 => self.heard[self.dice.below(n) as usize].clone(),
                _ => parties[c].answer(m)?,
            };
            out[..64].copy_from_slice(&wire::answers(&pi(), c, m));
            for _ in 0..self.dice.below(3) {
                let span = if self.dice.below(2) == 0 { out.len() - 64 } else { (out.len() - 64).min(8) };
                let at = 64 + self.dice.below(span as u64) as usize;
                out[at] = self.dice.below(16) as u8;
            }
            return Ok(out);
        }
        if mode == 3 && matches!(common::kind(m), 2 | 12 | 16) && self.dice.below(3) < self.sulks {
            self.quits = self.asked + self.dice.below(3);
            return named(c, m, Reply::Missing(vec![(0, 1)]));
        }
        if mode != 1 && !self.marks.is_empty() && self.dice.below(6) == 0 {
            let old = &self.marks[self.dice.below(self.marks.len() as u64) as usize];
            return named(c, m, Reply::decode_named(old)?.1);
        }
        match (mode, &q) {
            (1, _) => return Err(Abort::Link),
            (2, _) => return Err(Abort::Order),
            (3 | 4, Request::Hellos(h)) => {
                self.draw = (self.draw + 1).min(3);
                let sigma =
                    seeds::purpose_seed(&secret(c), &pi(), self.draw, &[self.dice.below(200) as u8; 32]);
                let mut d = seeds::Dealing::make(c, self.draw, &sigma, &secret(c), &ids(), &pi(), h)?;
                if mode == 4 {
                    d.items.retain(|i| i.to != to);
                    d.resign(&secret(c), &ids(), &pi())?;
                }
                return named(c, m, Reply::Deal(d));
            }
            (3 | 4, Request::Start) if (self.seen[10] || (self.seen[2] && self.dead)) && self.draw < 3 => {
                if self.dice.below(3) < self.sulks {
                    self.quits = self.asked + self.dice.below(2);
                }
                self.draw += 1;
                redraw(&self.purpose, c, self.draw, self.dice.below(200) as u8, parties);
            }
            (3, _) if common::kind(m) == 16 && to < 2 => return named(c, m, Reply::Missing(vec![(0, 1)])),
            (4, _) if common::kind(m) == 16 && to < 2 => {
                return named(c, m, Reply::Complain(vec![(c + 1 + to) % 4]));
            }
            (3, Request::List { .. }) => return named(c, m, Reply::Missing(vec![(0, 1)])),
            (4, Request::List { .. }) => {
                return named(c, m, Reply::decode_named(&parties[c].answer(&Request::Marks.encode())?)?.1);
            }
            (3, Request::Ends { .. }) => return named(c, m, Reply::Complain(vec![to])),
            (3, Request::Marks) => {
                return named(c, m, Reply::Marks { mark: None, commits: None, last: None });
            }
            (3, Request::Repair { .. }) => return named(c, m, Reply::Missing(vec![(0, 1)])),
            _ => {}
        }
        let r = Reply::decode_named(&parties[c].answer(m)?)?.1;
        let spoil = |mut t: [[u8; 32]; 4]| {
            for j in 0..4 {
                if mode == 4 || j == to {
                    t[j] = [0; 32];
                }
            }
            t
        };
        let r = match (mode, r) {
            (0, r) => r,
            (5 | 6, Reply::Deal(mut d)) => {
                for i in d.items.iter_mut().filter(|i| i.to == to || mode == 6) {
                    let at = if self.dice.below(2) == 0 { 0 } else { 70 };
                    i.masked[at] ^= 1;
                }
                d.resign(&secret(c), &ids(), &pi())?;
                Reply::Deal(d)
            }
            (5, Reply::Accept { sig, mut points }) if !points.is_empty() => {
                points[0][0] = (points[0][0] + 1) % 8380417;
                Reply::Accept { sig, points }
            }
            (3 | 4, Reply::Commit { points, .. }) => Reply::Commit { sig: None, points },
            (5, Reply::Commit { sig, mut points }) if !points.is_empty() => {
                points[0][0] = (points[0][0] + 1) % 8380417;
                Reply::Commit { sig, points }
            }
            (3 | 4, Reply::Forward(mut f)) => {
                f.item.masked[0] ^= 1;
                f.resign(&secret(c), &ids(), &pi())?;
                Reply::Forward(f)
            }
            (3..=5, Reply::Proof { proof, tags }) => Reply::Proof { proof, tags: spoil(tags) },
            (4 | 5, Reply::Ends { ends, tags }) => Reply::Ends { ends, tags: spoil(tags) },
            (6, Reply::Ends { mut ends, tags }) => {
                ends[0] = (ends[0] + 1) % 8380417;
                Reply::Ends { ends, tags }
            }
            (3..=5, Reply::Vector { values, tags }) => Reply::Vector { values, tags: spoil(tags) },
            (6, Reply::Vector { mut values, tags }) => {
                values[0] = (values[0] + 1) % 8380417;
                Reply::Vector { values, tags }
            }
            (3, Reply::Final { sig, .. }) => Reply::Final { sig, given: Vec::new() },
            (4 | 5, Reply::Final { sig, mut given }) => {
                given.iter_mut().filter(|g| mode == 4 || g.to == to).for_each(|g| g.body[0] ^= 1);
                Reply::Final { sig, given }
            }
            (3..=5, Reply::Given(mut g)) => {
                g.body[0] ^= 1;
                Reply::Given(g)
            }
            (_, r) => r,
        };
        named(c, m, r)
    }

    /// What reaches honest party p before a request: late requests, now and then after a restart; an old request
    /// again; or one of a replaced coordinator, which moves the party to other squares, other cubes or another list.
    fn before(&mut self, p: usize, m: &[u8], parties: &mut [Party]) {
        if self.late.iter().any(|x| x.0 == p) && (self.rough == 0 || self.dice.below(9) == 0) {
            if self.rough > 0 && self.dice.below(2) == 0 {
                restart(&self.purpose, p, parties);
            }
            let (mine, rest): (Vec<_>, Vec<_>) = self.late.drain(..).partition(|x| x.0 == p);
            self.late = rest;
            for x in mine {
                let _ = parties[p].answer(&x.1);
            }
        }
        if self.noise > 0 && self.dice.below(self.noise) == 0 {
            let mine: Vec<&Vec<u8>> = self.old.iter().filter(|x| x.0 == p).map(|x| &x.1).collect();
            let other = match mine.len() as u64 {
                0 => None,
                n => Some(bare(mine[self.dice.below(n) as usize]).unwrap()),
            };
            let sent = match (self.dice.below(4), other) {
                (0, _) | (_, None) => {
                    Request::Commit { certificate: None, opened: vec![7; VALUES], windows: Vec::new() }
                }
                (1, Some(Request::Prove { windows, .. })) => {
                    Request::Prove { opened: vec![7; VALUES], windows }
                }
                (1, Some(Request::List { deals, .. })) if deals.len() > 1 => {
                    let (a, b) = (deals[deals.len() - 2].0.clone(), deals[deals.len() - 1].0.clone());
                    Request::List { list: vec![a, b], deals, forwards: Vec::new(), windows: Vec::new() }
                }
                (_, Some(q)) => q,
            };
            let _ = parties[p].answer(&sent.encode());
        }
        if self.old.len() < 40 {
            self.old.push((p, m.to_vec()));
        }
    }

    fn answer(&mut self, p: usize, m: &[u8], parties: &mut [Party]) -> Out {
        let k = kind(&bare(m)?);
        self.seen[k] = true;
        if p == self.c {
            return self.corrupt(m, parties);
        }
        if p == self.slow.0 && k == self.slow.1 && !self.seen[self.slow.2] && self.slow.3 > 0 {
            self.slow.3 -= 1;
            self.late.push((p, m.to_vec()));
            return Err(Abort::Link);
        }
        self.rough = self.rough.saturating_sub(1);
        self.before(p, m, parties);
        match if self.rough > 0 { self.dice.below(24) } else { 23 } {
            0 => Err(Abort::Link),
            1 | 2 | 9 | 10 => {
                self.late.push((p, m.to_vec()));
                Err(Abort::Link)
            }
            3 | 4 => {
                let out = parties[p].answer(m)?;
                self.held.push((p, m.to_vec(), out));
                Err(Abort::Link)
            }
            5 => {
                restart(&self.purpose, p, parties);
                Err(Abort::Link)
            }
            6 => {
                let out = parties[p].answer(m);
                restart(&self.purpose, p, parties);
                out
            }
            die @ (7 | 8) => {
                match self.held.iter().position(|h| h.0 == p && wire::unstamped(&h.1) == wire::unstamped(m)) {
                    Some(at) if die == 7 => renamed(p, m, &self.held.remove(at).2),
                    Some(at) => Ok(self.held.remove(at).2),
                    None => parties[p].answer(m),
                }
            }
            _ => {
                let out = parties[p].answer(m)?;
                if out[64] == 14 && self.marks.len() < 12 {
                    self.marks.push(out.clone());
                }
                if self.hostile && self.heard.len() < 60 {
                    self.heard.push(out.clone());
                }
                Ok(out)
            }
        }
    }
}

fn repairs(d: &mut Drive, play: &mut Play, passes: usize) -> Result<(), String> {
    let c = play.c;
    for pass in 0..passes {
        if d.c.status() != Status::Done {
            break;
        }
        if (0..4).all(|i| i == c || !d.c.owes_repair(i)) {
            d.judge(c).map_err(|e| format!("no repair due in pass {pass}: {e}"))?;
        }
        if pass == passes / 2 {
            (play.rough, play.slow.3) = (0, 0);
            for i in (0..4).filter(|&i| i != c) {
                d.lose[i].0 = 0;
            }
        }
        for i in 0..4 {
            if d.c.owes_repair(i) && d.c.repair(i) {
                if std::env::var("TRACE").is_ok() {
                    println!("repair {i}");
                }
                d.run(&mut |p, m, parties| play.answer(p, m, parties));
            }
        }
    }
    d.judge(c)
}

fn wild_play(seed: u64) -> Result<usize, String> {
    let mut dice = Dice(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let c = dice.below(4) as usize;
    let mut d = Drive::new(&[]);
    let mut mode = [0u64; 15];
    for k in 0..15 {
        mode[k] = [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 7][dice.below(12) as usize];
    }
    if dice.below(4) > 0 {
        (mode[0], mode[7]) = ([0, 3][dice.below(2) as usize], 1);
    }
    let quits = [2, 3, 4, 5, 6, 7, 8, 9, 12, 20, 1000, 1000][dice.below(12) as usize];
    let slow = ((c + 1 + dice.below(3) as usize) % 4, dice.below(11) as usize, dice.below(11) as usize, 25);
    let rough = [0, 20, 60, 120][dice.below(4) as usize];
    for i in 0..4 {
        d.lose[i] = if i == c {
            ([0, 1, 1000][dice.below(3) as usize], [Abort::Tag, Abort::Link][dice.below(2) as usize])
        } else {
            ([0, 0, 1, 4][dice.below(4) as usize], Abort::Link)
        };
    }
    let (takeover, loss) = (dice.below(10), dice.below(6));
    let noise = [0, 1, 1, 2, 5][dice.below(5) as usize];
    let restarts = [dice.below(30), dice.below(60), dice.below(12)];
    let purpose = d.purpose.clone();
    let (seen, held, heard, hostile) =
        ([false; 15], Vec::new(), Vec::new(), std::env::var("HOSTILE").is_ok());
    let mut play = Play {
        dice,
        purpose,
        c,
        mode,
        quits,
        dead: !seed.is_multiple_of(4),
        sulks: seed / 4 % 3,
        marks: Vec::new(),
        asked: 0,
        draw: 0,
        slow,
        seen,
        rough,
        held,
        hostile,
        heard,
        late: Vec::new(),
        old: Vec::new(),
        noise,
    };
    let tell = |e: String| format!("seed {seed}, corrupt {c}, takeover {takeover}, loss {loss}: {e}");
    if std::env::var("TRACE").is_ok() {
        println!(
            "corrupt {c} mode {mode:?} quits {quits} slow {slow:?} rough {rough} takeover {takeover} loss {loss} noise {noise} restarts {restarts:?}"
        );
    }
    // A new coordinator before any list, once an honest party wrote the commits, or at the finals.
    let due = |d: &Drive, play: &Play| match takeover {
        0 => play.seen[1],
        1 => (0..4).any(|i| i != c && d.parties[i].disk().committed.is_some()),
        2 => play.seen[10],
        3 => play.seen[4],
        _ => false,
    };
    if takeover < 5 {
        // In case 3 the first request with the certificate reaches nobody, now or later, and in case 4 the run has
        // ended.
        while !due(&d, &play)
            && d.step(&mut |p, m, parties| {
                if takeover == 3 && is_commit(&bare(m)?) {
                    play.seen[4] = true;
                    return Err(Abort::Link);
                }
                play.answer(p, m, parties)
            })
        {}
        let mut old = std::mem::replace(&mut d.c, common::taking_over(&d.purpose, 1));
        d.take_over();
        d.most_lists = 4;
        if std::env::var("TRACE").is_ok() {
            println!("take over");
        }
        // Once commits are written, the old coordinator may go on beside the new one, and reach some parties.
        for _ in 0..if takeover == 1 || takeover == 2 { play.dice.below(14) } else { 0 } {
            if play.dice.below(2) == 0 {
                d.step(&mut |p, m, parties| play.answer(p, m, parties));
                continue;
            }
            let (disk, skip) = (d.disk.clone(), play.dice.below(16));
            std::mem::swap(&mut d.c, &mut old);
            d.step(&mut dropping(|p, _| skip >> p & 1 == 1));
            std::mem::swap(&mut d.c, &mut old);
            d.disk = disk;
        }
    }
    // The coordinator restarts from its disk after some rounds, up to three times.
    for rounds in restarts.into_iter().filter(|&r| r < 15) {
        for _ in 0..rounds {
            d.step(&mut |p, m, parties| play.answer(p, m, parties));
        }
        d.restart_coordinator();
        if std::env::var("TRACE").is_ok() {
            println!("the coordinator restarts");
        }
    }
    // An honest party loses its writes or its seed after the end, or once the two others hold their final states.
    let l = (c + 1 + play.dice.below(3) as usize) % 4;
    if loss == 2 || loss == 3 {
        while (0..4).any(|i| i != c && i != l && d.parties[i].disk().last.is_none())
            && d.step(&mut |p, m, parties| play.answer(p, m, parties))
        {}
    } else {
        d.run(&mut |p, m, parties| play.answer(p, m, parties));
        repairs(&mut d, &mut play, 10).map_err(tell)?;
    }
    if loss < 4 {
        if loss % 2 == 0 {
            lose(&d.purpose, l, &mut d.parties)
        } else {
            redraw(&d.purpose, l, 1, 201, &mut d.parties)
        }
        play.rough = [0, 10, 30, 60][play.dice.below(4) as usize];
        if std::env::var("TRACE").is_ok() {
            println!("party {l} loses its writes");
        }
        d.run(&mut |p, m, parties| play.answer(p, m, parties));
        if d.c.repair(l) {
            d.run(&mut |p, m, parties| play.answer(p, m, parties));
        }
        repairs(&mut d, &mut play, 10).map_err(|e| tell(format!("after the loss of {l}: {e}")))?;
        // Further losses follow in turn, each after the repair of the one before.
        let mut draws = [0u8; 4];
        draws[l] = (loss % 2) as u8;
        for _ in 0..play.dice.below(3) {
            let x = (c + 1 + play.dice.below(3) as usize) % 4;
            if draws[x] < 3 && play.dice.below(2) == 0 {
                draws[x] += 1;
                redraw(&d.purpose, x, draws[x], 77, &mut d.parties)
            } else {
                lose(&d.purpose, x, &mut d.parties)
            }
            play.rough = [0, 10, 30][play.dice.below(3) as usize];
            match play.dice.below(4) {
                0 => d.restart_coordinator(),
                1 if d.key < 3 => d.take_over(),
                _ => {}
            }
            d.run(&mut |p, m, parties| play.answer(p, m, parties));
            if d.c.repair(x) {
                d.run(&mut |p, m, parties| play.answer(p, m, parties));
            }
            repairs(&mut d, &mut play, 10).map_err(|e| tell(format!("after a later loss of {x}: {e}")))?;
        }
    }
    Ok(d.rounds)
}

/// A few plays by default; WILD_PLAYS, WILD_FIRST and WILD_THREADS ask for more, and HOSTILE for changed bytes.
#[test]
fn wild_plays_end_with_one_key() {
    let count: u64 = std::env::var("WILD_PLAYS").map_or(12, |x| x.parse().unwrap());
    let first: u64 = std::env::var("WILD_FIRST").map_or(1, |x| x.parse().unwrap());
    let threads: u64 = std::env::var("WILD_THREADS").map_or(6, |x| x.parse().unwrap());
    let one = |k: u64| std::panic::catch_unwind(|| wild_play(k)).unwrap_or(Err(format!("seed {k}: panic")));
    let out: Vec<Result<usize, String>> = std::thread::scope(|s| {
        let lane = |t: u64| (first..first + count).filter(|k| k % threads == t).map(one).collect::<Vec<_>>();
        let handles: Vec<_> = (0..threads).map(|t| s.spawn(move || lane(t))).collect();
        handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    let bad: Vec<String> = out.into_iter().filter_map(|r| r.err()).collect();
    println!("plays {count}, failed {}", bad.len());
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// Party c crashes after k requests, and honest party h misses its request number j, loses its reply, or restarts there.
fn crash_beside_late(c: usize, k: usize, h: usize, j: usize, how: usize) -> Result<(), String> {
    let mut d = Drive::new(&[]);
    let purpose = d.purpose.clone();
    let mut asked = [0usize; 4];
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
        asked[p] += 1;
        if p == c && asked[p] > k {
            return Err(Abort::Link);
        }
        if p == h && asked[p] == j {
            if how == 1 {
                parties[p].answer(m)?;
            }
            if how == 2 {
                restart(&purpose, p, parties);
                return parties[p].answer(m);
            }
            return Err(Abort::Link);
        }
        parties[p].answer(m)
    };
    d.settle(c, &mut hook).map_err(|e| format!("{c} crashes after {k}, {h} at {j} in way {how}: {e}"))
}

/// It takes minutes, so it runs on request.
#[test]
#[ignore]
fn sweep_each_crash_beside_each_late_request() {
    let part: usize = std::env::var("SWEEP_EACH").map_or(1, |x| x.parse().unwrap());
    let mut plays = Vec::new();
    for c in 0..4 {
        for h in (0..4).filter(|&h| h != c) {
            for k in 0..13 {
                for j in 1..13 {
                    plays.extend((0..3).map(|how| (c, k, h, j, how)));
                }
            }
        }
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let bad = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..6 {
            s.spawn(|| {
                loop {
                    let at = part * next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(&(c, k, h, j, how)) = plays.get(at) else { return };
                    if let Err(e) = crash_beside_late(c, k, h, j, how) {
                        bad.lock().unwrap().push(e);
                    }
                }
            });
        }
    });
    let bad = bad.into_inner().unwrap();
    println!("plays {}, failed {}", plays.len().div_ceil(part), bad.len());
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}
