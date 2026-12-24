//! Pools and calls under the watch on all freed blocks, for this crate and glaze-lasting-levers. A run ends or is refused
//! at a step, and only messages up to this step count as public. The root of a test names what differs.
use crate::common::host::{Ask, Disk, Host, Refused};
use crate::common::play::{Play, why};
use crate::public::{ALL, blocks, by_any as by, findings, open};
use crate::{AT_Z, COMMIT, Z};
use glaze_joined::form::Form as Kind;
use glaze_lasting::coordinator::{Block, Pool, commit_request};
use glaze_lasting::error::Abort;
use glaze_proof::Fp;
use moulin_mpc::wire::{Vector, summed};
use std::collections::HashSet;
use std::hint::black_box;
use std::sync::OnceLock;

/// The start is step 0. The replies of the session follow, and then the steps of a block.
pub const PROVE: usize = COMMIT + 3;

type Blocks = Vec<(usize, Vec<u8>)>;
/// A change before a step, on hosts or requests.
pub type Bend = fn(&mut Play, &mut [Vec<u8>]);

/// The values of each packed width, at its step in bits or at each bit, and those of 44 bits as residues of proofs.
fn unpacked(message: &[u8], fine: bool) -> (Vec<u64>, Vec<Fp>) {
    let padded = [message, &[0; 15]].concat();
    let values = |[bits, step]: [usize; 2]| {
        let at = move |x: u128| (0..8).step_by(if fine { 1 } else { step }).map(move |at| (x >> at) as u64);
        let all = padded.array_windows().flat_map(move |x| at(u128::from_le_bytes(*x)));
        all.map(move |x| x & u64::MAX >> (64 - bits))
    };
    (crate::WIDTHS.into_iter().flat_map(values).collect(), values([44, 4]).map(Fp::new).collect())
}

pub fn words(block: &[u8]) -> Vec<u64> {
    block.as_chunks().0.iter().map(|x| u64::from_le_bytes(*x)).collect()
}

/// Turns bits of the byte at this place, which counts from the end if it is negative.
pub fn flip(requests: &mut [Vec<u8>], at: isize, bits: u8) {
    for x in requests {
        let at = at.rem_euclid(x.len() as isize);
        x[at as usize] ^= bits;
    }
}

/// Fresh bytes, which differ among parties.
fn fresh<const N: usize>(h: &Host) -> [u8; N] {
    [(N + h.signer.key().id) as u8; N]
}

pub struct Run {
    pub p: Play,
    /// The next step, and what party 0 has sent.
    pub step: usize,
    pub sent: Vec<Vec<u8>>,
    /// The step at which the run ends or is bent, all messages, and the refusal of party 0.
    at: (usize, Option<Bend>),
    seen: Vec<Vec<u8>>,
    refused: Option<Abort>,
}

impl Run {
    fn new(kind: Kind, at: (usize, Option<Bend>)) -> Run {
        let (group, hosts) = crate::hosts(kind);
        let request = crate::request(&group, &hosts);
        let hub = Pool::new(&request).0;
        let p = Play { group, hosts, request, hub, messages: Vec::new(), round: 0, starts: 0 };
        Run { p, step: 0, sent: Vec::new(), at, seen: Vec::new(), refused: None }
    }

    /// One step at all hosts, with party 0 last. It gives None once the run has ended.
    fn each(
        &mut self,
        requests: &[Vec<u8>],
        call: impl Fn(&mut Host, &[u8]) -> Result<Vec<u8>, Refused>,
    ) -> Option<Vec<Vec<u8>>> {
        let mut requests = Vec::from_iter(requests.iter().cycle().take(5).cloned());
        if self.step == self.at.0 {
            self.at.1?(&mut self.p, &mut requests);
        }
        if self.step == AT_Z[0] {
            // The sum of z over the others.
            let (form, own) = (Vector::integers(Z.0, Z.1), &self.sent[AT_Z[0] - 1]);
            let all = &requests[0][..requests[0].len() - AT_Z[1]];
            let read = |form: Vector, x: &[u8]| form.read_wide(&x[x.len() - form.len()..]);
            let rest = read(summed(form, 5), all).into_iter().zip(read(form, own));
            open(&Vec::from_iter(rest.map(|(all, own)| all as i128 - own as i128 - (4 << (Z.1 - 1)))));
        }
        let step = |i: usize| by(Some(i), || call(&mut self.p.hosts[i], &requests[i]).map_err(why));
        let mut out = Vec::from_iter((0..5).rev().map(step));
        out.reverse();
        self.seen.extend(requests.into_iter().chain(out.iter().flatten().cloned()));
        self.refused = out[0].as_ref().err().copied();
        self.sent.extend(out[0].clone());
        crate::listed(self);
        self.step += 1;
        out.into_iter().map(Result::ok).collect()
    }

    pub fn ask(&mut self, ask: Ask, requests: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        self.each(requests, |h, r| h.block(ask, r, &fresh(h)))
    }

    /// A pool and a call on its first block. The work runs before Answer.
    fn all(&mut self, work: impl FnOnce()) -> Option<Vec<u8>> {
        let (request, task);
        (request, (self.p.hub, task)) =
            (self.p.request.clone(), by(Some(ALL), || Pool::new(&self.p.request)));
        self.p.messages = self.each(&[task], |h, task| h.start(&request, task, &fresh(h)))?;
        for _ in 1..COMMIT {
            let replies = by(Some(ALL), || crate::replies(&mut self.p));
            self.p.messages = self.each(&replies, Host::round)?;
        }
        let parts = self.p.parts();
        self.p.approve(b"m");
        let cells = self.ask(Ask::Commit, &[commit_request(&parts.1, 0)])?;
        let mut block = by(Some(ALL), || Block::new(&parts.0, &parts.1, 0, &cells))?;
        let seeds = self.ask(Ask::Reveal, &[block.reveal_request()])?;
        let request = by(Some(ALL), || {
            assert!(block.take_seeds(b"m", &seeds));
            block.score_request((0..2).map(|k| block.steer(k)).collect())
        });
        assert!(block.take_scores(&self.ask(Ask::Score, &[request])?));
        let proved = self.ask(Ask::Prove, &[block.prove_request(0, 0)])?;
        let replies = self.ask(Ask::Weigh, &[block.weigh_request(&self.p.hub, &proved)?])?;
        let requests = crate::answers(self, &block, replies)?;
        work();
        let responses = self.ask(Ask::Answer, &requests)?;
        by(Some(ALL), || block.combine(0, &responses))
    }
}

/// What the verifiers free at Answer in a whole run, less what party 0 sends from Prove on.
fn verified(kind: Kind) -> &'static Blocks {
    static KEPT: [OnceLock<Blocks>; 2] = [OnceLock::new(), OnceLock::new()];
    KEPT[kind.tossed() as usize].get_or_init(|| {
        let (mut run, mut out) = (Run::new(kind, (usize::MAX, None)), Vec::new());
        run.all(|| blocks(Vec::clear)).expect("a signature");
        let kept = |x: &(usize, Vec<u8>)| (1..5).contains(&x.0) && !crate::SMALL.contains(&x.1.len());
        blocks(|all| out.extend(all.drain(..).filter(kept)));
        let proof = crate::later(&run);
        let (numbers, residues) = unpacked(&proof, true);
        open(&residues);
        blocks(|all| {
            let raw = proof.array_windows().map(|x| u64::from_le_bytes(*x));
            let sent = HashSet::<u64>::from_iter(raw.chain(numbers).chain(words(&all.remove(0).1)));
            // Words of small numbers stay, since sparse bytes of a message can equal them by chance.
            let dense = |x: &&mut [u8; 8]| x.iter().filter(|&&b| b > 0 && b < 255).count() > 4;
            let all = out.iter_mut().flat_map(|x| x.1.as_chunks_mut::<8>().0).filter(dense);
            all.filter(|x| sent.contains(&u64::from_le_bytes(**x))).for_each(|x| x.fill(0));
        });
        out
    })
}

/// The refusal of party 0, and the findings of the watch. From Prove on, also where it is refused, what
/// verifiers form is public.
pub fn play(kind: Kind, at: usize, bend: Option<Bend>) -> (Option<Abort>, Vec<[usize; 2]>) {
    let (later, mut run) = (verified(kind), Run::new(kind, (at, bend)));
    run.all(|| ());
    let Run { p: Play { hosts, hub, group, .. }, seen, step, refused, .. } = run;
    for (i, mut host) in hosts.into_iter().enumerate() {
        // The table of files keeps hashes of their names under a key of its own until it is cleared.
        if let Disk::Memory(files) = &mut host.disk {
            by(Some(i), || files.clear());
        }
        by(Some(i), || drop(host));
    }
    by(Some(ALL), || drop((hub, group)));
    for (numbers, residues) in seen.iter().map(|x| unpacked(x, false)) {
        open(&numbers);
        open(&residues);
    }
    blocks(|all| all.extend(later.iter().filter(|_| step > PROVE).cloned()));
    blocks(|all| {
        // Short lists of digests, and challenges that one partner forms too.
        let shared = all.iter().filter(|x| x.0 > 0 && crate::SHARED.contains(&x.1.len()));
        let shared = HashSet::<Vec<u8>>::from_iter(shared.map(|x| x.1.clone()));
        let full = |x: &[u8]| x[..48].chunks(8).filter(|w| w[6..] != [0; 2]).count() > 4;
        let digest = |x: &[u8]| x.len() == 64 && x[48..] == [0; 16] && (full(x) || *x == [0; 64]);
        let digests = |x: &[u8]| x.len() <= 1024 && x.chunks(64).all(digest);
        all.iter_mut().filter(|x| digests(&x.1) || shared.contains(&x.1)).for_each(|x| x.0 = ALL);
    });
    crate::formed(kind, &seen, step > PROVE);
    (refused, findings(&seen))
}

/// Plays cases on four threads.
fn played(all: &[(Kind, usize, Option<Bend>, Option<Abort>)]) {
    let one = |&(kind, step, bend, why): &(Kind, usize, Option<Bend>, Option<Abort>)| {
        assert_eq!(play(kind, step, bend), (why, vec![]), "{step} {}", kind.tossed());
    };
    std::thread::scope(|s| {
        (0..4).for_each(|x| drop(s.spawn(move || all.iter().skip(x).step_by(4).for_each(one))))
    });
}

#[test]
fn runs_that_end_at_each_step_free_public_bytes_alone() {
    let steps =
        |kind: Kind| (1..PROVE + 4 + kind.tossed() as usize).map(move |step| (kind, step, None, None));
    played(&Vec::from_iter(crate::KINDS.into_iter().flat_map(steps)));
    // Control: the watch finds a copy of the seed of a block.
    let copy: Bend = |p, _| {
        let seed = p.hosts[0].signer.block_view(1).0;
        by(Some(0), || drop(black_box(seed.to_vec())));
    };
    assert_eq!(play(Kind::PLAIN, PROVE, Some(copy)), (None, vec![[32, 0]]));
}

#[test]
fn refused_steps_free_public_bytes_alone() {
    let cases = |kind| crate::cases(kind).into_iter().map(move |x| (kind, x.0, Some(x.1), Some(x.2)));
    played(&Vec::from_iter(crate::KINDS.into_iter().flat_map(cases)));
}
