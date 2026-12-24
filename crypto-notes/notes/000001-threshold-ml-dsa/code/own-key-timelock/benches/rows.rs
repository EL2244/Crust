//! Sizes and times under both rules, on a board of 64 views with all parties keyed and the zero salt.
//!
//! t is the size of a certificate, N - f, and threshold that of the sharing. Offline, a party makes and signs its two
//! batches and fills the board from all posts. Online, it forms the fields of its notarize and finalize votes and
//! checks the releases of t - 1 others with slots once. A sender fills the board too (verify-bytes and verify-time).
//! These rows are divided by the views, and the suffix -first names the whole board, which the first message of an
//! epoch needs. bytes-online is the field of one vote. seal-time and open-time are one call each on a filled board
//! (open with t fields), and check-time is one field.
use harness::meter::thread_time;
use harness::seed::Seeds;
use harness::stock::{self, Set, Signer};
use harness::{Row, Setting, bench};
use own_key_timelock::*;

const VIEWS: u64 = 64;
const EPOCH: u64 = 2;
const CUTOFFS: Cutoffs = Cutoffs { plan: 0, digests: 1, salt: 1, keys: 2 };

/// The items of a batch and their signature.
type Post = (Vec<u8>, Vec<u8>);

struct Committee {
    rule: Rule,
    signers: Vec<Signer>,
    keys: Vec<Vec<u8>>,
    roots: Vec<[u8; 32]>,
    views: Vec<u64>,
}

impl Committee {
    fn new(seeds: Seeds, rule: Rule, n: usize) -> Committee {
        let signers =
            Vec::from_iter((0..n).map(|j| Signer::from_seed(Set::MlDsa65, &seeds.get("vote", j, 0))));
        let keys = signers.iter().map(Signer::public_key).collect();
        let roots = (0..n).map(|j| seeds.get("root", j, 0)).collect();
        Committee { rule, signers, keys, roots, views: Vec::from_iter(1..=VIEWS) }
    }

    fn open(&self) -> Digests {
        Digests::new(&[1; 32], EPOCH, self.rule, mldsa::Set::MlDsa65, &self.keys, &self.views, CUTOFFS, b"")
            .unwrap()
    }

    fn digests(&self, first: &Digests, j: usize) -> Post {
        let batch = first.batch(j, &self.roots[j]).unwrap();
        (batch.items, self.signers[j].sign(BATCH_CONTEXT, &batch.message))
    }

    fn keys(&self, second: &Keys, j: usize) -> Post {
        let batch = second.batch(j, &self.roots[j]).unwrap();
        (batch.items, self.signers[j].sign(BATCH_CONTEXT, &batch.message))
    }

    /// The second stage, after all digests are taken.
    fn second(&self, digests: &[Post]) -> Keys {
        let mut first = self.open();
        for (j, (items, sig)) in digests.iter().enumerate() {
            assert!(first.take(j, Place { height: CUTOFFS.digests, index: j as u64 }, items, sig));
        }
        first.close(b"")
    }

    /// The board, from all posts.
    fn fill(&self, digests: &[Post], keys: &[Post]) -> Board {
        let mut second = self.second(digests);
        for (j, (items, sig)) in keys.iter().enumerate() {
            assert!(second.take(j, Place { height: CUTOFFS.keys, index: j as u64 }, items, sig));
        }
        second.close()
    }
}

/// One epoch from fresh keys, with the bytes and seconds that it took.
struct Run {
    board: Board,
    /// The fields of each party, by view.
    fields: Vec<Vec<[u8; 32]>>,
    own: usize,
    posted: usize,
    /// Making and signing both batches, by party.
    posting: Vec<f64>,
    filling: f64,
    /// Forming the fields of both votes, by party. Under the late rule f parties have no slot and show zeros.
    voting: Vec<f64>,
    checking: f64,
}

/// The time of one party in a run.
type Seconds<'a> = &'a dyn Fn(&Run, usize) -> f64;

fn run(seeds: Seeds, rule: Rule, t: usize, n: usize) -> Run {
    let c = Committee::new(seeds, rule, n);
    let first = c.open();
    let (digests, early): (Vec<_>, Vec<_>) = (0..n).map(|j| thread_time(|| c.digests(&first, j))).unzip();
    let second = c.second(&digests);
    let (keys, late): (Vec<_>, Vec<_>) = (0..n).map(|j| thread_time(|| c.keys(&second, j))).unzip();
    for j in 0..n {
        let batches = [first.batch(j, &c.roots[j]).unwrap(), second.batch(j, &c.roots[j]).unwrap()];
        stock::assert_verifies(&c.keys[j], BATCH_CONTEXT, &batches[0].message, &digests[j].1);
        stock::assert_verifies(&c.keys[j], BATCH_CONTEXT, &batches[1].message, &keys[j].1);
    }
    let (board, filling) = thread_time(|| c.fill(&digests, &keys));
    // A finalize vote carries the release of its own view, and so does the notarize vote of this view or the next.
    let field = |j: usize, vote, u| board.field(j, &c.roots[j], vote, EPOCH, u).unwrap();
    let next = u64::from(rule == Rule::Late);
    let both = |j: usize, u: u64| {
        let first = field(j, Vote::Notarize, u + next);
        assert!(first == field(j, Vote::Finalize, u));
        first
    };
    let (fields, voting): (Vec<Vec<_>>, Vec<_>) =
        (0..n).map(|j| thread_time(|| c.views.iter().map(|u| both(j, *u)).collect())).unzip();
    let check =
        |j: usize, at: usize| board.check(j, Vote::Notarize, EPOCH, c.views[at] + next, &fields[j][at]);
    let (passed, checking) = thread_time(|| (0..c.views.len()).all(|at| (1..t).all(|j| check(j, at))));
    assert!(passed);
    let size = |(items, sig): &Post| items.len() + sig.len();
    let (own, posted) = (size(&digests[0]) + size(&keys[0]), digests.iter().chain(&keys).map(size).sum());
    let posting = early.iter().zip(&late).map(|(a, b)| a + b).collect();
    Run { board, fields, own, posted, posting, filling, voting, checking }
}

fn main() {
    for (t, n) in bench::cells(&[(3, 4), (7, 10), (17, 25), (25, 37), (67, 100)]) {
        for (design, rule) in [("lock-own-keys", Rule::InView), ("lock-late-release", Rule::Late)] {
            let repeats = if bench::quick() { 1 } else { 9 };
            let runs = Vec::from_iter((0..repeats).map(|repeat| run(Seeds::Run(repeat), rule, t, n)));
            let (board, view) = (&runs[0].board, 9);
            let table = board.table(EPOCH, view).unwrap();
            let (message, fresh) = ([5; 32], Seeds::Run(0).get("seal", 0, 0));
            let bytes = table.seal(b"label", &message, &fresh, t).unwrap();
            let given = Vec::from_iter((0..n).map(|j| (j < t).then(|| runs[0].fields[j][view as usize - 1])));
            let read = || board.open(EPOCH, view, b"label", &given, &bytes, Reading::Deciding);
            assert!(read() == Some(Verdict::Accept(message)));

            let setting =
                Setting::new(t, n, n - t).with("threshold", table.threshold()).with("views", VIEWS as usize);
            let over = |by: u64, of: &dyn Fn(&Run) -> f64| Vec::from_iter(runs.iter().map(|r| (of(r), by)));
            let size =
                |what, by, of: &dyn Fn(&Run) -> f64| Row::mean(design, &setting, what, "B", &over(by, of));
            let time =
                |what: &str, by, of: &dyn Fn(&Run) -> f64| Row::median(design, &setting, what, &over(by, of));
            let offline = |r: &Run, j: usize| r.posting[j] + r.filling;
            let online = |r: &Run, j: usize| r.voting[j] + r.checking;
            let whole = |r: &Run, j: usize| offline(r, j) + online(r, j);
            Row::exact(design, &setting, "ciphertext-bytes", bytes.len(), "B").print();
            Row::exact(design, &setting, "bytes-online", given[0].unwrap().len(), "B").print();
            size("bytes-offline", VIEWS, &|r| r.own as f64).print();
            size("verify-bytes", VIEWS, &|r| r.posted as f64).print();
            size("verify-bytes-first", 1, &|r| r.posted as f64).print();
            let phases: [(&str, Seconds); 3] = [("", &whole), ("-offline", &offline), ("-online", &online)];
            for (phase, of) in phases {
                let busiest = |r: &Run| (0..n).map(|j| of(r, j)).fold(0.0, f64::max);
                let mean = |r: &Run| (0..n).map(|j| of(r, j)).sum::<f64>() / n as f64;
                time(&format!("cpu-party{phase}"), VIEWS, &busiest).print();
                time(&format!("cpu-party-mean{phase}"), VIEWS, &mean).print();
            }
            time("verify-time", VIEWS, &|r| r.filling).print();
            time("verify-time-first", 1, &|r| r.filling).print();
            let check = || board.check(0, Vote::Finalize, EPOCH, view, &given[0].unwrap());
            Row::time(design, &setting, "check-time", check).print();
            Row::time(design, &setting, "seal-time", || table.seal(b"label", &message, &fresh, t)).print();
            Row::time(design, &setting, "open-time", read).print();
        }
    }
}
