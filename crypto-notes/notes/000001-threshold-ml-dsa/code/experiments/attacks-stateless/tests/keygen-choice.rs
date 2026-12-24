//! A named coordinator that lies reads the key and stops, with all rules kept (proofs/stateless-keygen.md, sections 4
//! and 7). Party 3 is corrupt.
use attacks_stateless::committee::Committee;
use attacks_stateless::steps::*;
use attacks_stateless::{report, roomy};
use nunatak_stateless::Abort;
use nunatak_stateless::keygen::key::{self, VALUES};

const WHO: [usize; 3] = [0, 1, 3];

/// What the coordinator reads if it asks these honest parties for their points of step 9, and then for those of t.
struct Read {
    c: Committee,
    a: PartA,
    rho: [u8; 32],
    t: Result<Vec<u32>, Refused>,
}

fn read(task: &str, asked: &[usize]) -> Read {
    let mut c = Committee::new(task, Some(3), true);
    let a = PartA::of(&mut c);
    let list = a.list(&[0, 1]);
    let (accepts, o1) = squares(&mut c, &a, &list, WHO).expect("accepts");
    let certificate = c.certify(&list, &accepts);
    let (commits, o2) = cubes(&mut c, &certificate, &o1, WHO).expect("commits");
    let ends = check(&mut c, &o2, WHO).expect("ends");
    let openers = [asked, &[3]].concat();
    let cubes = each(&mut c, &openers, |c, p| open_cubes(c, p, &commits, &ends)).expect("the cubes");
    let t = each(&mut c, &openers, |c, p| open_t(c, p, &cubes)).map(|points| at_zero(&points));
    Read { rho: key::rho_of(&at_zero(&cubes)[VALUES..]), t, c, a }
}

/// An honest coordinator takes over, the honest parties answer in time, and party 3 is silent. Gives the key on which
/// the honest parties end.
fn replaced(c: &mut Committee) -> (Vec<u8>, Vec<u32>) {
    let mut next = c.taking_over(1);
    next.settle(c, &mut |c, p, m| if p == 3 { Err(Abort::Link) } else { c.carry(p, m) }, 0);
    (c.judge_one_key().expect("a key"), next.coordinator.published().expect("final signatures").t)
}

/// What was read, against the key that an honest coordinator then finishes.
fn reading(asked: &[usize]) -> String {
    let mut r = read("a key that is read", asked);
    let writes = r.c.judge_writes();
    let (pk, t) = replaced(&mut r.c);
    let read_t = r.t.map_or_else(|refusal| refusal, |x| format!("t is read {}", x == t));
    format!("rho is read {}, {read_t}, {writes}", r.rho == pk[..32])
}

#[test]
fn the_key_is_read_before_the_end() {
    roomy(|| {
        let one =
            "rho is read true, party 0 answers Key with Tag, honest marks [2], commits 1, final states 0";
        let two = "rho is read true, t is read true, honest marks [2], commits 2, final states 0";
        report("through one honest party", &reading(&[0]), one);
        report("through two honest parties", &reading(&[0, 1]), two);
    })
}

/// The adversary wants keys in which three chosen bits are zero, the low bits of the first byte of rho or of the first
/// value of t. It finishes a purpose only if it has read such a key. The callers then start a new purpose, or
/// first replace the coordinator, until they hold four keys. Four chosen keys take 32 purposes on average.
fn choice(by_t: bool, replace: bool) -> String {
    let (mut purposes, mut keys, mut chosen) = (0, 0, 0);
    while keys < 4 {
        purposes += 1;
        let mut r = read(&format!("choice {purposes}"), if by_t { &[0, 1] } else { &[0] });
        let wanted = |rho: &[u8], t: &[u32]| (if by_t { t[0] } else { u32::from(rho[0]) }) % 8 == 0;
        let end = if wanted(&r.rho, r.t.as_deref().unwrap_or(&[])) {
            let list = r.a.list(&[0, 1]);
            let end = run(&mut r.c, &r.a, &list, WHO).expect("an end");
            Some((end.ready(&r.c).expect("a key"), end.replies[3].clone()))
        } else {
            replace.then(|| replaced(&mut r.c))
        };
        if let Some((pk, t)) = end {
            keys += 1;
            chosen += usize::from(wanted(&pk, &t));
        }
    }
    format!("purposes {purposes}, keys with the chosen bits {chosen} of 4")
}

#[test]
fn a_choice_among_keys() {
    roomy(|| {
        let count =
            |purposes, chosen| format!("purposes {purposes}, keys with the chosen bits {chosen} of 4");
        report("by rho, new purposes", &choice(false, false), &count(22, 4));
        report("by rho, the coordinator is replaced", &choice(false, true), &count(4, 1));
        report("by t, new purposes", &choice(true, false), &count(25, 4));
        report("by t, the coordinator is replaced", &choice(true, true), &count(4, 0));
    })
}
