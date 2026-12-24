//! Nunatak on cores: a holder takes a cheater's string under the name of an imported key. The callers take a string on
//! any link, and go from it to batches with no reports, no digest to the owner and no trial.
#![cfg(feature = "cores")]
use attacks_nunatak::cores::{Holders, OWNER, SetUp, entry, inverse, set, slots, strings, sum, take};
use attacks_nunatak::{judge, linear, report};
use mldsa::{Q, ring};
use nunatak_cores::Approval;
use nunatak_cores::items::{Name, Order};
use nunatak_cores::key::{GROUP_BYTES, Share, slot};
use nunatak_cores::party::{APPROVED, START};
use nunatak_cores::profile::{Form, Profile};
use seed_engine::fq::{self, F};
use seed_engine::hash::{self, Digest};

/// The digest of the key on the cheater's link.
const CHEATER: Digest = [6; 64];

/// The signer v forms a string for holder j from its own, with vectors of zeros, and j takes it first, under the
/// owner that its caller names. Then the sum that v tests shows one form in the points of j for each opened attempt,
/// and beside the points of the cheaters one equation in the key for each slot of the transform.
fn false_string(f: usize, j: usize, corrupt: &[usize], named: Option<Digest>, count: usize) -> String {
    let p = Profile::row(Form::Coarse, f, 2 * f + 1, 3).unwrap();
    let up = SetUp::new(&p, "false string");
    let (pk, mut dealt) = strings(&p, &up, "false string");
    let (v, mut owners) = (*corrupt.last().unwrap(), vec![OWNER; p.n]);
    if let Some(owner) = named {
        let mut string = dealt[v][..dealt[v].len() - 64].to_vec();
        string[GROUP_BYTES] = j as u8;
        string[GROUP_BYTES + 65..].fill(0);
        hash::end("nunatak-cores/string", &mut string);
        (dealt[j], owners[j]) = (string, owner);
    }
    let taken = (0..p.n).map(|l| take(&p, &owners[l], (&up, l), &pk, &dealt[l]));
    let w = match taken.collect::<Result<Vec<Share>, _>>() {
        Ok(shares) => Holders::of(&shares, &up.keys),
        Err(why) => return format!("string refused ({why:?})"),
    };
    let (signers, with, rank) = (set(&w.signers()), set(corrupt) | 1 << j, v - f);
    let weight = |l: usize| fq::lagrange(with, l);
    let (in_sum, over) = (if j >= f { fq::lagrange(signers, j) } else { 0 }, fq::inverse(weight(j)));
    let shares: Vec<Share> = corrupt.iter().map(|&l| w.share(l)).collect();
    let own = shares.last().unwrap().opened().2;
    let known =
        |of: &dyn Fn(&Share) -> F| shares.iter().fold(F::ZERO, |s, x| s.plus(&of(x).scale(weight(x.me()))));
    let factors = |x: F| F(std::array::from_fn(|i| ring::mul(x.0[i], if i < 5 { 8 } else { Q - 16 })));
    let each = |of: &dyn Fn(usize) -> F| (0..256).map(of).collect::<Vec<F>>();
    // gap is the false point of K_v less the true one, and part the share of the cheaters in <8 s1, -16 s2>.
    let gap = each(&|t| known(&|x| x.opened().2[0][256 * v + t]).minus(&own[2][t]).scale(over));
    let part = each(&|t| known(&|x| factors(slot(x.opened().0, x.opened().1, t))));
    let sigma =
        each(&|t| own[2][t].times(&part[t]).minus(&known(&|x| x.opened().2[1][256 * v + t])).scale(over));
    let rest = each(&|t| gap[t].times(&part[t]));
    let batch = |b: usize| {
        let (r, mut parties) = w.batch(64, &format!("false string {b}")).unwrap();
        let one = |k: usize| {
            let (zeta, shown) = parties[v].attempt(&r.seen.digest, k).map(|a| (a.zeta[rank], a.shown.0))?;
            let item = |l: usize, part| {
                parties[l].item(&Name { batch: r.seen.digest, index: 4 * k + part }).unwrap().points.clone()
            };
            let form =
                |l: usize| F::dot(&gap, &slots(&item(l, 0), &[item(l, 1), item(l, 2), item(l, 3)].concat()));
            let theirs = corrupt.iter().fold(F::ZERO, |s, &l| s.plus(&form(l).scale(weight(l))));
            let (view, steps) = w.lead(&mut parties[f..], &r.seen, k, b"approved", None).unwrap();
            let mut c = view.c;
            ring::ntt(&mut c);
            let dot = |x: &[F]| (0..256).fold(F::ZERO, |s, t| s.plus(&x[t].scale(c[t])));
            let term = zeta.plus(&dot(&own[1][256 * v..256 * (v + 1)])).scale(fq::lagrange(signers, v));
            let tested = term.plus(&shown).plus(&w.toward(v, &r.seen, k, b"approved", &view, &steps));
            let low: Vec<u32> = (1..4).flat_map(|s| sum(&steps[s], 512)).collect();
            let opened = slots(&sum(&steps[4], 1280), &low);
            let at_j = tested.minus(&F::dot(own[2], &opened)).plus(&dot(&sigma).scale(in_sum));
            let at_j = at_j.scale(fq::inverse(fq::lagrange((1 << p.n) - 1, j)));
            let side = F::dot(&gap, &opened).minus(&at_j.scale(weight(j))).minus(&theirs);
            Some([&c[..], &side.minus(&dot(&rest).scale(ring::mul(in_sum, over))).0].concat())
        };
        (0..64).filter_map(one).collect::<Vec<_>>()
    };
    let rows: Vec<Vec<u32>> = linear::each(5, batch).concat();
    let Some(columns) = linear::solve(rows[..count].to_vec(), 256) else { return "too few equations".into() };
    let (factor, mut s1) = (fq::inverse(ring::mul(8, ring::sub(1, ring::mul(in_sum, over)))), [[0; 256]; 5]);
    for t in 0..256 {
        let x = F(std::array::from_fn(|i| columns[i][t])).times(&inverse(&gap[t])).scale(factor);
        (0..5).for_each(|i| s1[i][t] = x.0[i]);
    }
    s1.iter_mut().for_each(ring::intt);
    judge::key(&pk, Some(s1.as_flattened())).into()
}

/// The caller names the owner for a string that came on the cheater's link.
#[test]
fn a_caller_names_the_owner_for_a_string_from_another_link() {
    for (at, f, j, corrupt) in [("a signer", 2, 2, &[0, 3][..]), ("a helper", 1, 0, &[1])] {
        let [enough, fewer] = [256, 255].map(|count| false_string(f, j, corrupt, Some(OWNER), count));
        report(
            &format!("a false string at {at}, f = {f}"),
            &format!(
                "256 attempts: {enough}; 255: {fewer}; the true string: {}",
                false_string(f, j, corrupt, None, 256)
            ),
            "256 attempts: key; 255: too few equations; the true string: no key",
        );
    }
}

/// The caller names the key of the link on which the string came.
#[test]
fn a_caller_names_the_key_of_the_link() {
    for (at, f, j, corrupt) in [("a signer", 2, 2, &[0, 3][..]), ("a helper", 1, 0, &[1])] {
        let outcome = false_string(f, j, corrupt, Some(CHEATER), 256);
        report(&format!("256 attempts, a false string at {at}, f = {f}"), &outcome, "string refused (Order)");
    }
}

/// Signers 1 and 2 need the approval of holder 3. The corrupt holder 1 hands it a split of another key under the name
/// of the true one, ahead of the true string. Holder 3 approves a message for this record alone.
#[test]
fn an_approval_for_a_false_record() {
    let p = Profile::row(Form::Coarse, 1, 4, 3).unwrap().approved_by(1).unwrap();
    let up = SetUp::new(&p, "turns");
    let ((pk, dealt), (other, false_strings)) = (strings(&p, &up, "turns"), strings(&p, &up, "other"));
    let shares: Vec<Share> = (0..3).map(|l| take(&p, &OWNER, (&up, l), &pk, &dealt[l]).unwrap()).collect();
    let w = Holders::of(&shares, &up.keys);
    let mut string = false_strings[3][..false_strings[3].len() - 64].to_vec();
    string[68..132].copy_from_slice(&dealt[1][68..132]);
    string[GROUP_BYTES + 1..GROUP_BYTES + 65].copy_from_slice(&dealt[1][GROUP_BYTES + 1..GROUP_BYTES + 65]);
    hash::end("nunatak-cores/string", &mut string);
    let outcome = match take(&p, &CHEATER, (&up, 3), &other, &string) {
        Err(why) => format!("string refused ({why:?})"),
        Ok(share) => {
            let order = Order { signers: 0b110, approvers: 0b1000, attempts: vec![vec![None; 4]; 2] };
            let (r, mut parties) = w.run(w.ask_for(order, 3, "turns")).unwrap();
            let consent = Approval::new(share.group(), b"", b"m").unwrap();
            let approver = nunatak_cores::Party::new(share, w.key(3)).unwrap();
            let macs =
                approver.approve(&consent, &[&r.seen.digest[..], &0b110u32.to_le_bytes()].concat()).unwrap();
            let entries = [entry(APPROVED, &r.seen, 0, &macs[32..]), entry(START, &r.seen, 0, &[])].concat();
            let end = parties[2].sign(&Approval::new(&w.group, b"", b"m").unwrap(), &entries);
            end.map_or_else(
                |why| format!("string taken, approval refused ({why:?})"),
                |_| "the honest signer starts".into(),
            )
        }
    };
    report("a false record at an approver", &outcome, "string refused (Order)");
}
