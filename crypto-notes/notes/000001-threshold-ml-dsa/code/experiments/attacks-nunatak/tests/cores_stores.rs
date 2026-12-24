//! Nunatak on cores at 2 of 3: stored shares that change, by their hosts or by blind writes.
#![cfg(feature = "cores")]
use attacks_nunatak::cores::Holders;
use attacks_nunatak::fit::Fit;
use attacks_nunatak::ring::{
    centred, inverse, matrix_times, minus, plus, polys, s1_from_s2, scaled, times, unpack,
};
use attacks_nunatak::{judge, linear, report};
use mldsa::{Poly, ring};
use nunatak_cores::key::{GROUP_BYTES, Share};
use nunatak_cores::profile::{Form, G, Profile};
use nunatak_cores::{Approval, Party};
use seed_engine::{fq, hash};

const OTHER: [u8; 32] = [9; 32];

fn holders(form: Form) -> Holders {
    Holders::generated(&Profile::row(form, 1, 3, 3).unwrap(), "stores")
}

/// All three stores with another rho under the old name. The hosts bind them to their keys again, or not.
fn with_rho(w: &Holders, rho: &[u8; 32], bound: bool) -> Holders {
    let change = |j: usize| {
        let mut bytes = w.shares[j].clone();
        bytes[132..164].copy_from_slice(rho);
        let mut share = Share::decode(&bytes).unwrap();
        if bound {
            share.forge(&w.key(j));
        }
        share
    };
    Holders::of(&[0, 1, 2].map(change), &[0, 1, 2].map(|j| w.key(j)))
}

/// The challenge and A' z - (A' y - c s2) of each release, for the matrix A' of the group. The opened low part gives
/// A' y - c s2 up to masks, so the second value is c t' plus a small error, for t' = A' s1 + s2.
fn releases(w: &Holders, batches: usize) -> Vec<(Poly, Vec<u32>)> {
    let centres = w.p.places().1;
    let batch = |b: usize| {
        let (r, mut parties) = w.batch(64, &format!("stores {b}")).unwrap();
        let one = |k: usize| {
            let (z, v) = w.released(&mut parties[1..], &r.seen, k, b"approved")?;
            let low = |l: usize| {
                let high = i64::from(v.w1[l / 256][l % 256]);
                let middle = if w.p.form == Form::Exact {
                    centres[l].centres.1 - w.p.mask_sums().1 / 2 - 1
                } else {
                    0
                };
                ring::reduce_signed(G * high + ((v.low_part(l) + high - 8 * G) >> 4) + middle)
            };
            Some((
                v.c,
                minus(
                    &matrix_times(w.group.matrix(), z.as_flattened()),
                    &(0..1536).map(low).collect::<Vec<_>>(),
                ),
            ))
        };
        (0..64).filter_map(one).collect::<Vec<_>>()
    };
    linear::each(batches, batch).concat()
}

/// The product of y and the conjugate of c over the integers, added to sum.
fn add_conjugate(sum: &mut [i64], c: &[i32], y: &[i32]) {
    for (i, &sign) in c.iter().enumerate().filter(|x| *x.1 != 0) {
        for (at, &value) in y.iter().enumerate() {
            let (to, wraps) = ((at % 256 + 256 - i) % 256, at % 256 < i);
            sum[at / 256 * 256 + to] += i64::from(if wraps { -sign * value } else { sign * value });
        }
    }
}

/// The error e of the first release, by least squares. For release i the value c_i a - c a_i is c_i e - c e_i, which
/// is small and holds no t'.
fn first_error(all: &[(Poly, Vec<u32>)]) -> Vec<f64> {
    let ((c, a), mut top, mut bottom) = (&all[0], vec![0; 1536], vec![0; 256]);
    for (c_i, a_i) in &all[1..] {
        add_conjugate(&mut top, &centred(c_i), &centred(&minus(&times(c_i, a), &times(c, a_i))));
        add_conjugate(&mut bottom, &centred(c_i), &centred(c_i));
    }
    let mut fit = Fit::new(6);
    fit.add(
        &bottom.iter().map(|&x| x as i32).collect::<Vec<_>>(),
        &top.iter().map(|&x| x as f64).collect::<Vec<_>>(),
    );
    fit.estimate()
}

/// t' from the fitted error.
fn fitted(all: &[(Poly, Vec<u32>)]) -> Vec<u32> {
    let e: Vec<u32> = first_error(all).iter().map(|x| ring::from_signed(x.round() as i32)).collect();
    times(&inverse(&all[0].0).unwrap(), &minus(&all[0].1, &e))
}

/// The judge's word on the s1 from t' - t = (A' - A) s1, on five of the six rows.
fn key_from(w: &Holders, changed: &Holders, all: &[(Poly, Vec<u32>)]) -> &'static str {
    let mut gap = Box::new(changed.group.matrix().clone());
    for (row, true_row) in gap.rows.iter_mut().zip(&w.group.matrix().rows) {
        row.iter_mut().zip(true_row).for_each(|(x, y)| ring::sub_assign(x, y));
    }
    judge::key(w.group.pk(), s1_from_s2(&gap, &fitted(all), w.group.t().as_flattened()).as_deref())
}

/// The deviation of the fitted error from the true one, which the judge forms from all shares.
fn deviation(changed: &Holders, all: &[(Poly, Vec<u32>)]) -> f64 {
    let value = |of: &dyn Fn(&Share) -> Vec<u32>| {
        let point = |j: usize| scaled(&of(&changed.share(j)), fq::lagrange(0b11, j));
        let mut x = polys(&plus(&point(0), &point(1)));
        x.iter_mut().for_each(ring::intt);
        x.concat()
    };
    let (s1, s2) = (value(&|s| s.opened().0.concat()), value(&|s| s.opened().1.concat()));
    let truth =
        centred(&minus(&all[0].1, &times(&all[0].0, &plus(&matrix_times(changed.group.matrix(), &s1), &s2))));
    let squares = first_error(all).iter().zip(truth).map(|(x, y)| (x - f64::from(y)).powi(2)).sum::<f64>();
    (squares / 1536.0).sqrt()
}

/// Nobody is corrupt, the callers approve one message under the changed group, and the coordinator reads the
/// releases. The count goes in steps of 250.
#[test]
#[ignore = "some minutes"]
fn another_rho_in_the_exact_form() {
    let w = holders(Form::Exact);
    let changed = with_rho(&w, &OTHER, true);
    let all = releases(&changed, 280);
    let count = (1..=all.len() / 250).map(|n| 250 * n).find(|&n| key_from(&w, &changed, &all[..n]) == "key");
    let at = |n: usize| format!("{:.2} at {n}", deviation(&changed, &all[..n]));
    let outcome =
        count.map(|n| format!("key after {n} releases; deviation of the fit {} and {}", at(250), at(n)));
    let expected = "key after 2500 releases; deviation of the fit 0.46 at 250 and 0.14 at 2500";
    report("another rho at all hosts, Exact", outcome.as_deref().unwrap_or("no key"), expected);
    let all = &releases(&w, 280)[..2500];
    let rows = polys(&fitted(all)).iter().zip(w.group.t()).filter(|(x, y)| x == y).count();
    let outcome = format!("{}; the fit gives {rows} of 6 rows of the public t", key_from(&w, &w, all));
    report("the true rho, 2500 releases", &outcome, "no key; the fit gives 5 of 6 rows of the public t");
}

/// Here the error is far wider, since the signers drop the low bits of their terms and the coordinator drops one bit
/// of the sum, which this fit does not read. The deviation falls with the root of the count, and the exact form gave
/// the key at 0.14. The count that follows is that of this fit and no margin.
#[test]
fn another_rho_in_the_coarse_form() {
    let changed = with_rho(&holders(Form::Coarse), &OTHER, true);
    let all = releases(&changed, 40);
    let [few, more] = [100, 400].map(|n| deviation(&changed, &all[..n]));
    let needed = (400.0 * (more / 0.14).powi(2)).log2();
    report(
        "another rho at all hosts, Coarse, not played to a key",
        &format!(
            "deviation of the fit {few:.0} at 100 and {more:.0} at 400 releases, so 0.14 near 2^{needed:.1}"
        ),
        "deviation of the fit 550 at 100 and 271 at 400 releases, so 0.14 near 2^30.5",
    );
}

#[test]
fn a_changed_share_needs_its_host_and_its_caller() {
    let w = holders(Form::Exact);
    let loose = with_rho(&w, &OTHER, false).party(1).err().unwrap();
    let approval = Approval::new(&w.group, b"", b"approved").unwrap();
    let crossed = with_rho(&w, &OTHER, true).party(1).unwrap().sign(&approval, &[]).unwrap_err();
    report(
        "another rho",
        &format!("not bound again: refused ({loose:?}); approval under the true key: refused ({crossed:?})"),
        "not bound again: refused (Order); approval under the true key: refused (Order)",
    );
}

/// The host of signer 1. It keeps a tag on its share under a key apart, or none, and loads the share when asked.
struct Host<'a> {
    w: &'a Holders,
    stored: Vec<u8>,
    tag: Option<[u8; 32]>,
    stops: bool,
    stopped: bool,
    loads: usize,
}

impl Host<'_> {
    fn load(&mut self) -> bool {
        if self.stopped {
            return false;
        }
        let good = self.tag.is_none_or(|tag| tag == hash::short(&[7; 32], "store", &[&self.stored]))
            && Share::decode(&self.stored).is_ok_and(|share| Party::new(share, self.w.key(1)).is_ok());
        (self.loads, self.stopped) = (self.loads + 1, self.stops && !good);
        good
    }
}

/// The corrupt signer 2 can write single bytes to this store, cannot read it, and sees whether a load passes. It
/// tries the values of each byte of the points of s1 in turn. A byte that passes is the old one, so the store is
/// whole again, and parts of the list run side by side on a host that never stops.
fn blind_writes(tagged: bool, stops: bool) -> String {
    let (w, parts) = (holders(Form::Coarse), if stops { 1 } else { 16 });
    let tag = tagged.then(|| hash::short(&[7; 32], "store", &[&w.shares[1]]));
    let part = |i: usize| {
        let mut host = Host { w: &w, stored: w.shares[1].clone(), tag, stops, stopped: false, loads: 0 };
        let mut read = |at: usize| {
            (0..=255).find(|&value| {
                host.stored[GROUP_BYTES + 33 + at] = value;
                host.load()
            })
        };
        let bytes: Vec<Option<u8>> = (3680 / parts * i..3680 / parts * (i + 1)).map(&mut read).collect();
        (bytes, host.loads)
    };
    let (bytes, loads): (Vec<_>, Vec<usize>) = linear::each(parts, part).into_iter().unzip();
    let got: Vec<u8> = bytes.iter().flatten().map(|b| b.unwrap_or(0)).collect();
    let [theirs, own] = [(unpack(&got, 1280, 23), 1), (w.share(2).opened().0.concat(), 2)]
        .map(|(x, j)| scaled(&x, fq::lagrange(0b110, j)));
    let mut s1 = polys(&plus(&theirs, &own));
    s1.iter_mut().for_each(ring::intt);
    let (read, key) =
        (bytes.iter().flatten().flatten().count(), judge::key(w.group.pk(), Some(s1.as_flattened())));
    format!("bytes read {read}, loads {}, {key}", loads.iter().sum::<usize>())
}

#[test]
fn blind_writes_and_loads_read_a_share() {
    let whole = "bytes read 3680, loads 469836, key";
    report("blind writes, under the digest of the share", &blind_writes(false, false), whole);
    report("blind writes, under a tag as well", &blind_writes(true, false), whole);
    let outcome = blind_writes(true, true);
    report("blind writes, a host that stops at a refused load", &outcome, "bytes read 0, loads 1, no key");
}
