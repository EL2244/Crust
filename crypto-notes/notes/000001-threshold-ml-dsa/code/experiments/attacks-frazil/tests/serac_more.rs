//! Serac with stores that are read, changed or planted, a key generation among strangers, signers that start twice, and
//! checks that are left out.
mod serac_record;

use attacks_frazil::{each, forges, outcome, quotient};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::{Poly, Q, ring};
use seed_engine::keys::{Keys, Long, Origin, sets};
use seed_engine::name::{Request, Salt};
use seed_engine::prime::{self, P, Six};
use seed_engine::program::{Family, Parties, Program, Ring, members};
use seed_engine::relay::Relay;
use seed_engine::rule::{BLIND_TARGET, OWN_SALT, VERDICT_TARGET};
use seed_engine::run::Run;
use seed_engine::{Set, draw, fq, gr, hash, wire};
use serac::coordinator::{Turn, Want};
use serac::key::{GROUP_BYTES, Group, Share};
use serac::keygen::{Host, Keygen};
use serac::noise::Noise;
use serac::order::{Order, Task};
use serac::view::{FIRST, Limits};
use serac::{Approval, Party, answer, nonces, rule};
use serac_record::common::{World, clear, copies, hand, keys};
use serac_record::*;
use std::cell::Cell as Held;

fn count(all: Vec<Set>, test: impl Fn(Set) -> bool) -> String {
    format!("{} of {}", all.iter().filter(|s| test(**s)).count(), all.len())
}

/// The stored form of holder j on the seeds that these stores hold, and on these pair keys. Other seeds and the keys of
/// covers are zeros.
fn rebuilt(read: &[&Keys], j: usize, pairs: &[u8]) -> Keys {
    let (terms, stored) = (read[0].terms, read[0].encode());
    let seeds = sets(terms.n, terms.f, 1 << j).into_iter();
    let seeds: Vec<_> = seeds.flat_map(|u| read.iter().find_map(|x| x.seed(u)).unwrap_or([0; 32])).collect();
    let with_covers = |count: usize| {
        let (covers, end) = (vec![0; 32 * count], stored.len() - 193);
        let mut b = [&stored[..132], pairs, &seeds, &covers, &stored[end..end + 129]].concat();
        b[67] = j as u8;
        hash::end("seed-engine/stored", &mut b);
        Keys::decode(&b).ok()
    };
    (0..).find_map(with_covers).unwrap()
}

/// A share with the public group and zeros, for a line that holds no share.
fn blank(g: &Group, like: &Share, keys: &Keys) -> Share {
    let mut b = [&g.encode()[..], &[keys.me as u8]].concat();
    b.resize(like.stored_bytes(), 0);
    let mut out = Share::decode(&b).unwrap();
    out.forge(keys);
    out
}

/// The reader runs the key generation again, on all lines with zeros for pair keys, from the salts in its request.
fn from_the_request(
    p: &serac::profile::Profile,
    record: &keys::Record,
    salts: &Messages,
    read: &[&Keys],
) -> Vec<u32> {
    let lines: Vec<_> = (0..p.cores.n).map(|j| rebuilt(read, j, &vec![0; 32 * (p.cores.n - 1)])).collect();
    let start = |keys: &Keys| {
        let mut x = Keygen::new(p, record.with(keys), &[1; 64], &[0; 32]).unwrap().0;
        x.leave_out(OWN_SALT);
        x
    };
    let (mut host, mut all, mut now) = (
        Host::new(p, &lines[0].terms, &lines[0].name).unwrap(),
        lines.iter().map(start).collect::<Vec<_>>(),
        salts.clone(),
    );
    loop {
        let Ok(replies) = host.round(&now) else { return vec![0; 1280] };
        if all[0].waits_for_verdict() {
            let shares: Result<Vec<_>, _> = all.into_iter().zip(&replies).map(|(x, r)| x.finish(r)).collect();
            return shares
                .map_or(vec![0; 1280], |s| clear::open(&s, (1 << p.cores.n) - 1).polys()[..5].concat());
        }
        let next = |(j, x): (usize, Keygen)| x.step(&lines[j], &replies[j]);
        let Ok(ends) = all.into_iter().enumerate().map(next).collect::<Result<Vec<_>, _>>() else {
            return vec![0; 1280];
        };
        (all, now) = ends.into_iter().unzip();
    }
}

/// The lines follow the replies of a batch of five nonces with no share, and interpolate their points of x and r.
fn from_nonces(g: &Group, like: &Share, x: &Record, lines: &[&Keys]) -> Vec<u32> {
    let (terms, limits) = (lines[0].terms, Limits::new(&g.profile));
    let signers = Order::decode(&g.profile, &x.request.body).unwrap().signers;
    let (layout, plan) = nonces::Layout::new(&limits, &terms, signers, x.request.preparers, 5).unwrap();
    let (panel, e) = (lines.iter().fold(0, |s, k| s | 1 << k.me), terms.small());
    let last = plan.round(plan.place_of_public(layout.slots[0].shown));
    let mut sums: Vec<_> = layout
        .slots
        .iter()
        .map(|l| [plan.count(l.x), plan.count(l.mask[0])].map(|n| vec![0u64; n]))
        .collect();
    for keys in lines {
        let (share, salt) = (blank(g, like, keys), Salt::draw(keys, &g.kid, &[1; 64]));
        let mut run =
            nonces::Batch::start_without(&share, keys, salt, &x.request, &limits, (signers, 5), OWN_SALT)
                .unwrap()
                .0;
        x.replies[..last - 1].iter().for_each(|r| drop(run.step(&share, keys, &r[keys.me]).unwrap()));
        let mut read = |l: &nonces::Layout, run: &mut Run| {
            for (s, i) in (0..l.slots.len()).flat_map(|s| [(s, 0), (s, 1)]) {
                let points = run.wide([l.slots[s].x, l.slots[s].mask[0]][i]);
                let part = gr::first(e, points, &gr::lagrange(e, panel, keys.me, terms.slot(s)));
                sums[s][i].iter_mut().zip(part).for_each(|(a, b)| *a = a.wrapping_add(b));
            }
        };
        run.step_with(&share, keys, &x.replies[last - 1][keys.me], &mut read).unwrap();
    }
    let (mut nonces, mut products, signed) = (Vec::new(), Vec::new(), |v: u64| (v as i64) << 47 >> 47);
    for (l, sum) in layout.slots.iter().zip(&sums) {
        let shown = &x.replies[last][0][plan.reply_at(plan.place_of_public(l.shown), 0)];
        let shown = wire::take_wide(shown, sum[1].len(), 17).unwrap();
        nonces.extend(sum[0].iter().map(|v| signed(*v)));
        products.extend(shown.iter().zip(&sum[1]).map(|(a, r)| signed(a.wrapping_add(*r))));
    }
    from_products(&nonces, &products).unwrap_or(vec![0; 1280])
}

#[test]
fn stores_of_f_plus_one_holders_give_the_key() {
    let play = |&cell: &Cell| {
        let (p, n, f, seeds) = (row(cell, 2), cell.1, cell.2, Seeds::Fixed("stores"));
        let (stored, record) = keys::set_up_on_kem(&mut Meter::new(n), &p, Long::Aes, seeds).unwrap();
        let run = |run| {
            let mut salts = Vec::new();
            let mut see = |_: &Host, round: usize, replies: &mut Messages| {
                if round == 0 {
                    salts = Request::decode(&replies[0]).unwrap().salts.iter().map(|x| x.to_vec()).collect();
                }
            };
            let ends = keys::generate_on(
                &mut Meter::new(n),
                &vec![p; n],
                (&stored, &record),
                seeds,
                run,
                0,
                &mut see,
            );
            Some((ends.ok()?.into_iter().collect::<Result<Vec<_>, _>>().ok()?, salts))
        };
        let (shares, salts) = (0..).find_map(run).unwrap();
        let (g, of) = (shares[0].group(), |s: Set, all: &'_ [Keys]| {
            members(s).into_iter().map(|j| keys::again(&all[j])).collect::<Vec<_>>()
        });
        let both = |test: &dyn Fn(Set) -> bool| {
            format!("{}, f holders: {}", count(sets(n, f + 1, 0), test), count(sets(n, f, 0), test))
        };
        let points = both(&|s| forges(g.pk(), g.t(), clear::open(&shares, s).polys()[..5].as_flattened()));
        let request = both(&|s| {
            forges(
                g.pk(),
                g.t(),
                &from_the_request(&p, &record, &salts, &of(s, &stored).iter().collect::<Vec<_>>()),
            )
        });
        let mut w = World::dealt(&p, Long::Aes, seeds);
        w.batch(&mut Meter::new(n), Want::Kits, 1).unwrap();
        let x = serac_record::record(&mut w, (Want::Nonces, 5), 0, &|_, _| {}).unwrap();
        let (g, like) = (w.parties[0].group(), w.parties[0].secrets().0);
        let batch = count(sets(n, f + 1, 0), |s| {
            let lines: Vec<_> = members(s).into_iter().map(|j| w.parties[j].secrets().1).collect();
            forges(g.pk(), g.t(), &from_nonces(g, like, &x, &lines))
        });
        vec![
            format!("{}, sets of f + 1 holders that get the key", name(cell)),
            format!("  from their shares: {points}"),
            format!("  from their keys of the set-up and the request of the key generation: {request}"),
            format!(
                "  from their keys of the set-up and a recorded batch of five nonces, on a dealt key: {batch}"
            ),
        ]
    };
    outcome("serac-stores", &each(&[(2, 3, 1), (3, 4, 1), (3, 5, 2), (5, 7, 2)], play).concat());
}

/// A polynomial modulo 2^64 and X^256 + 1.
type Wide = [u64; 256];

fn product(a: &Wide, b: &Wide) -> Wide {
    let mut out = [0u64; 256];
    for (i, k) in (0..256).flat_map(|i| (0..256).map(move |k| (i, k))) {
        let (x, at) = (a[i].wrapping_mul(b[k]), (i + k) % 256);
        out[at] = if i + k < 256 { out[at].wrapping_add(x) } else { out[at].wrapping_sub(x) };
    }
    out
}

/// The solution modulo 2^17 of rows of ten factors and a right side. A unit has an odd sum of coefficients.
fn solve_wide(mut rows: Vec<Vec<Wide>>) -> Option<Vec<Wide>> {
    let number = |x| core::array::from_fn(|i| if i == 0 { x } else { 0 });
    let less = |a: &Wide, b: &Wide| core::array::from_fn(|i| a[i].wrapping_sub(b[i]));
    for c in 0..10 {
        let at = (c..rows.len()).find(|&i| rows[i][c].iter().fold(0, |s, x| s ^ x) & 1 == 1)?;
        rows.swap(c, at);
        let over = (0..14).fold(number(1), |y, _| product(&y, &less(&number(2), &product(&rows[c][c], &y))));
        let pivot: Vec<_> = rows[c].iter().map(|x| product(x, &over)).collect();
        for row in rows.iter_mut() {
            let by = row[c];
            (c..11).for_each(|k| row[k] = less(&row[k], &product(&by, &pivot[k])));
        }
        rows[c] = pivot;
    }
    Some(rows[..10].iter().map(|x| x[10]).collect())
}

/// A batch of 24 nonces among holder 0 and two lines of the adversary with zeros for s_1. The star then opens on the
/// point of holder 0 alone.
fn point_of_holder_0(honest: &mut Party, own: [(Share, &Keys); 2]) -> Result<Vec<u64>, serac::Abort> {
    let (g, terms) = (honest.group().clone(), own[0].1.terms);
    let (limits, e, salt) =
        (Limits::new(&g.profile), terms.small(), |k: usize| Salt::draw(own[k].1, &g.kid, &[1; 64]));
    let (layout, plan) = nonces::Layout::new(&limits, &terms, 7, 7, 24).unwrap();
    let salts = vec![honest.salt(&[1; 64], &[])?.try_into().unwrap(), salt(0).bytes(), salt(1).bytes()];
    let body = Order { signers: 7, task: Task::Nonces(24, None) }.encode();
    let request = Request { kid: g.kid, setup: g.setup, preparers: 7, outsiders: 0, body, salts };
    let start =
        |k: usize| nonces::Batch::start(&own[k].0, own[k].1, salt(k), &request, &limits, 7, 24).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..2).map(start).unzip();
    sent.insert(0, honest.join(&[0; 48], &request.encode())?);
    let (l, mut relay) = (&layout.slots[0], Relay::new(plan.clone(), &request.name(&[])));
    let (mut x, mut mask) = (vec![0; 2 * 1280 * 24], vec![0; 2 * 256 * 24]);
    let last = plan.round(plan.place_of_public(l.shown));
    for r in 0..last {
        let replies = relay.round(&sent)?;
        sent[0] = honest.step(&replies[0])?;
        for k in 0..2 {
            let mut read = |_: &nonces::Layout, run: &mut Run| {
                if r + 1 == last {
                    gr::add_scaled(e, &mut x, run.wide(l.x), &gr::lagrange(e, 6, k + 1, 1), 17);
                    gr::add_scaled(e, &mut mask, run.wide(l.mask[0]), &gr::lagrange(e, 6, k + 1, 0), 17);
                }
            };
            sent[k + 1] = runs[k].step_with(&own[k].0, own[k].1, &replies[k + 1], &mut read)?;
        }
    }
    relay.round(&sent)?;
    let unit = |i: usize| core::array::from_fn(|a| (a == i) as u64);
    let planes = [0, 1].map(|i| gr::first(e, &x, &gr::mul(e, &gr::lagrange(e, 7, 0, 0), &unit(i))));
    let row = |y: usize| {
        let side =
            core::array::from_fn(|i| relay.public_wide(l.shown)[256 * y + i].wrapping_add(mask[256 * y + i]));
        planes
            .iter()
            .flat_map(|v| v[1280 * y..][..1280].as_chunks().0.iter().copied())
            .chain([side])
            .collect()
    };
    let back =
        |v: Wide| (0..256).map(move |i| if i == 0 { v[0] } else { v[256 - i].wrapping_neg() } & gr::mask(17));
    Ok(solve_wide((0..24).map(row).collect()).unwrap().into_iter().flat_map(back).collect())
}

/// The dealer of a set-up of three falls after it has erased its seeds. It hands holder 0 another form under the true
/// name and salt, which stand in the form of corrupt holder 2. An honest dealer then deals the key.
#[test]
fn a_fallen_dealer_plants_a_form() {
    let p = row((3, 3, 1), 2);
    let play = |&label: &&'static str| {
        let (seeds, other) =
            (Seeds::Fixed(label), keys::set_up(&p, Long::Aes, Seeds::Fixed("the second deal")));
        let sound = keys::set_up(&p, Long::Aes, seeds);
        let plant = |x: &Keys| {
            let (mut b, from) = (x.encode().to_vec(), sound[2].encode());
            let at = b.len() - 128;
            b.truncate(at + 64);
            b[68..132].copy_from_slice(&from[68..132]);
            b[at..].copy_from_slice(&from[at..at + 64]);
            hash::end("seed-engine/stored", &mut b);
            Keys::decode(&b).unwrap()
        };
        let mut planted: Vec<_> = other.iter().map(plant).collect();
        let Origin::Dealt(dealer) = sound[0].origin() else { panic!("a dealer") };
        let take = |held: &[hash::Digest]| {
            seed_engine::keys::take(&sound[0].terms, 0, &dealer, held, &planted[0].sent().unwrap())
        };
        let late = take(&[sound[0].name]).err().unwrap();
        planted[0] = take(&[]).unwrap();
        let read = |at_0: &Keys| {
            let stored = [keys::again(at_0), keys::again(&sound[1]), keys::again(&sound[2])];
            let mut shares = keys::dealt(&p, &stored, seeds);
            let (g, corrupt, e) = (shares[0].group().clone(), shares.remove(2), p.cores.small());
            let lines = [1, 2].map(|j| (blank(&g, &corrupt, &planted[j]), &planted[j]));
            let mut honest = Party::new(shares.remove(0), keys::again(at_0)).unwrap();
            point_of_holder_0(&mut honest, lines).map(|point| {
                let mut s = vec![0; 2 * 1280];
                gr::add_scaled(e, &mut s, &point, &gr::lagrange(e, 5, 0, 0), 17);
                gr::add_scaled(e, &mut s, &corrupt.points().2[0], &gr::lagrange(e, 5, 2, 0), 17);
                let signed = |x: &u64| ring::reduce_signed((*x as i64) << 47 >> 47);
                gain(forges(g.pk(), g.t(), &s[..1280].iter().map(signed).collect::<Vec<_>>()))
            })
        };
        let stored = vec![keys::again(&planted[0]), keys::again(&sound[1]), keys::again(&sound[2])];
        let mut w = World::of(keys::dealt(&p, &stored, seeds), stored, seeds);
        format!(
            "3 of 3, deal {label}: holder 0 takes the planted form, and refuses it with {late:?} if it has stored the name; a batch with the true peers passes: {}; one batch of nonces with lines of the adversary, and no approval, gives {}; on the sound form it ends in {:?}",
            w.batch(&mut Meter::new(3), Want::Kits, 1).is_ok(),
            read(&planted[0]).unwrap(),
            read(&sound[0]).unwrap_err(),
        )
    };
    outcome("serac-plant", &each(&["one", "two"], play));
}

/// Holder 0 runs a key generation with two strangers, who name rho and t. They run its code on its rebuilt keys, with
/// the blinds and pads of target 0 toward all, which shows the message that it keeps at Verdict. If fit is not set they
/// send the plain sum.
fn steered(
    stored: &[Keys],
    record: &keys::Record,
    aim: &Group,
    run: u64,
    fit: bool,
) -> Result<Share, serac::Abort> {
    let (p, pairs) = (aim.profile, [stored[1].pair_key(0), stored[2].pair_key(0)].concat());
    let (copy, mut host) =
        (rebuilt(&[&stored[1], &stored[2]], 0, &pairs), Host::new(&p, &stored[0].terms, &stored[0].name)?);
    let start =
        |x: &Keys| Keygen::new(&p, record.with(x), &fixed("salt", 9 * run + x.me as u64), &[0; 32]).unwrap();
    let ((mut parties, mut sent), (mut clone, mut kept)): ((Vec<_>, Vec<_>), _) =
        (stored.iter().map(start).unzip(), Keygen::new(&p, record.with(&copy), &[1; 64], &[0; 32])?);
    clone.leave_out(OWN_SALT | BLIND_TARGET | VERDICT_TARGET);
    for round in 0.. {
        let mut replies = host.round(&sent)?;
        let ((relay, l), mut at) = (host.layout(), 0);
        let plan = relay.plan();
        let mut put = |x, bytes: &[u8]| {
            let place = plan.place_of_public(x);
            for v in (0..3).filter(|_| round == plan.round(place) + 1) {
                replies[v][plan.reply_at(place, v)].copy_from_slice(bytes);
            }
        };
        put(l.rho, &aim.pk()[..32]);
        for &(wire, shown) in &l.t {
            let mut bytes = Vec::new();
            wire::put_values(&mut bytes, &aim.t().as_flattened()[at..at + plan.count(wire)], 23);
            put(shown, &bytes);
            at += plan.count(wire);
        }
        if parties[0].waits_for_verdict() {
            let (mut reply, mut rest) = (Vec::new(), &kept[..]);
            for ring in plan.rings() {
                let part;
                (part, rest) = rest.split_at(ring.bytes(1));
                match ring {
                    Ring::K => reply.extend(part),
                    Ring::F => wire::put_f(&mut reply, &fq::F::ZERO.minus(&wire::take_f(part)?)),
                    Ring::L(n) => {
                        let less = wire::take_wide(part, 256, n)?
                            .into_iter()
                            .map(|x| x.wrapping_neg() & gr::mask(n));
                        wire::put_wide(&mut reply, &less.collect::<Vec<_>>(), n);
                    }
                    _ => Six::default().minus(&Six::decode(part)?).encode(&mut reply),
                }
            }
            return parties.remove(0).finish(if fit { &reply } else { &replies[0] });
        }
        (clone, kept) = clone.step(&copy, &replies[0])?;
        let next = |(j, x): (usize, Keygen)| x.step(&stored[j], &replies[j]);
        (parties, sent) =
            parties.into_iter().enumerate().map(next).collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
    }
    unreachable!()
}

#[test]
fn strangers_end_a_key_generation_at_a_known_key() {
    let p = row((3, 3, 1), 2);
    let mut w = generated(&p, "known");
    let (g, (stored, record)) = (
        w.parties[0].group().clone(),
        keys::set_up_on_kem(&mut Meter::new(3), &p, Long::Aes, Seeds::Fixed("strangers")).unwrap(),
    );
    let (run, share) =
        (0..8).find_map(|run| Some((run, steered(&stored, &record, &g, run, true).ok()?))).unwrap();
    let x = share.group();
    let crossed = w.parties[0].sign(&Approval::new(x, 7, b"", b"m").unwrap(), &[]).unwrap_err();
    let line = format!(
        "3 of 3, two strangers: the record of the honest holder has the known public key and t: {}, and the known kid: {}; the plain sum at Verdict ends in {:?}; at the true share an approval on this record ends in {crossed:?}",
        x.pk() == g.pk() && x.t() == g.t(),
        x.kid == g.kid,
        steered(&stored, &record, &g, run, false).err().unwrap(),
    );
    outcome("serac-steered", &[line]);
}

/// Approvals, and what one cheater can spoil. The first signer or the first helper cheats.
#[test]
#[ignore = "over a minute of processor time"]
fn limits_on_approvals_and_progress() {
    let play = |&cell: &Cell| {
        let (p, n) = (row(cell, 2), cell.1);
        let last = 3 + (p.kind == serac::profile::Kind::First) as usize;
        // Signatures from ten releases on one message, where a change falls on one kind of batch or on the release.
        let run = |on: Want, change: &dyn Fn(&mut Messages), at_release: &dyn Fn(&mut Messages)| {
            let (mut w, mut signed) = (generated(&p, "limits"), std::collections::BTreeSet::new());
            let mut fill = |w: &mut World, want: Want| loop {
                let next = if want == Want::Attempts { w.coordinator.lacks(12, 12) } else { want };
                deposits(w, (next, [12, 12, 48][next as usize]), if next == on { change } else { &|_| {} });
                if next == want {
                    return;
                }
            };
            for _ in 0..10 {
                let entries = until(&mut w, b"m", last, Some(&mut fill));
                let mut sent = answers(&mut w, b"m", &entries);
                at_release(&mut sent);
                if let Turn::Signed(sig) = w.coordinator.round(&sent).unwrap() {
                    signed.insert(sig);
                }
            }
            signed.len()
        };
        let mut w = generated(&p, "limits");
        let flip = |round: usize, sent: &mut Messages| sent[n - p.t][0] ^= (round == 2) as u8;
        let failed = record(&mut w, (Want::Kits, 4), 0, &flip).err().unwrap();
        let mut w = generated(&p, "limits");
        let entries = until(&mut w, b"m", 0, Some(&mut honest));
        let other = Approval::new(w.parties[0].group(), hand::set(&w.signers), b"", b"other").unwrap();
        let sent = answers(&mut w, b"m", &entries);
        let Turn::Send(next) = w.coordinator.round(&sent).unwrap() else { unreachable!() };
        let mut line = format!(
            "{}: one message, approved by T - f = {} of the signers beside f cheaters, gives {} signatures in ten releases; a step under an approval of another message ends in {:?}; a false bit ends a batch in {failed:?}; a false response leaves {} signatures",
            name(cell),
            p.t - cell.2,
            run(Want::Attempts, &|_| {}, &|_| {}),
            w.parties[n - 1].sign(&other, &next[p.t - 1]).err().unwrap(),
            run(Want::Attempts, &|_| {}, &|sent| *sent[0].last_mut().unwrap() ^= 1),
        );
        if last == 4 {
            line += &format!(
                ", and a false deposit {}",
                run(
                    Want::Nonces,
                    &|sent| sent[0]
                        .chunks_mut(147)
                        .enumerate()
                        .for_each(|(i, x)| x[i % 5] ^= 1 << (i / 5 % 8)),
                    &|_| {}
                )
            );
        }
        line
    };
    outcome("serac-limits", &each(&[(2, 3, 1), (3, 5, 2), (3, 4, 1)], play));
}

thread_local! {
    /// What the coordinator adds to D.
    static SHIFT: Held<u64> = const { Held::new(0) };
}

/// The points of the blinds modulo P in the release on a view, toward each keeper.
fn blinds(w: &World, keys: &Keys, view: &hash::Digest) -> Vec<Six> {
    let (terms, all, count) = (w.terms, (1 << w.terms.n) - 1, w.terms.f + 1);
    let parties = Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: terms.slots == 1 };
    let mut p = Program::new(&terms, parties);
    p.source_in_all_slots(count);
    for &keeper in &w.signers[..count] {
        let _ =
            [(Ring::K, 2), (Ring::F, 1), (Ring::P, 6)].map(|x| p.source(Family::Known(keeper, 0), x.0, x.1));
    }
    let (_, mask) = (p.source(Family::All, Ring::F, count), p.source(Family::All, Ring::P, 6 * count));
    let name = hash::digest("serac/release", &[&w.parties[0].group().kid, view]);
    draw::outside(keys, &p.outside().unwrap(), &name).p(mask).chunks(6).map(Six::of).collect()
}

/// The last signer is honest, and its point of Gamma_0 is off by a known amount if moved is set. The first f signers cheat.
/// The coordinator reports the D at which the hidden blind drops out, eleven cells under the true one, and a cheater
/// takes the known part off its terms.
fn false_numbers(cell: Cell, moved: bool, tries: usize) -> String {
    let base = generated(&row(cell, 1), "gamma");
    let (s, h, cheaters) = (hand::set(&base.signers), cell.1 - 1, hand::set(&base.signers[..cell.2]));
    let (by, terms) = (P - 11 * (P / 64), base.terms);
    let amount = prime::mul(by, prime::inverse(prime::mul(prime::lagrange(s, h), prime::phi(cheaters, h))));
    let part = prime::mul(prime::lagrange(s, h), amount) * moved as u64;
    let at = GROUP_BYTES + 33 + 11 * 736 + terms.slots * wire::bytes(terms.small().m * 1280, 17);
    let change = |j: usize, b: &mut Vec<u8>| {
        let (mut points, mut out) = (prime::take(&b[at..at + 784], 128).unwrap(), Vec::new());
        let step = prime::mul(amount, prime::inverse(49 * 330 * 65536 / 480));
        points[0] = prime::add(points[0], step * (moved && j == h) as u64);
        wire::put_wide(&mut out, &points, 49);
        b[at..at + 784].copy_from_slice(&out);
    };
    let (mut w, mut shown, mut refused, mut both) = (rewritten(&base, change), 0, 0, 0);
    let old = if moved {
        format!(", and the old digest ends in {:?}", stale(&base, h, change))
    } else {
        String::new()
    };
    SHIFT.set(prime::sub(by, part));
    w.coordinator.lie =
        Some(|step, reply| (0..(step == 1) as usize).for_each(|_| move_d(reply, SHIFT.get())));
    for _ in 0..tries {
        let entries = until(&mut w, b"m", 2, Some(&mut honest));
        let (view, told) = w.coordinator.current().map(|x| (x.2, x.3.d)).unwrap();
        let pass = passes(&w, prime::sub(told, by));
        let mut sent = answers(&mut w, b"m", &entries);
        for c in members(cheaters) {
            // The weight of the point of c at h, among the point 0 and those of the cheaters.
            let (others, ratio) =
                (cheaters & !(1 << c), prime::mul(h as u64 + 1, prime::inverse(c as u64 + 1)));
            let weight = prime::mul(prime::phi(others, h), prime::inverse(prime::phi(others, c)));
            for (i, blind) in blinds(&w, w.parties[c].secrets().1, &view).into_iter().enumerate() {
                let (term, mut out) = (&mut sent[0][FIRST * i + 64..FIRST * (i + 1)], Vec::new());
                let known = blind.scale(prime::mul(part, prime::mul(ratio, weight)));
                Six::decode(term).unwrap().minus(&known).encode(&mut out);
                term.copy_from_slice(&out);
            }
        }
        let open = opened(&w, &view, &sent).is_some();
        w.coordinator.round(&sent).unwrap();
        (shown, refused, both) =
            (shown + open as usize, refused + !pass as usize, both + (open && !pass) as usize);
    }
    format!(
        "{shown} of {tries} responses open on the false D, among them {both} of {refused} that the test refuses{old}"
    )
}

fn gamma(cell: &Cell) -> String {
    format!(
        "{}, one point of Gamma moved: {}; not moved: {}",
        name(*cell),
        false_numbers(*cell, true, 80),
        false_numbers(*cell, false, 20)
    )
}

#[test]
fn one_changed_point_of_gamma_opens_refused_responses() {
    outcome("serac-gamma", &each(&[(3, 3, 1), (3, 4, 1)], gamma));
}

#[test]
#[ignore = "some minutes of processor time"]
fn one_changed_point_of_gamma_beside_two_cheaters() {
    outcome("serac-gamma-more", &each(&[(5, 5, 2), (5, 7, 2)], gamma));
}

/// A release on a message. If the response is short it gives c, the response, w_1 and the true low part of 16 (w - c s_2),
/// where the coordinator has added moved to each sum of a stage, and whether a signature came. Batches run only if fills is set.
fn release(w: &mut World, message: &[u8], moved: u32, fills: bool) -> Option<(Poly, [Vec<u32>; 3], bool)> {
    let p = w.parties[0].group().profile;
    let second = p.kind == serac::profile::Kind::Second;
    let (step, mut fill) = (p.cores.stages + 2 - second as usize, honest);
    let entries = until(w, message, step, if fills { Some(&mut fill) } else { None });
    entries.first()?;
    // The first signer cheats, and its record holds the public reply J'.
    let of = w.coordinator.current().unwrap().0;
    let cells = w.parties[w.signers[0]].attempt(of).unwrap().0.difference.clone();
    let sent = answers(w, message, &entries);
    let (view, x) = w.coordinator.current().map(|x| (x.2, x.3)).unwrap();
    let z = if second {
        opened(w, &view, &sent)
    } else {
        let reply = &entries[0][10..entries[0].len() - 10];
        let s = hand::set(&w.signers);
        answer::answered(&Limits::new(&p), &view, reply, s, w.coordinator.kit_sums().unwrap(), &sent)
            .ok()
            .filter(|z| short(z))
    };
    let cell = ((Q as u64 - 1) >> (p.cores.middle + 4)) * 16;
    let low = |l: usize| ring::reduce(ring::sub(x.low[l], moved) as u64 + cell * cells[l] as u64);
    let out = z.map(|z| (x.c, [z, x.w1.concat(), (0..1536).map(low).collect()]));
    let signed = matches!(w.coordinator.round(&sent).unwrap(), Turn::Signed(_));
    out.map(|x| (x.0, x.1, signed))
}

/// A z - c t.
fn image(g: &Group, z: &[u32], c: &Poly) -> Vec<u32> {
    let mut out = [[0; 256]; 6];
    g.matrix().times(z.as_chunks().0, &mut out);
    minus(out.as_flattened(), &times(c, g.t()))
}

fn deviation(x: &[u32]) -> f64 {
    (x.iter().map(|&v| (ring::centre(v) as f64).powi(2)).sum::<f64>() / x.len() as f64).sqrt()
}

/// All signers load the group with another rho under the same kid, the honest ones from a changed store. From each
/// release the coordinator forms A' z - c t less w - c s_2, and the judge takes c (A' - A) s_1 off.
#[test]
fn another_rho_under_the_same_kid_shows_a_multiple_of_the_key() {
    let play = |&(cell, moved): &(Cell, bool)| {
        let base = generated(&row(cell, 2), "rho");
        let (key, g) = (hand::key(&base).polys(), base.parties[0].group().clone());
        let change = |j: usize, b: &mut Vec<u8>| b[197] ^= (moved && base.signers.contains(&j)) as u8;
        let mut w = rewritten(&base, change);
        let other = w.parties[cell.1 - 1].group().clone();
        let (mut a, mut b, mut seen, mut rest) = ([[0; 256]; 6], [[0; 256]; 6], Vec::new(), Vec::new());
        other.matrix().times(&key[..5], &mut a);
        g.matrix().times(&key[..5], &mut b);
        let gap = minus(a.as_flattened(), b.as_flattened());
        for (c, [z, w1, low], _) in (0..4).filter_map(|_| release(&mut w, b"m", 0, true)) {
            let whole =
                |l: usize| ring::reduce_signed((Q as i64 * (2 * w1[l] as i64 - 1) + 2 * low[l] as i64) / 32);
            let v = minus(&image(&other, &z, &c), &(0..1536).map(whole).collect::<Vec<_>>());
            rest.extend(minus(&v, &times(&c, gap.as_chunks().0)));
            seen.extend(v);
        }
        let (size, error, count) = (deviation(&seen) / 1e3, deviation(&rest), seen.len() / 1536);
        if !moved {
            return format!(
                "{}, the true rho: {count} releases, vectors of size {size:.0} thousand",
                name(cell)
            );
        }
        format!(
            "{}, another rho in the stores of the T - f = {} honest signers: {count} releases, vectors of size {size:.0} thousand, {:.1} thousand off the multiple; the law error / sqrt(49 n) of least squares falls to 0.14 at n = 2^{:.0} releases; the old digest ends in {:?}",
            name(cell),
            cell.0 - cell.2,
            error / 1e3,
            ((error / 0.14).powi(2) / 49.0).log2(),
            stale(&base, cell.1 - 1, change)
        )
    };
    let cells = [(2, 3, 1), (3, 5, 2), (3, 4, 1), (5, 7, 2)];
    let cases: Vec<_> = cells.iter().flat_map(|&c| [(c, true), (c, false)]).collect();
    outcome("serac-rho", &each(&cases, play));
}

fn half_turn(step: usize, reply: &mut [u8]) {
    if step == 1 {
        let (sums, mut out) = (wire::take_residues(&reply[..4416], 1536).unwrap(), Vec::new());
        wire::put_values(&mut out, &sums.iter().map(|x| ring::add(*x, Q / 2)).collect::<Vec<_>>(), 23);
        reply[..4416].copy_from_slice(&out);
    }
}

/// The coordinator adds q / 2 to each sum of the one stage, so the cut lies inside the window that the signers test. A
/// release then shows on which side of the cut w - c s_2 lies, which bounds c s_2 at places near the cut. The play takes the
/// cut at 0, which serves for f = 1 but for places at the cut.
#[test]
#[ignore = "about two minutes of processor time"]
fn with_no_check_of_the_low_part_releases_bound_c_s_2() {
    let play = |&(cell, without): &(Cell, u64)| {
        let mut w = generated(&row(cell, 1), "cut");
        let (key, g) = (hand::key(&w).polys(), w.parties[0].group().clone());
        w.parties.iter_mut().for_each(|x| x.leave_out(without));
        w.coordinator.lie = Some(half_turn);
        let (tries, mut open, mut near, mut crossed, mut held) =
            (if without == 0 { 10 } else { 100 }, 0, 0, 0, 0);
        for (c, [z, w1, low], _) in (0..tries).filter_map(|_| release(&mut w, b"m", Q / 2, true)) {
            let (v, shift) = (image(&g, &z, &c), times(&c, &key[5..]));
            for l in (0..1536).filter(|&l| ring::centre(low[l]).abs() < 16 * 45) {
                // The arc of the image less w_1 is -1, 0 or 1.
                let arc = (16 * v[l] as i64 - low[l] as i64 + Q as i64).div_euclid(Q as i64) - w1[l] as i64;
                let (arc, to_cut) = ((arc + 8).rem_euclid(16) - 8, -ring::centre(low[l]) as i64);
                let above = if to_cut > 0 { arc == -1 } else { arc == 0 };
                near += 1;
                crossed += (arc != 0) as usize;
                held += (above == (16 * ring::centre(shift[l]) as i64 > to_cut)) as usize;
            }
            open += 1;
        }
        let state = if without == 0 { "under the check" } else { "with no check" };
        format!(
            "{}, {state}: {open} of {tries} responses open, {near} places lie within 45 of the cut, {crossed} have crossed it, and {held} bounds on c s_2 hold",
            name(cell)
        )
    };
    let mut lines = each(&[((3, 4, 1), rule::LOW_WIRE), ((2, 3, 1), rule::TAGS), ((3, 4, 1), 0)], play);
    let mut w = generated(&row((2, 3, 1), 1), "cut");
    w.coordinator.lie = Some(half_turn);
    lines.push(format!(
        "2 of 3, under the check: a signer ends in {:?}",
        hand::releases(&mut w, 1).unwrap_err()
    ));
    outcome("serac-cut", &lines);
}

/// The signers start twice on their stores and the same 64 bytes for each salt, and the coordinator plays the record of
/// the helper to the second start. The plain form takes new bytes for noise, and there the play reads all responses that
/// open, signed or not.
#[test]
fn the_sealed_form_repeats_its_noise() {
    let play = |&(cell, sealed): &(Cell, bool)| {
        let p = if sealed { row(cell, 2).sealed() } else { row(cell, 2) };
        let (base, orders) =
            (generated(&p, "twice"), [(Want::Kits, 64), (Want::Nonces, 32), (Want::Attempts, 32)]);
        let (g, j, [mut one, mut two]) =
            (base.parties[0].group(), cell.1 - 1, [(); 2].map(|_| rewritten(&base, |_, _| {})));
        let old = orders.map(|x| record(&mut one, x, 1, &|_, _| {}).unwrap());
        // A reader of the stored own key forms the noise of each attempt. The judge adds the share of the nonce.
        let (rid, own) =
            (old[2].request.name(&[]), &copies::store(&base, j).0.encode()[GROUP_BYTES + 1..][..32]);
        let rebuilt = |bytes: &[u8; 48]| {
            let right = |(of, names): &&((hash::Digest, usize), Vec<serac::order::Name>)| {
                let (party, a, mut y) = (&one.parties[j], of.1 as u8, Vec::new());
                let mut seed = hash::digest("serac/noise", &[bytes, own, &[j as u8], &rid, &[a]]);
                if sealed {
                    hash::prf(own.try_into().unwrap(), "serac/seed", &[&g.kid, &rid, &[j as u8, a]])
                        .squeeze(&mut seed);
                }
                Noise::new(&p).draw(&seed, &party.nonce(&names[0]).unwrap().share, &mut y, &mut Vec::new());
                y == party.attempt(*of).unwrap().0.y
            };
            one.coordinator.ready().iter().filter(right).count()
        };
        let (form, with) = if sealed {
            ("sealed", String::new())
        } else {
            ("plain", format!(", and of {} with the 48 bytes", rebuilt(&base.seeds.get("noise", j, 1))))
        };
        let head = format!(
            "{}, {form}: the stored own key and the request give the noise of {} of 32 attempts{with}",
            name(cell),
            rebuilt(&[0; 48])
        );
        orders.iter().zip(&old).for_each(|(x, old)| again(&mut two, *x, 2, old).unwrap());
        let sign = |w: &mut World, number: u8| {
            let all = (0..32).filter_map(|i| release(w, &[number, i], 0, false));
            all.filter(|x| x.2 || !sealed).map(|(c, [z, ..], _)| (z, c)).collect::<Vec<_>>()
        };
        let (first, second) = (sign(&mut one, 1), sign(&mut two, 2));
        let pairs = || first.iter().flat_map(|a| second.iter().map(move |b| (a, b)));
        // Responses on two nonces differ by about 150 thousand.
        let near = pairs().filter(|(a, b)| deviation(&minus(&a.0, &b.0)) < 110e3).count();
        let keys = pairs()
            .filter(|(a, b)| quotient(&a.0, &b.0, &a.1, &b.1).is_some_and(|s| forges(g.pk(), g.t(), &s)));
        format!("{head}; {near} pairs lie on one nonce, and {} give the key", keys.count())
    };
    let cases = [((2, 3, 1), true), ((3, 3, 1), true), ((2, 3, 1), false), ((3, 3, 1), false)];
    outcome("serac-restart", &each(&cases, play));
}

/// A cheater adds a known number to six places of each e_u. On a challenge whose signs at these places sum to 1 the
/// number T then moves so that the edge of the cells lies one cell above E = 2^40, and the coordinator goes on only there.
fn shifted(by: u64) -> String {
    let mut w = generated(&row((3, 3, 1), 1), "unchecked");
    let (key, p) = (hand::key(&w).polys(), w.parties[0].group().profile);
    let (layout, plan) = nonces::Layout::new(&Limits::new(&p), &w.terms, 7, 7, 24).unwrap();
    let place = plan.place_of_public(layout.slots[0].shown);
    let bend = |round: usize, sent: &mut Messages| {
        if round == plan.round(place) {
            let (part, mut out) = (&mut sent[0][plan.sent_at(place, 0)], Vec::new());
            let mut values = wire::take_wide(part, 256 * 24, 17).unwrap();
            (0..24 * 6).for_each(|i| {
                values[i / 6 * 256 + i % 6] = (values[i / 6 * 256 + i % 6] + by) & gr::mask(17)
            });
            wire::put_wide(&mut out, &values, 17);
            part.copy_from_slice(&out);
        }
    };
    if let Err(why) = record(&mut w, (Want::Nonces, 24), 0, &bend) {
        return format!("the batch of nonces ends in {why:?}");
    }
    let mut fill = |w: &mut World, want: Want| loop {
        let next = if want == Want::Attempts { w.coordinator.lacks(24, 24) } else { want };
        let lie: &dyn Fn(usize, &mut Messages) = if next == Want::Nonces { &bend } else { &|_, _| {} };
        record(w, (next, [24, 24, 256][next as usize]), w.batches.iter().sum(), lie).unwrap();
        if next == want {
            return;
        }
    };
    let (mut tested, mut leans) = (0, Vec::new());
    for message in (0u32..).map(u32::to_le_bytes) {
        let entries = until(&mut w, &message, 1, Some(&mut fill));
        let c = w.coordinator.current().unwrap().3.c;
        if c[..6].iter().map(|x| ring::centre(*x)).sum::<i32>() != 1 {
            continue;
        }
        let sent = answers(&mut w, &message, &entries);
        let Turn::Send(entries) = w.coordinator.round(&sent).unwrap() else { continue };
        if w.coordinator.current().unwrap().1 != 2 {
            continue;
        }
        let (view, sent) = (w.coordinator.current().unwrap().2, answers(&mut w, &message, &entries));
        if let Some(z) = opened(&w, &view, &sent) {
            let real = |v: &[u32]| v.iter().map(|x| ring::centre(*x) as f64).collect::<Vec<_>>();
            let dot = |a: &[f64], b: &[f64]| a.iter().zip(b).map(|(x, y)| x * y).sum::<f64>();
            let (z, shift) = (real(&z), real(&times(&c, &key[..5])));
            leans.push(dot(&z, &shift) / (dot(&shift, &shift) * dot(&z, &z) / 1280.0).sqrt());
        }
        w.coordinator.round(&sent).unwrap();
        tested += 1;
        if tested == 200 {
            break;
        }
    }
    let count = leans.len() as f64;
    let mean = leans.iter().sum::<f64>() / count;
    let error = ((leans.iter().map(|x| x * x).sum::<f64>() / count - mean * mean) / count).sqrt();
    format!(
        "{count} of {tested} tested nonces release, with a lean of {mean:.1} +- {error:.1} deviations along c s_1"
    )
}

/// A variant plays this with no rows for open places in batches of nonces.
#[test]
#[ignore = "it serves the variant"]
fn an_unchecked_u_moves_the_test() {
    let ends = each(&[(1u64 << 16) + (1 << 10) - (2288745 << 11) / 204800, 0], |by| shifted(*by));
    outcome(
        "serac-unchecked-u",
        &[format!("3 of 3, u shifted: {}", ends[0]), format!("3 of 3, u true: {}", ends[1])],
    );
}
