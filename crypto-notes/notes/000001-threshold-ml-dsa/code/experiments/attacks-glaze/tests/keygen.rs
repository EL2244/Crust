//! Rules of the rounds in key generation for Glaze: those of section 6 of proofs/glaze-keygen.md, and three names in
//! hashes (index and kind in Draw, and the salt in a piece). Each play runs against the crate at 5 of 7, with true
//! hashes, ML-KEM and signatures. The files variants/keygen-*.toml drop the rules. A recentred key at 5 of 7 comes from
//! the module lab of glaze-keygen.
mod keygen_common;
use keygen_common::*;

const FOUR: [usize; 4] = [3, 4, 5, 6];

/// src/keygen.rs forms the values of the crate: seeds, pieces, noises, masks, tags and the key.
#[test]
fn the_formulas_of_the_plays_are_those_of_the_crate() {
    for lab in [false, true] {
        let g = Rig::new(&[], lab);
        let (p, mut ring) = (&g.plan, g.ring(1));
        ring.until(5).unwrap();
        let (record, names, all) =
            (ring.end(0).record.clone(), ring.names(), g.held(&g.others(&[]), 1, &ring));
        assert!(p.stored(&ring.end(2).string).iter().all(|(h, seed)| all[h] == *seed));
        assert!(p.same(&names.sid, &g.machines[2], 5, ring.sent(1), &all) == ring.sent(2)[2].to[5]);
        assert!(p.agree(&names, 2, 5, &all) == ring.sent(3)[2].to[5]);
        assert!(
            p.seal(&g.machines[2], &g.starts(1)[2], &ring.sent(1)[2].all, 5, &all) == ring.sent(1)[2].to[5]
        );
        assert!(p.com(&names.sid, 2, &ring.sent(4)[2].all) == ring.sent(3)[2].all);
        assert!(p.key(&names.rho, ring.sent(4)) == p.opened(&record));
        assert!(p.restring(&ring.end(2).string, &record, &all) == ring.end(2).string);
        let (mut key, cert) = (p.pieces(&names, &all, |_| 1), ring.certificate(&record, &[]));
        if lab {
            let dealt = p.pieces(&names, &all, |h| p.holders.contains(&(h, 2)).into());
            let bare = plus(&residues(&dealt), 1, &residues(&p.psi(&names, &g.machines[2], &g.starts(1)[2])));
            let v = g.others(&[2]).iter().fold(bare, |v, &j| plus(&v, 1, &p.mask(&names, 2, j, &all)));
            assert!(v == unpack(&ring.sent(4)[2].all)[..11]);
            add(&mut key, -1, &centred(&p.opened(&record).0));
        }
        assert_eq!(judged(p, &record, &cert, &key), "certified, and a forgery passes");
        assert_eq!(judged(p, &record, &cert, &short(11)), "certified, and no forgery");
        let keys = g.keys(&record, &cert, &[0, 1, 2, 3, 4], |i| ring.end(i).string.clone());
        assert!(signs(&g.group(&record, &cert), keys, g.seeds));
    }
}

/// With no corrupt party, the coordinator lists commitments of its own at all places, and then their openings.
#[test]
fn own_commitment() {
    for lab in [false, true] {
        let g = Rig::new(&[], lab);
        let play = || {
            let (p, mut ring, all) = (&g.plan, g.ring(1), g.others(&[]));
            let names = ring.until(3)?.names();
            let point = p.image(&names.rho, &residues(&short(11)));
            let opening = [vec![0; PACKED * p.first()], pack(&point), vec![7; 32]].concat();
            let coms: Vec<_> = all.iter().map(|&j| (j, p.com(&names.sid, j, &opening))).collect();
            let shown = with(ring.sent(3), &coms);
            ring.some(3, &all, |_| shown.clone())?;
            ring.some(4, &all, |_| vec![Message { all: opening.clone(), to: Vec::new() }; 7])?;
            Ok(judged(p, &ring.end(0).record, &listed(ring.sent(5)), &short(11)))
        };
        let name = format!("the coordinator alone lists its own commitments, {}", g.class());
        report(&name, &told(play()), "party 0 refuses in round 4 (Refused)");
    }
}

/// Cheaters see the honest openings, and move their images so that t is the image of their own short vector.
#[test]
fn last_openings() {
    for (lab, cheaters) in [(false, &[4, 5, 6][..]), (true, &[4, 5, 6]), (false, &[5, 6])] {
        let g = Rig::new(&[], lab);
        let play = || {
            let (p, mut ring, honest) = (&g.plan, g.ring(1), g.others(cheaters));
            let rho = ring.until(4)?.names().rho;
            let by = plus(&p.image(&rho, &residues(&short(11))), -1, &p.key(&rho, ring.sent(4)).1);
            let mut shown = ring.sent(4).to_vec();
            // A polynomial of degree 4 has room for four zeros beside its value at zero.
            cheaters
                .iter()
                .for_each(|&c| shift(&mut shown[c].all, p.first(), &vanishing(&by, &honest[..4], c)));
            ring.some(4, &honest, |_| shown.clone())?;
            let record = &ring.end(0).record;
            Ok(judged(p, record, &ring.certificate(record, &g.of(cheaters)), &short(11)))
        };
        let name = format!("{} cheaters open last, {}", cheaters.len(), g.class());
        report(&name, &told(play()), "party 0 refuses in round 5 (Test)");
    }
}

/// One cheater sees all openings, and adds (0, delta) to its part of u_0.
#[test]
fn late_part_of_u0() {
    for plant in [false, true] {
        let g = Rig::new(&[], true);
        let play = || {
            let (p, mut ring) = (&g.plan, g.ring(1));
            let rho = ring.until(4)?.names().rho;
            let (u0, t) = p.key(&rho, ring.sent(4));
            let by = if plant {
                plus(&t, -1, &p.image(&rho, &residues(&short(11))))
            } else {
                clearing(p, &u0, &t)
            };
            let mut shown = ring.sent(4).to_vec();
            shift(&mut shown[6].all, 5, &by);
            ring.some(4, &g.others(&[6]), |_| shown.clone())?;
            let record = &ring.end(0).record;
            let cert = ring.certificate(record, &g.of(&[6]));
            Ok(if plant { judged(p, record, &cert, &short(11)) } else { cleared(p, record, &cert) })
        };
        let name =
            if plant { "one cheater moves t to a key of its own" } else { "one cheater picks low bits of t" };
        report(name, &told(play()), "party 0 refuses in round 5 (Test)");
    }
}

/// With no corrupt party, the coordinator sees all openings and moves the own opening in the reply to each party.
#[test]
fn own_opening() {
    for (lab, plant) in [(false, true), (true, false), (true, true)] {
        let g = Rig::new(&[], lab);
        let play = || {
            let (p, mut ring) = (&g.plan, g.ring(1));
            let rho = ring.until(4)?.names().rho;
            let ((u0, t), sent) = (p.key(&rho, ring.sent(4)), ring.sent(4).to_vec());
            let over = plus(&t, -1, &p.image(&rho, &residues(&short(11))));
            let shown = |i: usize| {
                let mut shown = sent.clone();
                if lab {
                    shift(&mut shown[i].all, 5, &if plant { over.clone() } else { clearing(p, &u0, &t) });
                } else {
                    // The value at zero reads the first five points, and the other four of them stay.
                    let stay: Vec<usize> = (0..5).filter(|&j| j != i).take(4).collect();
                    shift(&mut shown[i].all, 0, &vanishing(&plus(&t, -1, &plus(&t, 1, &over)), &stay, i));
                }
                shown
            };
            ring.some(4, &g.others(&[]), shown)?;
            let (record, cert) = (&ring.end(0).record, listed(ring.sent(5)));
            Ok(if plant { judged(p, record, &cert, &short(11)) } else { cleared(p, record, &cert) })
        };
        let aim = if plant { "to plant a key" } else { "to pick low bits of t" };
        let name = format!("the coordinator alone moves each own opening {aim}, {}", g.class());
        report(&name, &told(play()), "party 0 refuses in round 5 (Test)");
    }
}

/// The coordinator sees all coins, and shows each party another coin at its own place. Salts then differ, so (G6)
/// stops the run where (G3) does not, and the move gains nothing.
#[test]
fn own_coin() {
    let g = Rig::new(&[], false);
    let play = || {
        let mut ring = g.ring(1);
        let sent = ring.until(2)?.sent(2).to_vec();
        ring.some(2, &g.others(&[]), |i| with(&sent, &[(i, vec![7; 64])]))?;
        ring.until(5)?;
        Ok("all sign".into())
    };
    report("the coordinator alone changes each own coin", &told(play()), "party 0 refuses in round 3 (Test)");
}

/// A dealer seals one seed to party 0 and another to the second honest holder of a set, and the cheaters fit their
/// images. Where the roots of a pair differ, the coordinator returns each tag to its sender, or it forwards the tags of
/// honest parties while the dealer fits its own. At party 0 only the tag of the second holder is at stake.
#[test]
fn two_seeds() {
    let refused = "party 0 refuses in round 3 (Test)";
    let sound = "certified; the pair holds one key, and its two noises agree in 2816 of 2816 values";
    let plays = [
        (false, &FOUR[..], false, false, sound),
        (false, &FOUR, true, false, refused),
        (false, &FOUR, true, true, refused),
        (false, &[5, 6], true, false, refused),
        (false, &[5, 6], true, true, refused),
        (true, &FOUR, true, false, refused),
    ];
    for (lab, cheaters, split, returns, expected) in plays {
        let g = Rig::new(&[], lab);
        let play = || {
            let (p, mut ring, honest) = (&g.plan, g.ring(1), g.others(cheaters));
            let fit =
                |h: &&(u32, usize)| cheaters.contains(&h.1) && (h.0 & set_of(&honest)).count_ones() == 2;
            let (set, dealer) = *p.holders.iter().find(fit).unwrap();
            let two = members(set & set_of(&honest))[1];
            let held = g.held(cheaters, 1, &ring);
            let mut other = held.clone();
            if split {
                other.insert(set, [7; 32]);
            }
            let (m, start) = (&g.machines[dealer], g.starts(1)[dealer]);
            ring.tape[0][dealer].to[two] = p.seal(m, &start, &ring.sent(1)[dealer].all, two, &other);
            let relayed = |sent: &[Message], i: usize| {
                let mut shown = sent.to_vec();
                let apart = |j: &usize| *j != i && (i == two || *j == two) && set >> i & 1 == 1;
                for j in members(set).into_iter().filter(apart).filter(|_| returns || i == dealer) {
                    shown[j].to[i] = sent[i].to[j].clone();
                }
                shown
            };
            let names = ring.until(2)?.names();
            let mut second = ring.sent(2).to_vec();
            if split && !returns {
                second[dealer].to[two] = p.same(&names.sid, m, two, ring.sent(1), &other);
            }
            ring.some(2, &honest, |i| relayed(&second, i))?;
            ring.some(2, cheaters, |i| if split { relayed(&second, i) } else { second.clone() })?;
            // The dealer's own run takes the value agree for its own seed.
            let mut third = ring.sent(3).to_vec();
            let mut own = if split { relayed(&third, dealer) } else { third.clone() };
            if split && !returns {
                own[two].to[dealer] = p.agree(&names, two, dealer, &held);
                third[dealer].to[two] = p.agree(&names, dealer, two, &other);
            }
            let opened = ring.some(3, cheaters, |i| if i == dealer { own.clone() } else { third.clone() });
            opened.or_else(|_| ring.some(3, &honest, |i| relayed(&third, i)))?;
            // The image of the second holder lies this far from the polynomial of the others.
            let mut apart = p.draw(&names, set, &other);
            add(&mut apart, -1, &p.draw(&names, set, &held));
            let zero = vec![[0; 256]; 6];
            let off = plus(&zero, p.weight(set, two), &p.image(&names.rho, &residues(&apart)));
            let point = |&h: &usize| (h as u32 + 1, if h == two { off.clone() } else { zero.clone() });
            let (points, mut fourth): (Vec<_>, _) =
                (honest.iter().map(point).collect(), ring.sent(4).to_vec());
            for &c in cheaters {
                shift(&mut fourth[c].all, p.first(), &through(&points, c as u32 + 1));
                third[c].all = p.com(&names.sid, c, &fourth[c].all);
            }
            ring.some(3, &honest, |i| relayed(&third, i))?;
            honest.iter().for_each(|&h| fourth[h] = ring.sent(4)[h].clone());
            ring.some(4, &honest, |_| fourth.clone())?;
            let record = &ring.end(0).record;
            let cert = ring.certificate(record, &g.of(cheaters));
            // The judge reads both stores.
            let mut set = [&[0, two][..], &g.others(&[0, two])[..3]].concat();
            set.sort();
            let key =
                |i: usize| keys(&p.load(record, i, &ring.end(i).string, &cert).unwrap(), 101, &set).unwrap();
            let noise = |i: usize| p.draw(&names, set_of(&[0, two]), &p.stored(&ring.end(i).string));
            let alike = if key(0).pairs[two] == key(two).pairs[0] { "one key" } else { "two keys" };
            let equal = equal(&noise(0), &noise(two));
            Ok(format!(
                "certified; the pair holds {alike}, and its two noises agree in {equal} of 2816 values"
            ))
        };
        let (seeds, tags) =
            (if split { "two seeds" } else { "one seed" }, if returns { "returned" } else { "forwarded" });
        let name =
            format!("{seeds} from a dealer among {} cheaters, {}, tags {tags}", cheaters.len(), g.class());
        report(&name, &told(play()), expected);
    }
}

/// Four cheaters try each string that they have seen as the seed that they lack.
#[test]
fn names_of_draws() {
    let g = Rig::new(&[], false);
    let (p, mut ring) = (&g.plan, g.ring(1));
    ring.until(5).unwrap();
    let (record, names) = (&ring.end(0).record, ring.names());
    let held: Held = FOUR.iter().flat_map(|&c| p.stored(&ring.end(c).string)).collect();
    let (known, t) = (p.pieces(&names, &held, |_| 1), p.opened(record).1);
    let coins = ring.sent(2).iter().map(|m| m.all[..32].try_into().unwrap());
    let key = |seed: [u8; 32]| {
        let mut key = p.draw(&names, 0b111, &Held::from([(0b111, seed)]));
        add(&mut key, 1, &known);
        (p.image(&names.rho, &residues(&key)) == t).then_some(key)
    };
    let found = held.values().copied().chain(coins).find_map(key).unwrap_or(known.clone());
    let outcome = judged(p, record, &listed(ring.sent(5)), &found);
    report("four cheaters try seen strings as the hidden seed", &outcome, "certified, and no forgery");
}

/// A dealer sees the first messages of all others, and tries bytes for its run until one of its pieces starts with
/// twelve positive values. It does not know the salt, and takes zeros for it.
#[test]
fn salt_in_pieces() {
    let g = Rig::new(&[], false);
    let (p, m, first) = (&g.plan, &g.machines[6], g.ring(1).sent(1).to_vec());
    let set = p.holders.iter().find(|h| h.1 == 6).unwrap().0;
    let place = p.holders.iter().filter(|h| h.0 >> 6 == 1).position(|h| h.0 == set).unwrap();
    let positive = |x: &[Int]| x[0][..12].iter().filter(|&&v| v > 0).count();
    let fits = |start: &Start| {
        let cm = digest::<64>("coin", &[&p.did, &number(6), &p.coins::<64>(m, start, 0, 0)]).to_vec();
        let names = Names { salt: [0; 64], ..p.names(&with(&first, &[(6, cm)]), &[]) };
        positive(&p.draw(&names, set, &Held::from([(set, p.coins(m, start, 1, place))]))) == 12
    };
    let mut starts = g.starts(1);
    starts[6] = (0..).map(|x| Start(1, g.seeds.get("try", 6, x))).find(fits).unwrap();
    let mut ring = Ring::start(p, &g.machines, &starts).unwrap();
    ring.until(5).unwrap();
    // The judge reads all stores, and takes the pieces whose sum has the image t.
    let all: Held = (0..7).flat_map(|i| p.stored(&ring.end(i).string)).collect();
    let t = p.opened(&ring.end(0).record).1;
    let sums = |n: &Names| p.image(&n.rho, &residues(&p.pieces(n, &all, |_| 1))) == t;
    let names = [ring.names(), Names { salt: [0; 64], ..ring.names() }].into_iter().find(sums).unwrap();
    let outcome = format!("{} of the first 12 values are positive", positive(&p.draw(&names, set, &all)));
    report("a dealer picks among its runs", &outcome, "6 of the first 12 values are positive");
}
