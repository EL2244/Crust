//! A file named late, and a second steering (proofs/glaze-centred.md, section 5), on row 17 with dealt coins. The
//! crate has no call that hands new tables to a signer. The variants add one, and the application approves each file.
//! A late file comes with a kept pass. The plays run through tools/variants.py.
use attacks_glaze::centred::*;
use attacks_glaze::honest::REDUCED;
use attacks_glaze::plain::{self, Scored};
use glaze::centred::{self, File};
use glaze::fips;
use glaze::params::Q;
use glaze::session::{self, Group};
use glaze::steer::{self, Pick, Table};
use std::collections::HashMap;
use std::sync::Arc;
use std::sync::atomic::Ordering::Relaxed;

/// The true file, with row b below 8 set to give g_b = -16 on the target of b alone. Its Y is still zero.
fn aimed(g: &Group, cells: &[[u16; 256]]) -> Vec<u8> {
    let (mut file, read, mut a) = (REDUCED.to_vec(), File::read(REDUCED).unwrap(), g.public().a.rows[0][1]);
    mldsa::ring::intt(&mut a);
    let (w, mut at) = (steer::summed(g.derived().cell, cells, 8)[0], 65_536);
    for b in 0..8 {
        let turned = |i: usize| if i >= b { a[i - b] as i64 } else { -(a[i + 256 - b] as i64) };
        let start = read.start(&std::array::from_fn(|i| (w[i] as i64 + turned(i)).rem_euclid(Q) as u32));
        file[128 * b..128 * (b + 1)].fill(0);
        for i in b + 1..512 {
            file[at..at + 2].copy_from_slice(&(if i < 192 { 0 } else { start[i] }).to_le_bytes());
            at += 2;
        }
    }
    file
}

/// The same with -number in Y[b][0], which adds the number to the offset on these targets.
fn numbered(aimed: &[u8], number: usize) -> Vec<u8> {
    let mut file = aimed.to_vec();
    for at in (0..8).map(|b| 225_088 + 768 * b) {
        file[at..at + 3].copy_from_slice(&(-(number as i32)).to_le_bytes()[..3]);
    }
    file
}

/// work(0), ..., work(7), each on a thread.
fn eight<T: Send>(work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let work = &work;
    std::thread::scope(|s| {
        let runs: Vec<_> = (0..8).map(|part| s.spawn(move || work(part))).collect();
        runs.into_iter().map(|run| run.join().unwrap()).collect()
    })
}

/// The bits of a hash that give the challenge.
fn read(hash: &[u8; 64], bits: usize) -> u32 {
    u32::from_le_bytes(hash[..4].try_into().unwrap()) & ((1 << bits) - 1)
}

/// The first new message whose challenge on this w1 stands in the list, with its count and the value in the list.
fn search(g: &Group, own: &Pick, list: &HashMap<u32, usize>, bits: usize) -> (Vec<u8>, usize, usize) {
    let found = |count: usize| {
        let message = format!("never approved {count}").into_bytes();
        let hash =
            mldsa::hash::commitment_hash(g.row().format.set(), &fips::mu(g.public(), &message), &own.w1);
        list.get(&read(&hash, bits)).map(|&number| (message, count, number))
    };
    (1..).find_map(found).unwrap()
}

/// All eight signers are honest, and the coordinator cheats. Once W opens it makes files that act as the true file but
/// on this W, where each adds a number to polynomial 0 of the offset and so gives another challenge on the approved
/// message. It keeps the offset U and the string w1 of the true file, and hashes new messages with this w1 until one of
/// the challenges returns. It names that file. If the attempt passes the joint test, U plus the sum of the responses
/// signs the new message. So that the search ends, SampleInBall reads only the first bits of its hash, in the signers
/// and in the verifier of common/mldsa. Among S challenges, n files then take S / n messages.
#[test]
fn a_file_named_late() {
    let key = deal();
    let g = Arc::new(group(&key, 17));
    let mu = fips::mu(g.public(), APPROVED);
    for (bits, files) in [(20, 32usize), (24, 128)] {
        mldsa::sample::CUT.store(bits, Relaxed);
        let mut s = Session::start(&vec![g.clone(); 8], || key.keys(17), bits as u64, 24).unwrap();
        let (id, mut counts, mut owns, mut forged) = (s.pool.id, Vec::new(), Vec::new(), Vec::new());
        let mut calls = 0;
        for b in 0..24 {
            let draw = (bits * 100 + b) as u64;
            let w = &s.world;
            let commit =
                |i, x: &mut session::Signer| x.commit(&plain::head(&id, b), &w.bytes("commit", i, draw));
            let commits = plain::each(&mut s.signers, commit).unwrap();
            let (reveal, sums) = plain::reveal(&g, &id, b, APPROVED, &commits);
            let pads = plain::each(&mut s.signers, |_, x| x.reveal(&reveal, APPROVED)).unwrap();
            let seeds: Vec<[u8; 32]> = pads.iter().map(|p| p[..].try_into().unwrap()).collect();
            let cells = session::open_sums(&g, &id, &w.set, b, &sums, &seeds).unwrap().remove(0);
            let (own, aimed) = (steer::steer(g.steering(), &mu, &cells, 8).unwrap(), aimed(&g, &cells));
            let pick = |number: usize| {
                let file = File::read(&numbered(&aimed, number)).unwrap();
                let table = Table::centred(g.public(), g.row().dev2, g.derived().cell, file);
                steer::steer(&table, &mu, &cells, 8).map(|p| (read(&p.c_tilde, bits), number))
            };
            let list = eight(|part| (1..=files).skip(part).step_by(8).filter_map(pick).collect::<Vec<_>>());
            let (message, count, number) = search(&g, &own, &list.concat().into_iter().collect(), bits);
            counts.push(count);
            let file = numbered(&aimed, number);
            let late = Arc::new(key.group(17, Some((&file, key.assumed(17, &file)))).unwrap());
            s.signers.iter_mut().for_each(|x| x.take_group(late.clone()));
            let request = [plain::head(&id, b), pads.concat()].concat();
            let scores =
                plain::each(&mut s.signers, |i, x| x.score(&request, &w.bytes("score", i, draw))).unwrap();
            let block =
                Scored { id, b, message: APPROVED.to_vec(), commits, reveal, sums, pads, request, scores };
            if let Some((pick, request)) = s.world.call(&block, 0) {
                calls += 1;
                let mut z = steer::offset(g.row().format, &own);
                for answer in s.call(0, pick, &request).unwrap().answers {
                    let sent = plain::unpack(&answer.unwrap());
                    z.as_flattened_mut().iter_mut().zip(sent).for_each(|(z, x)| *z += x as i64);
                }
                let centre = |x: i64| mldsa::ring::centre(mldsa::ring::reduce_signed(x)) as i64;
                let z: Vec<Int> = z.iter().map(|p| p.map(centre)).collect();
                let (hash, _) = fips::challenge(g.row().format, &fips::mu(g.public(), &message), &own.w1);
                let sig = g.public().finish(&hash, &z, &own.w1).unwrap_or_default();
                if mldsa::verify::verify(g.row().format.set(), &g.public().pk, b"", &message, &sig) {
                    forged.push(file);
                }
            }
            owns.push(own);
        }
        let mean = |counts: &[usize]| (counts.iter().sum::<usize>() as f64 / counts.len() as f64).log2();
        let due = bits - files.ilog2() as usize;
        let found = format!("2^{:.1} messages in the mean, S / n = 2^{due}", mean(&counts));
        say(&format!("{bits} bits, {files} files on each of 24 attempts"), &found);
        let outcome = format!("{calls} pass the joint test, and {} give a forgery", forged.len());
        say(&format!("{bits} bits, the first attempts of 24 blocks"), &outcome);
        if bits == 20 {
            let alone =
                |i: usize| search(&g, &owns[i], &HashMap::from([(read(&owns[i].c_tilde, bits), 0)]), bits).1;
            let counts = eight(|part| (part..24).step_by(8).map(alone).collect::<Vec<_>>()).concat();
            let found = format!("2^{:.1} messages in the mean, S / n = 2^{bits}", mean(&counts));
            say("20 bits, the file of the pool alone", &found);
        }
        mldsa::sample::CUT.store(512, Relaxed);
        let passes = |file: &&Vec<u8>| centred::install(&key.public(), &key.list, 17, file, None).is_ok();
        let passed: usize =
            eight(|part| forged.iter().skip(part).step_by(8).filter(passes).count()).iter().sum();
        say(
            &format!("{bits} bits, files behind a forgery that pass Rate"),
            &format!("{passed} of {}", forged.len()),
        );
    }
    // At full size the least sum of hash calls for files and new strings is 2 sqrt(S m), if a file takes m calls and a
    // new pair of message and w1 takes one. An attempt whose first cell is 0 mod 16 keeps its first admissible choice, so m is 1 / p for
    // the share p of admissible challenges in proofs/glaze.md. Other attempts hash 64 choices.
    for (format, tau, p) in [(65, 49, 0.196f64), (87, 60, 0.198)] {
        let all = (0..tau).map(|i| ((256 - i) as f64 / (tau - i) as f64).log2() + 1.0).sum::<f64>();
        let (few, many) = (1.0 + (all - p.log2()) / 2.0, 1.0 + (all + 6.0) / 2.0);
        let calls = format!("2^{few:.1} hash calls on one attempt in 16, and 2^{many:.1} on the others");
        say(&format!("computed for ML-DSA-{format}, S = 2^{all:.1}"), &calls);
    }
}

/// Party 0 is honest, and the tables of another file, the true one with X v0 + v0 for v0, reach it between Prove and
/// Answer. The seven others score and prove on these tables or, in the control, on those of the pool. The hash is whole.
#[test]
fn a_second_steering() {
    let key = deal();
    let (usual, mut file) = (Arc::new(group(&key, 17)), REDUCED.to_vec());
    let v0 = *File::read(REDUCED).unwrap().v0();
    for p in 0..256 {
        let sum = v0[p] + if p == 0 { -v0[255] } else { v0[p - 1] };
        file[618_304 + 3 * p..618_307 + 3 * p].copy_from_slice(&sum.to_le_bytes()[..3]);
    }
    let mut other = key.group(17, Some((&file, key.assumed(17, &file)))).unwrap();
    *other.parts().name = usual.name();
    let other = Arc::new(other);
    for (seven, text) in [(&other, "the other tables"), (&usual, "the tables of the pool")] {
        let groups: Vec<_> = (0..8).map(|place| if place == 0 { &usual } else { seven }.clone()).collect();
        let mut s = Session::start(&groups, || key.keys(17), 0, 12).unwrap();
        let (block, (k, _, request)) = (0..12)
            .find_map(|b| {
                s.scored(b).ok().and_then(|block| s.world.first_call(&block).map(|call| (block, call)))
            })
            .unwrap();
        let proofs = plain::each(&mut s.signers, |_, x| x.prove(&request)).unwrap();
        s.signers[0].take_group(other.clone());
        let answer = s.signers[0].answer(&plain::answer(&request[..34], &proofs, 0));
        let moments = Moments::new(&usual, &key.keys(17)[1..]);
        let under = |g: &Arc<Group>| {
            let world = plain::World {
                group: g.clone(),
                stores: vec![],
                set: (0..8).collect(),
                seeds: s.world.seeds,
            };
            Called { k, pick: world.pick(&block, k).unwrap(), answers: vec![answer.clone()] }
        };
        let fits = |g| s.release(&block, &under(g)).is_some_and(|r| moments.fits(&usual, &r));
        let on = match (fits(&usual), fits(&other)) {
            (true, false) => " on the challenge that it scored",
            (false, true) => " on the challenge of the other tables, which it did not score",
            _ => "",
        };
        say(
            &format!("the seven on {text}"),
            &(verdicts(&under(&usual)).replace("each party", "party 0") + on),
        );
    }
}
