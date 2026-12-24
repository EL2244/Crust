//! A false term list against two-layer Moraine. A small and a fast system share each list, and each has a known point
//! of its own. The forger removes the circuit (table 0) from a list and mends two coefficients, so that the list keeps
//! its values at both points. Under such a list the outer proof shows only that calls of the inner hash are run, so
//! the forger proves any statement, with no key and no signature.
use aggregate_reference::aggregate::{Need, verify};
use aggregate_reference::constants::{System, system};
use aggregate_reference::field::{E4, Field};
use aggregate_reference::message::{digest, msg, table};
use aggregate_reference::register::open;
use aggregate_reference::tables::{Term, TermList, load, matrix_words, parse};
use aggregate_reference::words_of;
use aggregate_verify::prover::{pins_module, plain_of, plain_terms};
use aggregate_verify::{Id, Message, two_layer};
use prove_gf128::outer::field::E as E2;
use prove_gf128::outer::layout::Layout;
use prove_gf128::outer::params::{Frame, Level, Params, ProofFormat};
use prove_gf128::outer::pool::Buf;
use prove_gf128::outer::simd::E8;
use prove_gf128::outer::transcript::{Prover, ProverGrind};
use prove_gf128::outer::{keccak_layers, open_outer, opening, trace, weight_outer};
use std::num::NonZero;

const CONTEXT: &[u8] = b"cases";
const SIGNED: [u8; 32] = [0x5e; 32];
const OTHER: &[u8] = b"a block that nobody signed";

fn file(kind: &str, name: &str) -> Vec<u8> {
    aggregate_vectors::file("two-layer", kind, name)
}
fn formatted(body: &[u8]) -> Vec<u8> {
    [&[0, CONTEXT.len() as u8], CONTEXT, body].concat()
}
/// The plain file form of a list (aggregate-proof-system.md, section 6).
fn written(t: &TermList) -> Vec<u8> {
    let mut n = vec![t.big_mu as u64, t.big_mr as u64, 4];
    n.extend(t.layout.iter().flat_map(|x| [x.0, x.1, x.2]));
    n.push(t.values.len() as u64 - 1);
    n.extend(t.values[1..].iter().flat_map(|v| v.words()));
    n.push(t.templates.len() as u64);
    for x in &t.templates {
        n.extend([x.rb as u64, x.entries.len() as u64]);
        n.extend(x.entries.iter().flat_map(|e| [(e.0 << 12 | e.1 << 6 | e.2) as u64, e.3 as u64]))
    }
    n.push(t.terms.len() as u64);
    for x in &t.terms {
        n.extend([x.tab as u64, x.template as u64, x.r0, x.sr, x.c0, x.sc, x.len, x.coef as u64])
    }
    let mut out = b"TRW1".to_vec();
    for mut v in n {
        while v >= 128 {
            out.push(v as u8 | 128);
            v >>= 7
        }
        out.push(v as u8)
    }
    out
}
/// The point at which a list is evaluated, which anyone draws from the system's key.
fn known_point(sys: &System, nv: usize) -> Vec<E4> {
    let key: Vec<u8> = sys.key.iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut bytes = vec![0; 32 * nv];
    mldsa::Xof::shake256().with(b"aggregate/table-point").with(&key).finish().squeeze(&mut bytes);
    words_of(&bytes).chunks(4).map(E4::from_words).collect()
}
/// The list without table 0. With mend, the entries of the unused tables 1 and 2 take the coefficients under which the
/// list keeps its values at the points of both systems.
fn false_list(honest: &[u8], bytes: [u8; 2], mend: bool) -> Vec<u8> {
    let (whole, mut t) = (parse(honest).unwrap(), parse(honest).unwrap());
    let points = bytes.map(|b| known_point(&system(b).unwrap(), whole.nv()));
    let at = |t: &TermList| [t.tab(&points[0]), t.tab(&points[1])];
    t.terms.retain(|x| x.tab != 0);
    if mend {
        let (free, kept): (Vec<Term>, _) = t.terms.drain(..).partition(|x| x.tab == 1 || x.tab == 2);
        assert!(free.len() == 2 && free.iter().all(|x| x.coef == 0));
        t.terms = kept;
        let (want, rest) = (at(&whole), at(&t));
        let gap = [want[0] + rest[0], want[1] + rest[1]];
        let kept = std::mem::replace(&mut t.terms, free);
        let second = t.terms.split_off(1);
        let a = at(&t);
        let first = std::mem::replace(&mut t.terms, second);
        let b = at(&t);
        let over = (a[0] * b[1] + a[1] * b[0]).inverse();
        t.values.extend([(gap[0] * b[1] + gap[1] * b[0]) * over, (a[0] * gap[1] + a[1] * gap[0]) * over]);
        t.terms = first.into_iter().chain(t.terms.drain(..)).collect();
        (t.terms[0].coef, t.terms[1].coef) = (t.values.len() - 2, t.values.len() - 1);
        t.terms.extend(kept);
        assert!(at(&t) == want)
    }
    written(&t)
}
/// The outer proof of a witness that holds the statement, calls on zero inputs and zeros, for empty matrices.
fn outer(sys: &System, id: &[u8], stmt: &[u64]) -> Vec<u64> {
    let lay = Layout {
        mu: sys.mu,
        lu: 6,
        nb: sys.nb,
        na: sys.na,
        mi: sys.m - 5,
        sl: sys.sl,
        cut: sys.cut as usize,
    };
    let level = |l: &aggregate_reference::constants::Level| Level {
        k: l.k,
        rate: l.rate,
        fam: vec![0; l.t],
        grind: l.gq as usize,
        ecap: 0,
    };
    let format = ProofFormat::Outer(Frame { class: sys.byte, gm: sys.gm as usize });
    let p = Params { lay, levels: sys.levels.iter().map(level).collect(), format };
    let mut w = vec![0; 1 << lay.mu];
    trace::write_calls(&lay, |_| None, &mut w);
    stmt.iter().enumerate().for_each(|(i, x)| w[lay.phys(lay.stmt(i))] = *x);
    let mut tr = Prover::keyed(sys.byte, false, &[&words_of(id)[..], &[0], &stmt[1..]].concat());
    tr.send(&[0]);
    let committed = opening::commit(&p, &w, &mut tr);
    let samples = open_outer::first(&p, &w, &mut tr);
    let (rp, ..) = keccak_layers::front::prove_slices(&lay, &w, &trace::States::new(&lay, &w), &mut tr);
    tr.pow(sys.m + 7);
    let (delta, _) = (tr.chals(6), tr.chals(sys.m + 1));
    for k in (0..sys.m).rev() {
        let sent = if k < 5 { 3 } else { 2 };
        tr.send_e(&vec![E2::ZERO; sent]);
        tr.chal_d(sent + 1);
    }
    tr.send(&[0; 12]);
    tr.nonce(sys.gm as usize);
    let (_, ts, m) = (tr.chals(3), tr.chals(sys.sl), tr.chals(2));
    let mut weight = Buf::<E8>::pooled(1 << (lay.mu - 3));
    weight_outer::switch(&rp, &delta, &mut weight);
    weight_outer::add_statement(&lay, &ts, m[1], &mut weight);
    open_outer::open(&p, committed, &w, &mut weight, samples, &mut tr);
    assert!(!tr.failed);
    tr.into_outer_words()
}
/// The forger. It takes the system byte, the list that it shipped, the header, the message and the indices of each
/// entry, all in shard 0.
fn forged(byte: u8, list: &[u8], name: &str, message: &[u8], entries: &[Vec<usize>]) -> Vec<u8> {
    let (sys, terms, bytes, id) =
        (system(byte).unwrap(), parse(list).unwrap(), file("header", name), file("id", name));
    assert!(terms.terms.iter().all(|x| x.tab != 0) && entries.len() == sys.k && sys.class.ht == 0);
    let header = open(&bytes, &id.clone().try_into().unwrap()).unwrap();
    let (mu, mr, nu) = (sys.big_mu, sys.big_mr, sys.class.nu);
    // The accumulator stands at the point whose free coordinates are zero, with the value that the check computes.
    let mut point = vec![E4::ZERO; terms.nv()];
    point[terms.nv() - 1] = E4::ONE;
    let lists: Vec<Vec<&[u8]>> = entries.iter().map(|e| vec![message; e.len()]).collect();
    let tables: Vec<_> = lists.iter().map(|m| table(nu, m)).collect();
    let value = terms.tab(&point) + msg(&point, mu, mr, nu as usize, &tables);
    let mut stmt = [&[1, 65535], &sys.key[..], &words_of(&bytes)[1..8], &header.inner_salt()].concat();
    stmt.resize(32, 0);
    stmt.extend(point.iter().rev().chain([&value]).flat_map(|e| e.words()));
    let mut out = vec![byte];
    for (e, m) in entries.iter().zip(&lists) {
        let mut bits = vec![0u8; 1 << (nu - 3)];
        e.iter().for_each(|i| bits[i / 8] |= 1 << (i % 8));
        stmt.extend(words_of(&bits));
        stmt.extend(digest(&header.inner_salt(), m));
        out.push(0);
        out.extend(&bits[..header.shard_keys(0).div_ceil(8)])
    }
    let carried = vec![0; 4 * (sys.class.cz + 23)].into_iter().chain(value.words());
    out.extend(carried.chain(outer(&sys, &id, &stmt)).flat_map(|w| w.to_le_bytes()));
    out
}
fn honest_list(byte: u8) -> Vec<u8> {
    plain_terms(&pins_module().iter().find(|p| p.class == byte).unwrap().pin).unwrap()
}

/// The reference verifier takes its lists as files. The keys of the vectors signed no message OTHER.
#[test]
fn reference() {
    let header = open(&file("header", "256"), &file("id", "256").try_into().unwrap()).unwrap();
    let check = |list: &[u8], message: &[u8], bytes: &[u8]| match load(list) {
        None => "the list does not load".to_string(),
        Some(tied) => match verify(&header, &[tied], message, bytes, Need::AtLeast(1)) {
            Ok(signers) => format!("accepted for {} of 256 keys", signers.len()),
            Err(why) => format!("refused, {why:?}"),
        },
    };
    let (honest, other) = (honest_list(16), formatted(OTHER));
    println!(
        "play: true list, honest aggregate: {}",
        check(&honest, &formatted(&SIGNED), &file("aggregate", "16"))
    );
    let (bare, mended) = (false_list(&honest, [16, 18], false), false_list(&honest, [16, 18], true));
    // One inner proof of this class holds 192 keys at most.
    let bytes = forged(18, &mended, "256", &other, &[(0..192).collect()]);
    println!("play: true list, forged aggregate: {}", check(&honest, &other, &bytes));
    println!("play: false list, coefficients not mended, forged aggregate: {}", check(&bare, &other, &bytes));
    println!(
        "play: false list, forged aggregate on a message that nobody signed, at the cap of one inner proof: {}",
        check(&mended, &other, &bytes)
    )
}
/// The verifier holds its lists as packed files of its build. The file of systems 28 and 30 is replaced by a stored
/// one, which holds the forger's list. As a control, system 28 pins another value, which this list misses.
#[test]
fn verifier() {
    let list = plain_of(include_bytes!("../../../aggregate/verify/vectors/forged-28.trc")).unwrap();
    let honest = plain_of(include_bytes!("../../../aggregate/verify/tables/7d-c28.trc")).unwrap();
    let (stored, own) = (parse(&list).unwrap(), parse(&false_list(&honest, [28, 30], true)).unwrap());
    let same = (0..16).all(|tab| matrix_words(&stored, tab) == matrix_words(&own, tab));
    println!("play: the stored file holds the tables of the forger's list: {same}");
    let header =
        two_layer::open(&file("header", "1024"), &Id::trusted(&file("id", "1024")).unwrap()).unwrap();
    let check = |byte: u8, body: &[u8], bytes: &[u8]| {
        let (systems, message) = (two_layer::load(&[byte]), Message::new(CONTEXT, body).unwrap());
        match two_layer::verify(
            &systems,
            &header,
            &message,
            bytes,
            aggregate_verify::Need::AtLeast(NonZero::<u64>::MIN),
        ) {
            Ok(signers) => format!("accepted for {} of 1024 keys", signers.indices().count()),
            Err(why) => format!("refused, {why:?}"),
        }
    };
    println!(
        "play: true list of system 24, honest aggregate: {}",
        check(24, &SIGNED, &file("aggregate", "24"))
    );
    let parts: Vec<Vec<usize>> = (0..4).map(|c| (256 * c..256 * (c + 1)).collect()).collect();
    let mut bytes = forged(30, &list, "1024", &formatted(OTHER), &parts);
    println!(
        "play: false list, forged aggregate on a message that nobody signed: {}",
        check(30, OTHER, &bytes)
    );
    *bytes.last_mut().unwrap() ^= 1;
    println!("play: false list, the same with its last bit changed: {}", check(30, OTHER, &bytes));
    bytes[0] = 28;
    println!("play: false list under system 28, whose value it misses: {}", check(28, OTHER, &bytes))
}
