//! One block on row 142 and one on row 211, each with its proof toward two verifiers. All inputs follow from the
//! streams named here.
use glaze::draw::Draw;
use glaze::latent::{self, Toss};
use glaze::params::P;
use glaze_joined::{rotation, rows, toss, wire};
use glaze_lasting_samples::draws::Draws;
use glaze_lasting_samples::inner::{Label, Part, Use, Vectors as Public};
use glaze_lasting_samples::relation::{self, Block, Numbers, Places, Pre, Statement, lab, signed, values};
use glaze_lasting_samples::samples::{self, On, Toward};
use glaze_lasting_samples::short::SIZES;
use glaze_lasting_samples::wide::{Modulus, reduce};
use glaze_proof::Fp;
use harness::hex;
use harness::vectors::{self, Vectors};
use mldsa::keccak::Xof;
use moulin_core::field::Fp as Slot;
use moulin_core::secret::Secret;
use moulin_mpc::ring::I192;

#[test]
fn relation() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/relation.txt");
    let head = "glaze-lasting-samples, section 7: a block of party 3 with attempt 5, on the numbers of row 142.
Rotation and shifts come from the toss seed as in the joined form. Values mod P are packed at 44 bits.
A name with the word digest holds 32 bytes of SHAKE256 on long bytes. The call takes the bytes 07 (32 times).
The own secret has rank 1 and the entries x mod 41 - 20, entry x of all long tags toward h is (x + h)^2 mod 4000037 - 2000000,
and digit c is 107 c - 1024. The sid of the set-up is 01 (64 times), and the path 09 (48 times).
Lines with 'row 211' give the same on the numbers of that row, where tau is 49.
The last lines hold what no sent byte shows: the rests rs and the numbers [lt] + dt modulo Q2 of both proofs, by column and place
in 24 bytes each, the rests of a call on other bytes (32 times) toward 4 alone, and G in two bytes an entry, where a word
of its row 0 lies past the table.";
    let mut v = Vectors::open(path, head);
    let hidden = [block(&mut v, 142, 60, ""), block(&mut v, 211, 49, "row 211, ")];
    hidden.concat().iter().for_each(|(name, value)| v.text(name, value));
    let stream = || {
        let mut x = Xof::labelled(b"glaze-samples/matrix");
        [&[1; 64][..], &[2], &AGAIN.to_le_bytes()].into_iter().for_each(|part| x.absorb_string(part));
        x.finish()
    };
    let (mut first, mut g) = ([0; 4 * values::TESTED], vec![0; values::ROWS * values::TESTED]);
    stream().squeeze(&mut first);
    assert!(first.as_chunks().0.iter().any(|&w| u32::from_le_bytes(w) >> 1 >= SIZES[SIZES.len() - 1]));
    signed::hidden_matrix(&mut stream(), &mut g);
    assert!(g == signed::matrix(&mut stream()));
    let name = format!(
        "G digest with a second draw, binding 01 (64 times), leaf 02, first stage {AGAIN} in 4 bytes"
    );
    v.digest(&name, &Vec::from_iter(g.iter().flat_map(|x| x.to_le_bytes())));
    v.finish();
}

/// The least number whose stream has a word past the table in row 0.
const AGAIN: u32 = 39_319;

fn digest(x: &[I192]) -> String {
    hex(&vectors::digest(&Vec::from_iter(x.iter().flat_map(|x| x.0).flat_map(u64::to_le_bytes))))
}

/// The lines of one block, whose names start with front. It gives those that stand at the end of the file.
fn block(v: &mut Vectors, row: u8, tau: i64, front: &str) -> Vec<(String, String)> {
    let n = rows::follows(&rows::row(row).expect("a row")).numbers;
    let numbers = Numbers { m0: n.m0, m1: n.m1, b: n.b, constant: n.constant, slack: n.slack, tau };
    let name = |x: &str| format!("{front}{x}");
    let mut d = Draw::new("glaze-samples/vectors", &[name("relation").as_bytes()]);
    let (mut seed, mut sid, mut binding) = ([0u8; 64], [0u8; 64], [0u8; 64]);
    [&mut seed, &mut sid, &mut binding].into_iter().for_each(|x| d.fill(x));
    let mut c = [0i64; 256];
    while c.iter().filter(|&&x| x != 0).count() < tau as usize {
        c[d.below(256) as usize] = 1 - 2 * d.below(2) as i64;
    }
    let mut kappa: [i32; 128] = std::array::from_fn(|_| d.below(81) as i32 - 40);
    kappa[0] = (n.b * n.b / 100).isqrt() as i32;
    let whole = std::array::from_fn(|t| match t {
        0..128 => kappa[t] as i64,
        128 => 0,
        _ => -kappa[256 - t] as i64,
    });
    let (kc, pad) = glaze::score::pad(&whole, &c, n.b).expect("a pad");
    let (shifts, turn, fixed) =
        (toss::shifts(&seed, 3, 5), rotation::matrix(&seed, 3, 0), latent::fix(&mut d));
    let tossed_shifts = Toss { shift: shifts[0] as usize, shift2: shifts[1] as usize };
    let rho = latent::draw(&mut d, &fixed, &tossed_shifts, &rotation::expand(&seed, 3, 0)).rho;
    let radius = ((rho + (1 << 53)) >> 54) as i64;
    let turned = |t: usize| (0..257).map(|i| turn[257 * t + i] as i64 * fixed.a[i]).sum::<i64>();
    let n1 = ((0..256).map(|t| kc[t] * turned(t)).sum::<i64>() + pad * turned(256) + (1 << 19)) >> 20;
    let mut fp = || Fp::new(d.below(P));
    let (e, mu, lambda) = (fp(), [fp(), fp(), fp(), fp()], [fp(), fp(), fp(), fp()]);
    let link = std::array::from_fn(|j| mu[j] + lambda[j] * e);
    let score = e + Fp::from_i64(n.constant - radius * (n.m0 * n1 + n.m1 * radius) + 12_345);
    let (context, a) = (toss::context(&sid, 3, 0), std::array::from_fn(|i| fixed.a[i] as i32));
    let (block, pre) =
        (Block { context, seed: d.key(), kappa }, Pre { a, j: [fixed.j as u8, fixed.j2 as u8], e, mu });
    let st = || Statement {
        context,
        binding,
        attempt: 5,
        numbers,
        c,
        rotation: turn.clone(),
        toss: seed,
        shifts,
        lambda,
        score,
        link,
    };
    let list = |x: &[i32]| x.iter().map(i32::to_string).collect::<Vec<_>>().join(" ");
    v.text(&name("numbers"), &format!("{} {} {} {} {} {}", n.m0, n.m1, n.b, n.constant, n.slack, tau));
    v.bytes(&name("toss seed"), &seed);
    v.bytes(&name("context"), &context);
    v.bytes(&name("binding"), &binding);
    v.bytes(&name("block seed"), &block.seed);
    v.text(&name("c"), &list(&c.map(|x| x as i32)));
    v.text(&name("kappa"), &list(&kappa));
    v.text(&name("a"), &list(&pre.a));
    v.text(&name("j, j', shifts, radius"), &format!("{:?} {shifts:?} {radius}", pre.j));
    v.bytes(
        &name("E, mu, lambda, link, score"),
        &wire::put_fps(&[&[e][..], &mu, &lambda, &link, &[score]].concat()),
    );
    let split = lab::parts(&st());
    v.digest(
        &name("O1 and O2 digest, two bytes each"),
        &split.concat().iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>(),
    );
    let (w, off) = values::witness(&st(), &split, &kappa, &pre, radius);
    let mut packed = Vec::new();
    Modulus::pack(&w.values[values::at::ROOTS..], &mut packed);
    assert_eq!(off, 0);
    v.bytes(&name("values from g_1 on"), &packed);
    let own = Vec::from_iter((0..256).map(|x| x % 41 - 20));
    let long =
        |h: i64| Vec::from_iter((0..20 * 256).map(|x| ((x + h) * (x + h) % 4_000_037 - 2_000_000) as i32));
    let toward = [4, 0].map(|h| Toward { long: Secret::new(long(h)), joined: Secret::new(Vec::new()) });
    let places = Places { setup: [1; 64], run: sid, prover: 3, block: 0, rank: 1 };
    let leaf = relation::leaves(&places, &own, &block, 5, std::slice::from_ref(&pre))[0];
    let to = [[4, 0], [0, 1]];
    let proof = relation::prove(&st(), &places, &own, &block, &pre, radius, &[9; 48], &[7; 32], &to, &toward)
        .expect("a proof");
    v.bytes(&name("leaf"), &leaf[..48]);
    v.bytes(&name("salt"), &proof.listed[48..80]);
    v.digest(&name("samples digest"), &proof.listed[80..proof.listed.len() - 185]);
    v.bytes(&name("z"), &proof.listed[proof.listed.len() - 185..]);
    v.bytes(&name("context of the tags"), &proof.context);
    for (i, h) in [4, 0].into_iter().enumerate() {
        let digits = Vec::from_iter((0..20).map(|c| 107 * c - 1024));
        let keys =
            Vec::from_iter(long(h).iter().enumerate().map(|(x, t)| digits[x / 256] * own[x % 256] - t));
        let on = On { digits: Secret::new(digits), long: Secret::new(keys), joined: Secret::new(Vec::new()) };
        let read =
            relation::read(st(), places.clone(), 48, &proof.listed, &proof.handed[i]).expect("a proof");
        assert!(read.leaf == leaf && relation::test(&read, h as usize, i, &on) == 0);
        v.bytes(&format!("{front}handed to {h}"), &proof.handed[i]);
    }
    // The proof shows what the rounding leaves of column 0, and the call on dithers gives all columns.
    let public = Public::new(&Label { setup: [1; 64], prover: 3, run: sid, using: Use::Block(0) }, 1, 0, 597);
    let call = Draws::new(&wire::digest("glaze-samples/call-draws", &[&context, &[7; 32]]), &sid);
    let mut out = vec![(name("number of the kept trial"), proof.seen.0.to_string())];
    for (i, [rests, left]) in proof.seen.1.iter().enumerate() {
        let parts = [Part { first: 0, count: rests.len() - 20 }, Part { first: 557 + 20 * i, count: 20 }];
        let all = samples::dithered(&toward[i].long, &public, &parts, &call, "dither", to[i][0]);
        let all = Vec::from_iter(all.iter().map(|&x| reduce(x)));
        assert!((0..left.len()).all(|x| left[x] == <Slot as Modulus>::split(all[x]).1));
        out.push((name(&format!("rests digest toward {}", to[i][0])), digest(rests)));
        out.push((name(&format!("dithered numbers digest toward {}", to[i][0])), digest(&all)));
    }
    // On these bytes the first trials are dropped.
    let later =
        relation::prove(&st(), &places, &own, &block, &pre, radius, &[9; 48], &[18; 32], &to[..1], &toward);
    let (trial, seen) = later.expect("a proof").seen;
    out.push((name("number of the kept trial on the call bytes 12"), trial.to_string()));
    out.push((name("rests digest toward 4 on the call bytes 12"), digest(&seen[0][0])));
    out
}
