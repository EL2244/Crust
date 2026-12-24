//! One merged block on row 142, through both kinds of proof. All inputs follow from the streams named here.
use glaze::draw::Draw;
use glaze::latent::{self, Toss};
use glaze::params::P;
use glaze_joined::{rotation, rows, toss, wire};
use glaze_lasting::relation::{self, Block, Numbers, PLAIN, Pre, Statement, TOSSED, lab, tossed};
use glaze_proof::Fp;
use harness::vectors::Vectors;

#[test]
fn relation() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/relation.txt");
    let head = "glaze-lasting, section 8: a block of party 3 with attempt 5, on the numbers of row 142.
Rotation and shifts come from the toss seed as in the joined form. Values mod P are packed at 44 bits.
A name with the word digest holds 32 bytes of SHAKE256 on long bytes. The trials take the bytes 07 (32 times).";
    let mut v = Vectors::open(path, head);
    let n = rows::follows(&rows::row(142).expect("a row")).numbers;
    let numbers = Numbers { m0: n.m0, m1: n.m1, b: n.b, constant: n.constant, slack: n.slack, n1: n.n1 };
    let mut d = Draw::new("glaze-lasting/vectors", &[b"relation"]);
    let (mut seed, mut sid, mut binding) = ([0u8; 64], [0u8; 64], [0u8; 64]);
    [&mut seed, &mut sid, &mut binding].into_iter().for_each(|x| d.fill(x));
    let mut c = [0i64; 256];
    while c.iter().filter(|&&x| x != 0).count() < 60 {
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
    let st =
        Statement { context, binding, attempt: 5, numbers, c, rotation: turn, shifts, lambda, score, link };
    let list = |x: &[i32]| x.iter().map(i32::to_string).collect::<Vec<_>>().join(" ");
    v.text("numbers", &format!("{} {} {} {} {} {}", n.m0, n.m1, n.b, n.constant, n.slack, n.n1));
    v.bytes("toss seed", &seed);
    v.bytes("context", &context);
    v.bytes("binding", &binding);
    v.bytes("block seed", &block.seed);
    v.text("c", &list(&c.map(|x| x as i32)));
    v.text("kappa", &list(&kappa));
    v.text("a", &list(&pre.a));
    v.text("j, j', shifts, radius", &format!("{:?} {shifts:?} {radius}", pre.j));
    v.bytes(
        "E, mu, lambda, link, score",
        &wire::put_fps(&[&[e][..], &mu, &lambda, &link, &[score]].concat()),
    );
    let (witness, holds) = lab::witness_of(&st, &block, &pre, radius);
    assert!(holds);
    v.digest("entries digest, with zero for y", &wire::put_fps(&witness));
    let (digest, cap) = relation::commit(&block);
    let leaf = relation::leaves(&PLAIN, &block, 5, std::slice::from_ref(&pre))[0];
    let proof = relation::prove(&st, &block, &cap, &pre, radius, &[7; 32]).expect("a proof");
    assert_eq!(relation::verify(&st, &proof), Some(relation::Opened { block: digest, leaf }));
    v.bytes("leaf", &leaf[..48]);
    v.bytes("plain block", &digest[..48]);
    v.digest("plain cap digest", &cap);
    v.text("plain proof bytes", &proof.len().to_string());
    v.bytes("plain proof, first 96 bytes", &proof[..96]);
    v.digest("plain proof digest", &proof);
    let ((root, cap), gamma) = (tossed::root(&block), tossed::coefficients(&[1; 64], &context));
    let digest = tossed::digest(&block, &root, &gamma);
    let positions = tossed::positions(&sid, 0, &[2; 64], &[3; 64], 3).expect("positions");
    let first = tossed::fix(&st, &block, &cap, &gamma, &pre, radius, &[7; 32]).expect("a first part");
    let (string, parts) = (first.string, first.open(&positions));
    assert_eq!(relation::leaves(&TOSSED, &block, 5, &[pre]), [leaf]);
    let opened = relation::Opened { block: digest, leaf };
    assert_eq!(tossed::verify(&st, &root, &gamma, &positions, &parts), Some((opened, string)));
    v.bytes("tossed root", &root[..48]);
    v.digest("coefficients digest, early seed 01", &wire::put_fps(&gamma.concat()));
    v.bytes("tossed block", &digest[..48]);
    v.text("positions, view 02, two secrets 03", &format!("{positions:?}"));
    v.bytes("string m", &string[..48]);
    v.text("tossed proof bytes", &parts.len().to_string());
    v.digest("first part digest", &parts[..tossed::FIRST]);
    v.digest("tossed proof digest", &parts);
    v.finish();
}
