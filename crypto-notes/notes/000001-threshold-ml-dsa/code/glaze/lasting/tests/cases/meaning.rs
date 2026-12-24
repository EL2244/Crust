//! What signers send, formed again from the specification on the shares that they hold.
use crate::both;
use crate::common::host::Ask;
use crate::common::play::{self, Play, sent};
use glaze::draw::Draw;
use glaze::latent;
use glaze_joined::form::Form as Kind;
use glaze_joined::wire;
use glaze_joined::{rotation, rows, toss};
use glaze_lasting::claims::Lanes;
use glaze_lasting::coordinator::{self, Block, commit_request};
use glaze_lasting::layout::Layout;
use glaze_lasting::member::Member;
use glaze_lasting::pairs::Pairs;
use glaze_lasting::program::Program;
use glaze_lasting::relation::{self, Numbers, Statement};
use glaze_lasting::{check, strings};
use moulin_core::field::Fp;

/// The prime of responses.
const PRIME: u128 = (1 << 20) - 3;

fn values(bytes: &[u8], count: usize) -> Vec<Fp> {
    let read = wire::get_fps(&bytes[..(44 * count).div_ceil(8)], count).expect("values");
    read.iter().map(|x| Fp::reduce(x.to_u64())).collect()
}

fn sum(lists: &[Vec<Fp>]) -> Vec<Fp> {
    (0..lists[0].len()).map(|x| lists.iter().fold(Fp::ZERO, |s, v| s + v[x])).collect()
}

/// The lists have the same sums, and no party's list shows a value of its own.
fn padded(sent: &[Vec<Fp>], own: &[Vec<Fp>]) -> bool {
    sum(sent) == sum(own) && sent.iter().flatten().zip(own.iter().flatten()).all(|(a, b)| a != b)
}

#[test]
fn seeds_pads_views_statements_and_labels_follow_the_specification() {
    both(|kind| {
        let mut p = Play::new(kind, 5, 2, 2, 2);
        let (g, set, t) = (p.group.clone(), [0, 1, 2, 3, 4], kind.tossed() as usize);
        let l = Layout::new(2, 2, 2, g.row.core.chain, g.row.comb, true).expect("a layout");
        // The seeds hash the digest under the echo and all secrets.
        p.upto(1);
        let (mut due, root) = ([[0; 64]; 2], strings::shorts(&p.messages[2][304..352])[0]);
        for round in [2, 4].into_iter().take(1 + t) {
            p.upto(round);
            let (digest, secrets) = (p.hosts[0].signer.seen().1, p.messages.iter().map(|m| &m[64..96]));
            let (early, secrets) = (round == 2 && t == 1, secrets.collect::<Vec<_>>().concat());
            let label = if early { "glaze-tossed/early" } else { "glaze-joined/toss" };
            due[early as usize] = wire::digest(label, &[&g.digest, &g.name, &digest, &secrets]);
        }
        // Each opening leaves under a pad.
        p.upto(6);
        let replies = p.close();
        let opened = values(&replies[0], 4 * l.sources());
        assert_eq!(p.deliver(&replies), [None; 5]);
        let shares = Vec::from_iter(p.hosts.iter_mut().map(|h| h.signer.seen().0));
        let start = |x: usize| {
            Program::start(&l, g.follows.far, &shares[x][0], &shares[x][1], x == 0, opened.clone())
        };
        let mut programs = Vec::from_iter((0..5).map(|x| start(x).expect("a program")));
        for r in 0..=l.rounds() {
            let own = Vec::from_iter(programs.iter_mut().map(|x| x.next().expect("a round").to_vec()));
            assert!(padded(&Vec::from_iter(p.messages.iter().map(|m| values(m, l.openings(r)))), &own));
            programs.iter_mut().for_each(|x| x.take(&sum(&own)));
            p.upto(8 + r);
        }
        let (record, (_, dg, seeds), parts) =
            (programs.remove(0).record(), p.hosts[0].signer.seen(), p.parts());
        assert!(seeds == due);
        // Attempt 1 of block 1 is called on group 1.
        let (sid, cells) = (parts.1.sid, sent(p.ask(Ask::Commit, &[commit_request(&parts.1, 1)])));
        let mut block = Block::new(&g, &parts.1, 1, &cells).expect("cells");
        // The nonce of party 0, by the steps of J7 on the plain sampler.
        let (context, seed, key) =
            (toss::context(&sid, 0, 1), p.hosts[0].signer.block_view(1).0, p.hosts[0].signer.key());
        let hedged = key.hedge(2, &[&context[..], &commit_request(&parts.1, 1)].concat(), &[7; 32]);
        let mut d = Draw::new("glaze-joined/commit", &[&context, &hedged[..32]]);
        let (_, turn) = (d.key(), rotation::expand(&seeds[0], 0, 1));
        let mut nonce = |a| {
            let [shift, shift2] = toss::shifts(&seeds[0], 0, a).map(|x| x as usize);
            let fixed = glaze_joined::blocks::fixed(&context, &seed, a);
            let drawn = latent::draw(&mut d, &fixed, &latent::Toss { shift, shift2 }, &turn);
            glaze::nonce::build(&mut d, &g.samplers, &g.public, &key.tested, &drawn.g[..256]).y.clone()
        };
        let (y, whole, scale) = ([nonce(2), nonce(3)], key.share.clone(), key.scale);
        let bound: [u8; 64] = block.reveal_request()[12..].try_into().expect("a digest");
        p.approve(b"m");
        assert!(block.take_seeds(b"m", &sent(p.ask(Ask::Reveal, &[block.reveal_request()]))));
        let request = block.score_request((0..2).map(|k| block.steer(k)).collect());
        let c_tilde = request[12 + wire::hash_bytes(&g)..].to_vec();
        let replies = sent(p.ask(Ask::Score, &[request]));
        let scores = Vec::from_iter(replies.iter().map(|r| wire::get_fps(r, 2).expect("scores")[1]));
        assert!(block.take_scores(&replies));
        let proved = sent(p.ask(Ask::Prove, &[block.prove_request(1, 1)]));
        let (numbers, mu) = (set.map(|i| [i as u8, 0]).concat(), glaze::fips::mu(&g.public, b"m"));
        let content =
            wire::digest("glaze-lasting/content", &[&sid, &seeds[0], &[1, 0, 0, 0], &numbers, &mu, &bound]);
        let first = wire::digest(
            "glaze-lasting/first-view",
            &[&content, &dg, &[1, 0], &[1, 0], &wire::put_fps(&scores)],
        );
        let (lanes, lambda) =
            (Lanes::new(&l, g.follows.far, &record, 3, 1, &first), strings::lambda(&seeds[0], 3));
        let factors = lambda.map(|x| Fp::reduce(x.to_u64()));
        let link = |s: &[Vec<Fp>; 2]| {
            Vec::from_iter((0..4).map(|j| s[0][l.mu(1, j)] + factors[j] * s[0][l.plain(3)]))
        };
        let links = Vec::from_iter(proved.iter().map(|r| values(r, 4)));
        assert!(padded(&links, &Vec::from_iter(shares.iter().map(link))));
        let (count, at) = (Lanes::count(&l), 22 + 48 * t);
        let differences = Vec::from_iter(proved.iter().map(|r| values(&r[at..], count)));
        assert!(padded(&differences, &Vec::from_iter(shares.iter().map(|s| lanes.shares(&s[0]).to_vec()))));
        // The messages of Check carry tags on the view, the group and the claims.
        let request = block.weigh_request(&p.hub, &proved).expect("a request");
        let (end, mut replies) = (122 + 240 * t, sent(p.ask(Ask::Weigh, std::slice::from_ref(&request))));
        let view = [&first[..], &request[12..122], &request[122..end], &request[end..]];
        let (view, secrets) =
            (wire::digest("glaze-lasting/second-view", &view), replies.iter().map(|r| &r[..32]));
        let (secrets, mut vw) = (secrets.collect::<Vec<_>>().concat(), view);
        if kind.tossed() {
            vw = wire::digest("glaze-lasting/tossed-lanes", &[&sid, &[1, 0, 0, 0], &view, &secrets]);
            replies = sent(p.ask(Ask::Open, &[block.open_request(&replies).expect("a request")]));
        }
        let total: [Fp; 4] = sum(&links).try_into().expect("four values");
        let claims = lanes.claims(&l, &record, &sum(&differences), &factors, &total);
        let context = check::context(&vw, 1, &claims, l.plan(5).opened.len()).expect("a context");
        let (member, size) =
            (Member::of(&g, p.hosts[0].signer.key()).expect("a member"), check::bytes(5 - 2 * t));
        assert!(Pairs::new(&member, &set).handed(2, 12, &context, &replies[2][..size]).is_some());
        let mut own = lanes.shares(&shares[0][0]).to_vec();
        Pairs::new(&member, &set).add_zero_p("glaze-lasting/difference", &[&first], &mut own);
        assert!(own == differences[0]);
        // The proof of party 2 holds on the statement.
        let (n, share) = (&g.follows.numbers, wire::get_fps(&proved[2][..22], 4).expect("a share"));
        let five = wire::put_fps(&[&[scores[2]], &share[..]].concat());
        let bound: [&[u8]; 7] = [&content, &dg, &[2, 0], &[1, 0], &c_tilde, &five, &rows::record(&g.row)];
        let st = Statement {
            context: toss::context(&sid, 2, 1),
            binding: wire::digest("glaze-lasting/statement", &bound),
            attempt: 3,
            numbers: Numbers { m0: n.m0, m1: n.m1, b: n.b, constant: n.constant, slack: n.slack, n1: n.n1 },
            c: wire::challenge(&g, &c_tilde),
            rotation: rotation::matrix(&seeds[0], 2, 1),
            shifts: toss::shifts(&seeds[0], 2, 3),
            lambda,
            score: scores[2],
            link: share.try_into().expect("four values"),
        };
        if kind.tossed() {
            let (gamma, proof) =
                (relation::tossed::coefficients(&seeds[1], &st.context), &replies[2][4 * size + 48..]);
            let positions = relation::tossed::positions(&sid, 1, &view, &secrets, 2).expect("positions");
            let got = relation::tossed::verify(&st, &root, &gamma, &positions, proof);
            assert!(got.is_some_and(|got| got.1[..48] == proved[2][22..70]));
        } else {
            assert!(relation::verify(&st, &proved[2][22 + (44 * count).div_ceil(8) + 48..]).is_some());
        }
        // Off its masks, which read the label, a response is y + c share / scale.
        let responses = sent(p.ask(Ask::Answer, &block.answer_requests(&p.hub, &replies).expect("requests")));
        let label = wire::digest("glaze-lasting/label", &[&view]);
        let mut z = Vec::from_iter(
            wire::unpack_bits(&responses[0], 20, 1792).expect("a response").into_iter().map(u128::from),
        );
        for other in 1..5 {
            let mut d = Draw::new("glaze-joined/mask", &[&p.hosts[0].signer.key().pairs[other], &label]);
            for x in z.iter_mut() {
                let mut word = [0u8; 16];
                d.fill(&mut word[..10]);
                *x = (*x + PRIME - u128::from_le_bytes(word) % PRIME) % PRIME;
            }
        }
        let moved = Vec::from_iter((0..7).flat_map(|j| glaze::ring::mul_sparse(&st.c, &whole[j])));
        let off =
            |x: usize| (z[x] as i64 - y[1][x / 256][x % 256]) as i128 * scale as i128 - moved[x] as i128;
        assert!((0..1792).all(|x| off(x) % PRIME as i128 == 0));
    });
}

#[test]
fn the_draws_of_list_read_the_name_of_the_pool() {
    let mut p = Play::on(play::hosts(Kind::PLAIN, 5, 1, true), 1, 1);
    let (request, task, mut secrets) = (p.request.clone(), coordinator::Pool::new(&p.request).1, Vec::new());
    for others in [1, 2] {
        let fresh = |x| [if x == 0 { 9 } else { others }; 64];
        p.messages = sent(p.each(|x, h| Ok(h.signer.start(&h.loaded, &request, &task, 7, &fresh(x))?)));
        (p.hub, p.round) = (coordinator::Pool::new(&request).0, 0);
        p.upto(2);
        secrets.push(p.messages[0][..96].to_vec());
    }
    assert!(secrets[0][..64] != secrets[1][..64] && secrets[0][64..] != secrets[1][64..]);
}
