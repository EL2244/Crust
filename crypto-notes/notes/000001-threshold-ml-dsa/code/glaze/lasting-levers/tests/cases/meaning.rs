//! What signers send, formed again from the specification on the shares that they hold.
use crate::common::host::Ask;
use crate::common::play::{self, Play, sent};
use glaze::draw::Draw;
use glaze_joined::wire;
use glaze_joined::{rotation, rows, toss};
use glaze_lasting_levers::claims::Lanes;
use glaze_lasting_levers::coordinator::{self, Block, commit_request};
use glaze_lasting_levers::member::Member;
use glaze_lasting_levers::pairs::Pairs;
use glaze_lasting_levers::program::{self, Program};
use glaze_lasting_levers::relation::{self, Numbers, Places, Statement};
use glaze_lasting_levers::{beside, check, strings};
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

/// The digest after a round with no field on the channel.
fn empty(before: &[u8; 64]) -> [u8; 64] {
    moulin_core::hash::hash(moulin_mpc::labels::VIEW, &[before, &[]])
}

/// The lists have the same sums, and no party's list shows a value of its own.
fn padded(sent: &[Vec<Fp>], own: &[Vec<Fp>]) -> bool {
    sum(sent) == sum(own) && sent.iter().flatten().zip(own.iter().flatten()).all(|(a, b)| a != b)
}

#[test]
fn seeds_pads_views_statements_and_labels_follow_the_specification() {
    let mut p = Play::new(5, 2, 3, 2);
    let (g, set, l) = (p.group.clone(), [0, 1, 2, 3, 4], p.layout());
    let pairs = Vec::from_iter(p.hosts.iter().map(|h| Member::of(&g, h.signer.key()).expect("a member")));
    let pairs = Vec::from_iter(pairs.iter().map(|m| Pairs::new(m, &set)));
    // The seed hashes the digest under the echo and all secrets.
    p.upto(1);
    let node = p.messages[2][224..272].to_vec();
    p.upto(2);
    let (digest, secrets) = (p.hosts[0].signer.seen().1, p.messages.iter().map(|m| &m[64..96]));
    let due = wire::digest(
        "glaze-joined/toss",
        &[&g.digest, &g.name, &digest, &secrets.collect::<Vec<_>>().concat()],
    );
    // Squares leave under a pad that names block and digest, in the round of Multiply and after a word.
    let squared = |p: &mut Play, b: usize, from: usize, count: usize, at: usize| {
        for x in 0..5 {
            let (shares, dg, _) = p.hosts[x].signer.seen();
            let mut own = program::squares(&l, b, &shares[1]).to_vec();
            pairs[x].add_zero_p("glaze-levers/square", &[&(b as u32).to_le_bytes(), &dg], &mut own);
            assert!(own == values(&p.messages[x][from..], count)[at..at + own.len()]);
        }
    };
    p.upto(5);
    let (bits, each) = (4 * 32 * l.plan().products.len(), 2 * l.sources());
    (0..2).for_each(|b| squared(&mut p, b, bits, 2 * each, b * each));
    let replies = p.worded(true);
    assert_eq!(p.deliver(&replies), [None; 5]);
    let shares = Vec::from_iter(p.hosts.iter_mut().map(|h| h.signer.seen().0));
    let count = each + 2 * l.openings(0) + 10;
    squared(&mut p, 2, 0, count, 0);
    let spare = Vec::from_iter(shares.iter().map(|s| program::spare_sums(&l, &s[0], &s[1]).to_vec()));
    assert!(padded(
        &Vec::from_iter(p.messages.iter().map(|m| values(m, count)[count - 10..].to_vec())),
        &spare
    ));
    let replies = p.close();
    let opened = values(&replies[0], count)[..each].to_vec();
    assert_eq!(p.deliver(&replies), [None; 5]);
    // Block 2 runs one round behind, and its openings come last, under pads.
    let start =
        |x: usize| Program::start(&l, g.follows.far, 2, &shares[x][0], &shares[x][1], x == 0, opened.clone());
    let (mut programs, mut earlier) = (Vec::from_iter((0..5).map(|x| start(x).expect("a program"))), [0; 64]);
    for r in 0..=l.rounds() {
        let own = Vec::from_iter(programs.iter().map(|x| x.next().expect("a round").to_vec()));
        let before = if r < l.rounds() { 2 * l.openings(r + 1) } else { 0 };
        let sent = |m: &Vec<u8>| values(m, before + l.openings(r))[before..].to_vec();
        assert!(padded(&Vec::from_iter(p.messages.iter().map(sent)), &own));
        programs.iter_mut().for_each(|x| x.take(&sum(&own)));
        earlier = p.hosts[0].signer.seen().1;
        let replies = p.close();
        let next = wire::digest("glaze-levers/fold", &[&empty(&earlier), &replies[0]]);
        assert_eq!(p.deliver(&replies), [None; 5]);
        assert!(next == p.hosts[0].signer.seen().1);
        earlier = next;
    }
    let (record, dg, seeds, parts) =
        (programs.remove(0).record(), earlier, p.hosts[0].signer.seen().2, p.parts());
    assert!(seeds == due);
    // Attempt 1 of block 2 is called on group 1.
    let (sid, cells) = (parts.1.sid, sent(p.ask(Ask::Commit, &[commit_request(&parts.1, 2)])));
    let mut block = Block::new(&g, &parts.1, 2, &cells).expect("cells");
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
        wire::digest("glaze-lasting/content", &[&sid, &seeds, &[2, 0, 0, 0], &numbers, &mu, &bound]);
    let first =
        wire::digest("glaze-lasting/first-view", &[&content, &dg, &[1, 0], &[1, 0], &wire::put_fps(&scores)]);
    let (lanes, lambda) = (Lanes::new(&l, g.follows.far, &record, 5, 1, &first), strings::lambda(&seeds, 5));
    let factors = lambda.map(|x| Fp::reduce(x.to_u64()));
    let link =
        |s: &[Vec<Fp>; 2]| Vec::from_iter((0..4).map(|j| s[0][l.mu(2, j)] + factors[j] * s[0][l.plain(5)]));
    let links = Vec::from_iter(proved.iter().map(|r| values(r, 4)));
    assert!(padded(&links, &Vec::from_iter(shares.iter().map(link))));
    let (count, at) = (Lanes::count(&l), 22);
    let differences = Vec::from_iter(proved.iter().map(|r| values(&r[at..], count)));
    assert!(padded(&differences, &Vec::from_iter(shares.iter().map(|s| lanes.shares(&s[0]).to_vec()))));
    // The messages of Check carry tags on the view, the group and the claims.
    let request = block.weigh_request(&p.hub, &proved).expect("a request");
    let replies = sent(p.ask(Ask::Weigh, std::slice::from_ref(&request)));
    let view = wire::digest("glaze-lasting/second-view", &[&first, &request[12..122], &[], &request[122..]]);
    let total: [Fp; 4] = sum(&links).try_into().expect("four values");
    let claims = lanes.claims(&l, &sum(&spare), &sum(&differences), &factors, &total);
    let context = check::context(&view, 1, &claims, 256 * l.plan().samples).expect("a context");
    let (member, size) = (Member::of(&g, p.hosts[0].signer.key()).expect("a member"), check::BYTES);
    assert!(Pairs::new(&member, &set).handed(2, 12, &context, &replies[2][..size]).is_some());
    let mut own = lanes.shares(&shares[0][0]).to_vec();
    Pairs::new(&member, &set).add_zero_p("glaze-lasting/difference", &[&first], &mut own);
    assert!(own == differences[0]);
    // The proof of party 2 holds on the statement.
    let (n, share) = (&g.follows.numbers, wire::get_fps(&proved[2][..22], 4).expect("a share"));
    let five = wire::put_fps(&[&[scores[2]], &share[..]].concat());
    let bound: [&[u8]; 7] = [&content, &dg, &[2, 0], &[1, 0], &c_tilde, &five, &rows::record(&g.row)];
    let st = || Statement {
        context: toss::context(&sid, 2, 2),
        binding: wire::digest("glaze-samples/statement", &bound),
        attempt: 5,
        numbers: Numbers { m0: n.m0, m1: n.m1, b: n.b, constant: n.constant, slack: n.slack, tau: 60 },
        c: wire::challenge(&g, &c_tilde),
        rotation: rotation::matrix(&seeds, 2, 2),
        toss: seeds,
        shifts: toss::shifts(&seeds, 2, 5),
        lambda,
        score: scores[2],
        link: [share[0], share[1], share[2], share[3]],
    };
    // Its leaf opens the listed node, and slice i goes to the i-th member after it, under a tag on its context.
    let proof = &proved[2][22 + (44 * count).div_ceil(8)..];
    let (listed, handed) = proof.split_at(48 + relation::listed_bytes(&st().numbers));
    let setup = *p.hosts[0].loaded.store().sid();
    for (i, one) in beside::read(handed, 4).expect("frames").into_iter().enumerate() {
        let (places, h) = (Places { setup, run: sid, prover: 2, block: 2, rank: 1 }, (3 + i) % 5);
        let read = relation::read(st(), places, 48, listed, &one[..one.len() - 32]).expect("a proof");
        let root = strings::climb(&st().context, &read.leaf, 1, &strings::shorts(&listed[..48]));
        let mut due = [0u8; 48];
        Draw::new("glaze-samples/node", &[&st().context, &root[..48]]).fill(&mut due);
        let member = Member::of(&g, p.hosts[h].signer.key()).expect("a member");
        assert!(node == due && Pairs::new(&member, &set).handed(2, 13, &read.context, one).is_some());
        assert_eq!(relation::test(&read, h, i, p.hosts[h].loaded.facing(2).1), 0);
    }
    // Off its masks, which read the label, a response is short.
    let responses = sent(p.ask(Ask::Answer, &block.answer_requests(&replies).expect("requests")));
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
    assert!(z.iter().filter(|&&x| (1 << 18..3 << 18).contains(&x)).count() < 90);
}

#[test]
fn the_draws_of_list_read_the_name_of_the_pool() {
    let mut p = Play::on(play::hosts(5, 1, true), 1, 1);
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
