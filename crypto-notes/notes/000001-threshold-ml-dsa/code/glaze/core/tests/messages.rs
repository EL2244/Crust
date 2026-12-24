//! One party's messages, formed again from the streams and hashes of sections 7 and 9 of the specification: party 6,
//! on the third of five blocks and on its second attempt, so that the names in a hash differ from zero and each other.
#[allow(dead_code)]
mod common;
use glaze::draw::Draw;
use glaze::latent::{self, Toss};
use glaze::params::{P, Q};
use glaze::rotation::Rotation;
use glaze::session::{FP_BYTES, Group, Key, Signer, in_window, open_sums, sum_cells, sum_links};
use glaze::{dealer, fips, nonce, ring, score, steer, tables};
use glaze_proof::relation::LEAF;
use glaze_proof::{Fp, Params, Pre, Statement};
use mldsa::keccak::Xof;

const T: usize = 8;
const ALL: [usize; T] = [0, 1, 2, 3, 4, 5, 6, 7];
const ATTEMPTS: usize = 3;
const ID: [u8; 32] = [0xf5; 32];
const ME: usize = 6;
const BLOCK: usize = 2;
const BLOCKS: usize = 5;

type Replies = Vec<Vec<u8>>;

fn hash(label: &str, parts: &[&[u8]]) -> [u8; 64] {
    let mut out = [0; 64];
    Draw::new(label, parts).fill(&mut out);
    out
}

/// The values of the given width in a packed string.
fn unpack(b: &[u8], bits: usize) -> Vec<u64> {
    let bit = |i: usize| (b[i / 8] >> (i % 8)) as u64 & 1;
    (0..8 * b.len() / bits).map(|i| (0..bits).map(|j| bit(bits * i + j) << j).sum()).collect()
}

fn fps(b: &[u8]) -> Vec<Fp> {
    unpack(b, 8 * FP_BYTES).into_iter().map(Fp::new).collect()
}

fn bytes(values: &[Fp]) -> Vec<u8> {
    values.iter().flat_map(|x| x.to_u64().to_le_bytes()[..FP_BYTES].to_vec()).collect()
}

/// The product of two polynomials of degree 2 modulo Y^3 - 7.
fn times(a: [Fp; 3], b: [Fp; 3]) -> [Fp; 3] {
    let mut out = [Fp::ZERO; 3];
    for (i, j) in (0..9).map(|n| (n / 3, n % 3)) {
        out[(i + j) % 3] += Fp::new(if i + j < 3 { 1 } else { 7 }) * a[i] * b[j];
    }
    out
}

/// The node over a list of digests whose length is a power of two.
fn node(list: &[[u8; 64]]) -> [u8; 64] {
    let (left, right) = list.split_at(list.len() / 2);
    match list {
        [one] => *one,
        _ => Xof::labelled(b"glaze/tree").with(&[node(left), node(right)].concat()).digest64(),
    }
}

/// The siblings of place i, from the leaf up.
fn path(list: &[[u8; 64]], i: usize) -> Vec<u8> {
    let widths = (0..list.len().ilog2()).map(|height| 1usize << height);
    widths.flat_map(|n| node(&list[((i / n) ^ 1) * n..][..n])).collect()
}

/// The fresh bytes of party i at step n.
fn fresh(n: u8, i: usize) -> [u8; 32] {
    [16 * n + i as u8; 32]
}

/// The bytes that a call of the party draws on: the hedge of section 7.
fn hedged(s: &Signer, step: u8, request: &[u8], fresh: &[u8; 32]) -> [u8; 32] {
    let (key, me) = (s.key(), (ME as u16).to_le_bytes());
    Draw::new("glaze/hedge", &[&key.pairs[ME], &key.group, &me, &[step], request, fresh]).key()
}

fn each<E: std::fmt::Debug>(
    s: &mut [Signer],
    f: impl Fn(&mut Signer, usize) -> Result<Vec<u8>, E>,
) -> Replies {
    s.iter_mut().enumerate().map(|(i, s)| f(s, i).expect("served")).collect()
}

fn refs(replies: &Replies, from: usize) -> Vec<&[u8]> {
    replies.iter().map(|r| &r[from..]).collect()
}

#[test]
fn each_message_is_the_specifications() {
    let (g, keys) =
        (0..8).find_map(|s| dealer::deal(T, T, Params::level192(), &[s; 32]).ok()).expect("a key");
    messages(std::sync::Arc::into_inner(g).expect("one owner"), keys);
}

/// On a centred row the toss also reads the steering name, and the view names the challenge.
#[test]
fn each_message_on_a_centred_row_is_the_specifications() {
    let key = (0..8).find_map(|s| common::Listed::deal(&[17], s, 1).ok()).expect("a key").under_reduced();
    let file = Some((common::REDUCED, key.assumed(17, common::REDUCED)));
    messages(key.group(17, file).expect("a group"), key.keys(17));
}

fn messages(mut g: Group, keys: Vec<Key>) {
    *g.parts().per_block = ATTEMPTS;
    let g = std::sync::Arc::new(g);
    let mut dealt = common::deal_coins(&[3; 32], &g, BLOCKS * ATTEMPTS);
    common::into_window(&mut dealt);
    let mut s: Vec<Signer> = keys.into_iter().map(|k| Signer::new(g.clone(), k)).collect();
    s.iter_mut().enumerate().for_each(|(i, x)| x.take_coins(dealt.coins(ID, &ALL, i)));
    let names: Vec<[u8; 2]> = (0..T as u16).map(u16::to_le_bytes).collect();
    let (me, block) = (names[ME], (BLOCK as u16).to_le_bytes());

    // The pool. Its stream gives the values of each attempt, the blocks' seeds, the salts and the two secrets.
    let numbers = [T].into_iter().chain(0..T).chain([BLOCKS]);
    let start: Vec<u8> = ID.into_iter().chain(numbers.flat_map(|x| (x as u16).to_le_bytes())).collect();
    let first = each(&mut s, |x, i| x.pool_start(&start, &fresh(0, i)));
    let secrets = each(&mut s, |x, _| x.pool_echo(&first.concat()));
    let shares = each(&mut s, |x, _| x.pool_toss(&secrets.concat()));
    let links = sum_links(BLOCKS * ATTEMPTS, &refs(&shares, 0)).expect("sums");
    let checks = each(&mut s, |x, _| x.pool_link(&links));
    let commits = each(&mut s, |x, i| x.pool_check(&checks.concat(), &fresh(1, i)));
    let openings = each(&mut s, |x, _| x.pool_settle(&commits.concat()));
    s.iter_mut().for_each(|x| x.pool_ready(&openings.concat()).expect("ready"));
    let mut d = Draw::new("glaze/pool", &[&hedged(&s[ME], 1, &start, &fresh(0, ME)), &ID, &me]);
    let fixed: Vec<_> = (0..BLOCKS * ATTEMPTS).map(|_| latent::fix(&mut d)).collect();
    let block_seeds = [(); BLOCKS].map(|()| d.key());
    let mut salts = vec![vec![0; g.proof().salt_bytes]; BLOCKS * ATTEMPTS];
    salts.iter_mut().for_each(|x| d.fill(x));
    assert!(secrets[ME] == d.key() && checks[ME] == d.key(), "the secrets");
    assert!(first[ME][64..128] == hash("glaze/toss-commit", &[&ID, &me, &secrets[ME]]));
    assert!(first[ME][128..] == hash("glaze/check-toss-commit", &[&ID, &me, &checks[ME]]));
    let (share, salt) = openings[ME].split_at(3 * FP_BYTES);
    let seed = hedged(&s[ME], 2, &checks.concat(), &fresh(1, ME));
    assert!(salt == Draw::new("glaze/check-salt", &[&seed, &ID, &me]).key(), "the salt of the check");
    assert!(commits[ME] == hash("glaze/check-commit", &[&ID, &me, share, salt]));
    let members = (0..T).flat_map(|i| [&names[i][..], &first[i][..64], &first[i][64..128], &secrets[i]]);
    let name = g.name();
    let first_parts = [&g.public().tr[..]].into_iter().chain(name.iter().map(|n| &n[..])).chain([&ID[..]]);
    let toss = hash("glaze/toss", &first_parts.chain(members).collect::<Vec<_>>());

    // The root lies over the blocks' commitments and then the leaves, which the calls of glaze-proof give.
    let (own, kappa) = (&dealt.shares[ME], std::array::from_fn(|t| s[ME].key().tested.kappa[t] as i32));
    let contexts: Vec<_> = (0..BLOCKS as u16).map(|b| [&ID[..], &me, &b.to_le_bytes()].concat()).collect();
    let commit = |b: usize| glaze_proof::block_commit(g.proof(), &contexts[b], &block_seeds[b], &kappa);
    let leaf = |n: usize| {
        let (f, b) = (&fixed[n], n / ATTEMPTS);
        let a = std::array::from_fn(|t| f.a[t] as i32);
        let pre = Pre { a, kappa, index: f.j as u8, index_top: f.j2 as u8, e: own[n].e, mu: own[n].mu };
        glaze_proof::leaf(g.proof(), &contexts[b], &block_seeds[b], &pre).expect("a fit")
    };
    let digest = |n: usize| {
        glaze_proof::leaf_digest(
            g.proof(),
            &contexts[n / ATTEMPTS],
            (n % ATTEMPTS) as u64,
            &leaf(n),
            &salts[n],
        )
    };
    let mut listed_under: Vec<_> = (0..BLOCKS).map(|b| commit(b).expect("a fit")).collect();
    listed_under.extend((0..BLOCKS * ATTEMPTS).map(digest));
    listed_under.resize(listed_under.len().next_power_of_two(), [0; 64]);
    assert!(first[ME][..64] == node(&listed_under), "the root");

    // The shares of the links and of their check.
    let mut d = Draw::new("glaze/link", &[&toss]);
    let lambda: [Fp; 4] = std::array::from_fn(|_| Fp::new(d.below(P)));
    let link = |n: usize| [0, 1, 2, 3].map(|j| own[n].mu[j] + lambda[j] * own[n].e);
    let all_links: Vec<Fp> = (0..BLOCKS * ATTEMPTS).flat_map(link).collect();
    assert!(shares[ME] == bytes(&all_links), "the shares of the links");
    let members = (0..T).flat_map(|i| [&names[i][..], &first[i][128..], &checks[i]]);
    let check = hash("glaze/check", &[&ID[..], &toss].into_iter().chain(members).collect::<Vec<_>>());
    let three = |d: &mut Draw| [(); 3].map(|()| Fp::new(d.below(P)));
    let (mut sum, mut d) = ([Fp::ZERO; 3], Draw::new("glaze/check-coefficients", &[&check]));
    for (x, l) in fps(&links).into_iter().enumerate() {
        let (coin, j) = (&own[x / 4], x % 4);
        let term = [0, 1, 2].map(|y| coin.macs[j + 1][y] + lambda[j] * coin.macs[0][y] - l * coin.key[y]);
        let part = times(three(&mut d), term);
        sum = [0, 1, 2].map(|y| sum[y] + part[y]);
    }
    let seen = hash("glaze/check-view", &[&toss, &check, &links]);
    for other in (0..T).filter(|&l| l != ME) {
        let pair = [&s[ME].key().pairs[other][..], &ID, &seen, &names[other.min(ME)], &names[other.max(ME)]];
        let pad = three(&mut Draw::new("glaze/check-pad", &pair));
        sum = [0, 1, 2].map(|y| if ME < other { sum[y] + pad[y] } else { sum[y] - pad[y] });
    }
    assert!(share == bytes(&sum), "the share of the check");

    // Commit and Reveal. The toss gives a rotation and two shifts for the party and the attempt.
    let head = [&ID[..], &block].concat();
    let committed = each(&mut s, |x, i| x.commit(&head, &fresh(2, i)));
    let sums = sum_cells(&g, &refs(&committed, 64)).expect("sums");
    let cms: Vec<u8> = committed.iter().flat_map(|c| c[..64].to_vec()).collect();
    let reveal = [&head[..], &1u32.to_le_bytes(), b"m", &cms, &sums].concat();
    let pads = each(&mut s, |x, _| x.reveal(&reveal, b"m"));
    let mut d = Draw::new("glaze/commit", &[&hedged(&s[ME], 3, &head, &fresh(2, ME)), &ID, &me, &block]);
    assert!(pads[ME] == d.key(), "the seed of the pad");
    assert!(committed[ME][..64] == hash("glaze/pad-commit", &[&ID, &me, &block, &pads[ME]]));
    let number = |k: usize| BLOCK * ATTEMPTS + k;
    let shifts = |k: usize| {
        let parts = [(ME as u64).to_le_bytes(), (number(k) as u64).to_le_bytes()];
        let mut d = Draw::new("glaze/toss-out", &[&toss, &parts[0], &parts[1]]);
        Toss { shift: d.below(32) as usize, shift2: d.below(32) as usize }
    };
    let sent_cells = unpack(&committed[ME][64..], g.row().cell_bits as usize);
    let mut drawn = Vec::new();
    for k in 0..ATTEMPTS {
        let rotation = Rotation::expand(&toss, ME, number(k));
        let latent = latent::draw(&mut d, &fixed[number(k)], &shifts(k), &rotation);
        let y = nonce::build(&mut d, g.samplers(), g.public(), &s[ME].key().tested, &latent.g[..256]);
        let mut pad = Draw::new("glaze/cell-pad", &[&ID, &me, &block, &pads[ME], &(k as u64).to_le_bytes()]);
        for (x, &cell) in y.cells.as_flattened().iter().enumerate() {
            let mut b = [0; 2];
            pad.fill(&mut b);
            let padded = (cell as u64 + u16::from_le_bytes(b) as u64) % (1 << g.row().cell_bits);
            assert_eq!(sent_cells[k * 1536 + x], padded, "cell {x} of attempt {k}");
        }
        drawn.push((latent, y, rotation));
    }

    // Score, on the pick that the opened sums give.
    let scoring = [head.clone(), pads.concat()].concat();
    let scores = each(&mut s, |x, i| x.score(&scoring, &fresh(3, i)));
    let seeds: Vec<[u8; 32]> = pads.iter().map(|p| p[..].try_into().expect("32 bytes")).collect();
    let opened = open_sums(&g, &ID, &ALL, BLOCK, &sums, &seeds).expect("sums");
    let mu = fips::mu(g.public(), b"m");
    let picks: Vec<_> =
        opened.iter().map(|x| steer::steer(g.steering(), &mu, x, T).expect("a pick")).collect();
    let mut d = Draw::new("glaze/score", &[&hedged(&s[ME], 4, &scoring, &fresh(3, ME)), &ID, &me, &block]);
    for k in 0..ATTEMPTS {
        let (kc, _) = score::pad(&s[ME].key().tested.kappa, &picks[k].c, g.derived().b).expect("a fit");
        let units = score::dithered(&mut d, score::padded(g.derived(), &kc, g.derived().b, &drawn[k].0));
        assert!(fps(&scores[ME])[k] == dealt.shares[ME][number(k)].e + Fp::from_i64(units), "score {k}");
    }

    // Prove: the content, the salt, the block's commitment and the statement.
    let sent = |k: usize| scores.iter().map(|x| fps(x)[k]).collect::<Vec<_>>();
    let k = 1;
    assert!(in_window(&g, &sent(k)), "a pass");
    let listed: Vec<u8> = scores.iter().flat_map(|x| x[k * FP_BYTES..(k + 1) * FP_BYTES].to_vec()).collect();
    let request = [&head[..], &(k as u16).to_le_bytes(), &listed].concat();
    let proofs = each(&mut s, |x, _| x.prove(&request));
    let parts = [&ID[..], &toss, &block].into_iter().chain(names.iter().map(|n| &n[..])).chain([&mu[..]]);
    let content = hash("glaze/content", &parts.chain(cms.chunks(64)).chain([&sums[..]]).collect::<Vec<_>>());
    let (view, rest) = proofs[ME].split_at(72);
    let (values, rest) = rest.split_at(FP_BYTES * (4 + LEAF));
    let (salt, rest) = rest.split_at(g.proof().salt_bytes);
    let depth = listed_under.len().ilog2() as usize;
    let (leaf_path, rest) = rest.split_at(64 * depth);
    let (commitment, rest) = rest.split_at(64);
    let (block_path, rest) = rest.split_at(64 * depth);
    let (length, proof) = rest.split_at(4);
    let named = hash("glaze/pick-view", &[&content, &picks[k].c_tilde[..48]]);
    assert!(view[..64] == if g.row().centred() { named } else { content }, "the content");
    assert!(
        view[64..] == [&(k as u16).to_le_bytes()[..], &bytes(&[sent(k)[ME]])].concat(),
        "place and score"
    );
    assert!(values == [bytes(&link(number(k))), bytes(&leaf(number(k)))].concat(), "link and leaf");
    assert!(salt == salts[number(k)], "the salt of the leaf");
    assert!(leaf_path == path(&listed_under, BLOCKS + number(k)), "the path of the leaf");
    assert!(block_path == path(&listed_under, BLOCK), "the path of the block");
    assert!(length == (proof.len() as u32).to_le_bytes(), "the length of the proof");
    let context = &contexts[BLOCK];
    let seed = hedged(&s[ME], 5, &request[..36], &[0; 32]);
    let from =
        Draw::new("glaze-proof/nonce", &[context, &(number(k) as u64).to_le_bytes(), &seed]).u64() >> 1;
    let near = |w: &[u8]| u64::from_le_bytes(w.try_into().expect("8 bytes")).wrapping_sub(from) < 1 << 24;
    assert!(proof.windows(8).any(near), "the start of the proof of work");
    let made = listed_under[BLOCK];
    assert!(commitment == made, "the block's commitment");
    let values = fps(values);
    let statement = Statement {
        party: &me,
        content: &content,
        attempt: number(k) as u64,
        challenge: &picks[k].c.map(|x| x as i8),
        rotation: &drawn[k].2.rounded(),
        shifts: [shifts(k).shift as u8, shifts(k).shift2 as u8],
        low: &tables::LOW,
        high: &tables::HIGH,
        link_challenge: lambda,
        sent: sent(k)[ME],
        links: std::array::from_fn(|j| values[j]),
        b_scaled: g.derived().b as u64,
        half_b2: Fp::from_i64(g.derived().half_b2_units),
        multiplier: g.derived().m0 as u64,
        block_context: context,
        block: &made,
        opened: &values[4..],
    };
    assert_eq!(glaze_proof::verify(g.proof(), &statement, proof), Ok(()));

    // Answer: y + c share under masks that are keyed on the content and the attempt.
    let others = proofs.iter().enumerate().filter(|&(l, _)| l != ME);
    let replies = others.flat_map(|(_, p)| [&(p.len() as u32).to_le_bytes()[..], p].concat());
    let response = s[ME].answer(&head.iter().copied().chain(replies).collect::<Vec<_>>()).expect("served");
    let key = s[ME].key();
    let mut z: Vec<i128> = (0..5)
        .flat_map(|j| {
            let cs = ring::mul_sparse(&picks[k].c, &key.share[j]);
            (0..256).map(|i| (drawn[k].1.y[j][i] + cs[i]) as i128).collect::<Vec<_>>()
        })
        .collect();
    for other in (0..T).filter(|&l| l != ME) {
        let mut d =
            Draw::new("glaze/mask", &[&key.pairs[other], &content, &(number(k) as u64).to_le_bytes()]);
        for x in z.iter_mut() {
            let mut b = [0; 16];
            d.fill(&mut b[..10]);
            *x += if other > ME { 1 } else { -1 } * i128::from_le_bytes(b);
        }
    }
    let z: Vec<u64> = z.into_iter().map(|x| x.rem_euclid(Q as i128) as u64).collect();
    assert!(unpack(&response, 23) == z, "the response");

    // So the caller's bytes, the pair keys and the own key give the nonce, and with the response c times the share.
    // The other parties hold all but the own key, and without it they miss already the seed of the pad.
    let guesses = key.pairs.iter().enumerate().filter(|&(j, _)| j != ME).map(|(_, k)| &k[..]);
    for own in guesses.chain([&[0u8; 32][..], &[]]) {
        let seed = Draw::new("glaze/hedge", &[own, &key.group, &me, &[3], &head, &fresh(2, ME)]).key();
        assert!(pads[ME] != Draw::new("glaze/commit", &[&seed, &ID, &me, &block]).key());
    }
    assert!(pads[ME] != Draw::new("glaze/commit", &[&fresh(2, ME), &ID, &me, &block]).key(), "with no hedge");
}
