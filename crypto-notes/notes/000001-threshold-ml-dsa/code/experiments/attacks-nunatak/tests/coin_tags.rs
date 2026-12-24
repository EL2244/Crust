//! The tags on hidden coins. A corrupt E2 shows E1 a false point after level 4 of the proof of E1. From the levels
//! of E1 and the pair (u', z1') that the dealer formed on the true coins it takes W = z1' + z2' - u' V, where z2' is
//! its own share on the true coins and V its factor on the coins as shown.
use attacks_nunatak::dealing::{self, Body, Coins, Dealer, Link, elements, label, planes, point};
use attacks_nunatak::group::{Host, ROLES, generated};
use attacks_nunatak::insider::Insider;
use attacks_nunatak::report;
use harness::seed::Seeds;
use mldsa::Stream;
use nunatak::Abort;
use nunatak::adder::{self, Planes, Proof, Side};
use nunatak::engine::{self, Plan, SignerLie};
use nunatak::field::{Field, Gf256};
use nunatak::hash::{self, Sid};
use nunatak::proof::{Coin, Shape};
use rayon::prelude::*;

/// What E2 knows of the proof of E1 after a batch.
struct View {
    sid: Sid,
    shape: Shape,
    v: Vec<u8>,
    coins: Coins,
    shown: Coins,
    with_p: Box<dyn Fn() -> Stream + Sync>,
    w: Gf256,
}

impl View {
    fn value(&self, pair: (Gf256, Gf256), l2: &[u8], levels: &[Vec<u8>]) -> Gf256 {
        let on = |coins| dealing::second_pair(&self.shape, (&self.v, l2), coins, levels, (self.with_p)());
        pair.1.add(on(&self.coins).1).sub(pair.0.mul(on(&self.shown).0))
    }

    /// W for a table u of factors of E1, with masks from a stream of its own. It reads the view of E2 and u alone.
    fn at(&self, u: &[u8], masks: u8) -> Gf256 {
        let stream = || hash::stream(&[masks; 32], &self.sid, b"masks", 0);
        let (mut l2, mut slot) = (Vec::new(), 0);
        for &count in self.shape.products.iter().cycle().take(16 * self.shape.relations()) {
            l2.push((slot..slot + count as usize).fold(0, |sum, s| sum ^ u[s] & self.v[s]));
            slot += count as usize;
        }
        let levels = dealing::levels(&self.shape, u, &self.v, &self.shown, [stream(), (self.with_p)()]);
        let pair = dealing::first_pair(&self.shape, (u, &vec![0; l2.len()]), &self.coins, stream());
        self.value(pair, &l2, &levels)
    }
}

fn batch(e1: &mut Host, e2: &Insider, dealer: &Host, plan: &Plan, lie: bool) -> Result<View, Abort> {
    let (n1, n2) = (engine::read_begin(&e1.begin(plan.clone())?)?.1, [lie as u8; 32]);
    let sid = hash::sid(&engine::request(&e2.public.tr, plan, &n1, &n2));
    let (kb, kc) = (e2.pair[ROLES.b()], e2.pair[ROLES.c()]);
    let request = e1.party.ask(&[n2, engine::request_tag(&kb, &sid, false)].concat())?;
    let message = e1.party.dealt(&dealer.party.deal(ROLES, &request)?)?;
    let (part, first) = dealing::parts(&message);
    let (plain, dealt) = (dealing::unseal(&kb, &sid, part), 35 * 160 + 32 * 192);
    let (mut digests, mut at) = (dealing::digest(&kb, &sid, 0, &plain[..dealt]).to_vec(), dealt);
    for (i, size) in dealing::level_bytes(&dealing::shape(Proof::Dealer, plan)).into_iter().enumerate() {
        digests.extend(dealing::digest(&kb, &sid, i + 1, &plain[at..at + size]));
        at += size;
    }
    let (mut signer, reply) = engine::open_second(&e2.keys(), plan.clone(), &n1, &n2, Vec::new(), &message)?;
    signer.cheat(SignerLie { coin: lie.then_some(4), trusting: true, ..SignerLie::default() });
    let mut link = Link::new(kc, sid, plan, &digests);
    let (mut theirs, mut mine, mut next) = (vec![link.read(true, first)], Vec::new(), Some(reply));
    while let Some(body) = next {
        mine.push(link.read(false, &body));
        let Some(message) = e1.party.exchange(&body)? else { break };
        theirs.push(link.read(true, &message));
        next = signer.exchange(&message)?;
    }
    let all = |bodies: &[Body]| bodies.iter().flat_map(|b| b.halves.clone()).collect::<Vec<Vec<u8>>>();
    let (got, sent, g) = (all(&theirs), all(&mine), signer.prepared()?.rounding.clone());
    let side = |side, r: Planes, from: usize, to: usize| {
        let (got, mut opened) = (planes(&got[from..to]), planes(&sent[from..to]));
        opened.data.iter_mut().zip(&got.data).for_each(|(x, y)| *x ^= y);
        adder::signer_peer(side, true, &r, &opened, &got)
    };
    let (v, l2) = dealing::tables(&[
        side(Side::Nonce, dealing::nonce_indices(&kc, &sid, plan, true), 0, 16),
        side(Side::Commit, dealing::commit_indices(&kc, &sid, &e2.public.a, plan, Some(&g)), 16, 31),
    ]);
    let coins = dealing::hidden(&kb, &sid, true);
    let mut shown = coins.clone();
    shown[4] = Coin::Point(elements(&mine.iter().filter_map(|b| b.coin.clone()).nth(4).unwrap())[0]);
    assert_eq!(point(shown[4]) != point(coins[4]), lie);
    let with_p = Box::new(move || hash::stream(&kc, &sid, &label("proof", true), 0));
    let shape = dealing::shape(Proof::First, plan);
    let mut view = View { sid, shape, v, coins, shown, with_p, w: Gf256::zero() };
    let (pair, levels) = (elements(&plain[at..at + 64]), theirs.into_iter().filter_map(|b| b.level));
    view.w = view.value((pair[0], pair[1]), &l2, &levels.collect::<Vec<Vec<u8>>>());
    Ok(view)
}

/// The judge tests W against the halves of E1. It forms the function at these halves under two sets of masks, and
/// it gives all halves but 200, each of bit 15 of I_A + I_B at one coordinate, which W must then fix. A coordinate
/// has 40 factors, and this half is the factors 31, 34 and 37.
#[test]
fn a_false_point_after_level_four() {
    let seeds = Seeds::Fixed("attacks-nunatak/coins");
    let shares = generated(seeds);
    let (mut e1, e2, dealer) =
        (Host::start(&shares[0], seeds), Insider::new(&shares[1]), Host::start(&shares[2], seeds));
    let plan = Plan { roles: ROLES, fresh: 1, old: Vec::new(), attempts: vec![0] };
    for (coin, lie, as_built) in
        [("true", false, "E1 keeps the batch; W is zero"), ("false", true, "E1 stops with Tag")]
    {
        let before = e1.party.ready(ROLES);
        let outcome = match batch(&mut e1, &e2, &dealer, &plan, lie) {
            Err(why) => format!("E1 stops with {why:?}"),
            Ok(view) if view.w.is_zero() => "E1 keeps the batch; W is zero".into(),
            Ok(view) => {
                let keys = [shares[2].keys()[ROLES.a()], shares[2].keys()[ROLES.b()]];
                let u = Dealer::new(keys, &e2.public.a, view.sid, &plan).signer_view(true).0;
                let equal = [1, 2].iter().filter(|&&masks| view.at(&u, masks) == view.w).count();
                let slots = |c: usize| [31, 34, 37].map(|s| c % 16 * view.shape.slots() + c / 16 * 40 + s);
                let mut known = u.clone();
                (0..200).flat_map(slots).for_each(|s| known[s] = 0);
                let column = |c: usize| {
                    let mut unit = vec![0; u.len()];
                    slots(c).iter().for_each(|&s| unit[s] = 1);
                    view.at(&unit, 3).0.to_vec()
                };
                let columns: Vec<Vec<u64>> = (0..200).into_par_iter().map(column).collect();
                let (bits, rank) = dealing::subset(&columns, &view.w.sub(view.at(&known, 4)).0).unwrap();
                let right = (0..200).filter(|&c| bits[c] == (u[slots(c)[0]] == 1)).count();
                format!(
                    "E1 keeps the batch; W is the function of its halves under {equal} of 2 masks; \
                     given all others, 200 of them have rank {rank} and {right} come out right"
                )
            }
        };
        assert_eq!(e1.party.ready(ROLES) - before, usize::from(outcome.contains("keeps")));
        report(&format!("{coin} point"), &outcome, as_built);
    }
}
