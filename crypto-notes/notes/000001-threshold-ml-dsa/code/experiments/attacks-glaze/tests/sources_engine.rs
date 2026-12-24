//! A second start on the same 64 bytes, on the lattice engine at 8 of 8 (security/randomness-joint-test.md, the rows
//! on the engine and on the pool). The key is dealt, and blocks and coins are those of the specification. One session
//! is recorded, and each play starts some of its parties again.
use attacks_glaze::plain::{World, digest, fp, lambda, load, release, start};
use attacks_glaze::report;
use attacks_glaze::sources::{Desk, Round, Step2, Values, read, secret, values};
use attacks_glaze::sources_uses::{APPROVED, Between, two_uses, yes};
use glaze::link;
use glaze::session::{Coin, Coins, Signer, group_digest};
use glaze_proof::Fp;
use harness::seed::Seeds;
use moulin_mpc::engine::Lattice;

const HIT: usize = 2;
const GOOD: usize = 5;
const BLOCKS: usize = 3;

struct Recorded {
    w: World,
    desk: Desk,
    rounds: Vec<Round>,
    id: [u8; 32],
    /// The coins by place. A move reads those of corrupt places.
    shares: Vec<Vec<Coin>>,
    /// What each place sends on a false sum, after a start on its old bytes.
    again: Vec<Step2>,
}

impl Recorded {
    fn new() -> Recorded {
        let w = World::dealt(8, Seeds::Fixed("attacks-glaze/sources"));
        let (desk, bytes) =
            (Desk::new(&w, BLOCKS), Vec::from_iter((0..8).map(|i| w.seeds.get("engine", i, 0))));
        let mut session = desk.session::<Lattice>(&Vec::from_iter(&w.stores), &bytes).unwrap();
        let shares = session.coins.iter_mut().map(read).collect();
        let again = std::thread::scope(|s| {
            let one = |i: usize| desk.again(&session.rounds, i, &w.stores[i], &bytes[i]).unwrap();
            let runs = Vec::from_iter((0..8).map(|i| s.spawn(move || one(i))));
            runs.into_iter().map(|run| run.join().unwrap()).collect()
        });
        Recorded { w, desk, rounds: session.rounds, id: session.id, shares, again }
    }

    fn bytes(&self, place: usize, draw: u64) -> [u8; 64] {
        self.w.seeds.get("engine", place, draw)
    }

    /// The coins that a place holds from the recorded session.
    fn coins(&self, place: usize) -> Coins {
        let (g, own) = (&self.w.group, attacks_glaze::honest::copy_coins(&self.shares[place]));
        let far = glaze::comb::far(g.derived().level, g.derived().window);
        Coins::new(self.id, self.w.set.clone(), place, group_digest(g), g.row().chain, far, None, own)
    }

    /// The summed secret of the places that start again. Their pads cancel among them, and those toward the other
    /// places are taken off where a corrupt store holds the pair key.
    fn secret(&self, again: &[usize], corrupt: &[usize]) -> Option<Vec<i64>> {
        let key = |i: usize, j: usize| match (corrupt.contains(&i), corrupt.contains(&j)) {
            (true, _) => Some((j, self.w.stores[i].pairs[j])),
            (_, true) => Some((j, self.w.stores[j].pairs[i])),
            _ => None,
        };
        let pairs = |i| Vec::from_iter((0..8).filter(|j| !again.contains(j)).filter_map(|j| key(i, j)));
        let on_false = again.iter().map(|&i| self.desk.key_step(&self.again[i], i, &pairs(i)));
        let on_true =
            again.iter().map(|&i| self.desk.key_step(&Step2::recorded(&self.rounds, i), i, &pairs(i)));
        secret(&Vec::from_iter(on_false), &Vec::from_iter(on_true))
    }

    /// The values that the secrets of two parts of the set open.
    fn opened(&self, parts: [&[usize]; 2], corrupt: &[usize]) -> Option<Vec<Values>> {
        let (a, b) = (self.secret(parts[0], corrupt)?, self.secret(parts[1], corrupt)?);
        Some(self.desk.opened(&self.rounds, &Vec::from_iter(a.iter().zip(b).map(|(a, b)| a + b))))
    }

    /// The judge: how many attempts have these values.
    fn right(&self, found: &[Values]) -> String {
        let count = found.iter().zip(values(&self.shares)).filter(|(a, b)| *a == b).count();
        format!("E, mu and the MAC key of {count} of {} attempts", found.len())
    }

    /// A pool on the recorded coins, in which a cheater moves each E of the list to the middle of the window, and its
    /// MAC by the key that it believes. It gives the count of attempts in the window.
    fn false_links(&self, believed: &[Values]) -> String {
        let (w, g) = (&self.w, &self.w.group);
        let middle = Fp::from_i64(g.derived().level + g.derived().window / 2);
        let one = |i: usize| {
            let (mut s, mut coins) = (Signer::new(g.clone(), load(g, &w.stores[i])), self.coins(i));
            for (coin, (e, _, key)) in coins.shares_mut().iter_mut().zip(believed).filter(|_| i == 0) {
                coin.e += middle - *e;
                coin.macs[0] = link::add(coin.macs[0], link::scale(*key, middle - *e));
            }
            s.take_coins(coins);
            s
        };
        let mut s = Vec::from_iter((0..8).map(one));
        if let Err(refusal) = w.pool(&mut s, &self.id, BLOCKS, |_| 0) {
            return format!("the check refuses with {refusal:?}");
        }
        let (mut passes, mut released) = (0, 0);
        for b in 0..BLOCKS {
            let block = w.scored(&mut s, &self.id, b, APPROVED, |_| 0, |_| 0).unwrap();
            passes += (0..g.per_block()).filter(|&k| w.call(&block, k).is_some()).count();
            let called = w.first_call(&block).filter(|_| released == 0);
            released += usize::from(called.is_some_and(|x| release(&mut s, &x.2).is_ok()));
        }
        format!(
            "the check passes, {passes} of 36 attempts in the window, the first is released {}",
            yes(released > 0)
        )
    }

    /// The coordinator alone. The honest group runs the pool to its end. Then hit starts the engine again on the
    /// recorded replies, and a new signer takes the coins, since the first one refuses its last id. It draws new bytes
    /// at Pool1, and gets a list that the coordinator makes up.
    fn second_toss(&self, draw: u64) -> String {
        let (w, g) = (&self.w, &self.w.group);
        let signer = |i: usize, coins| {
            let mut s = Signer::new(g.clone(), load(g, &w.stores[i]));
            s.take_coins(coins);
            s
        };
        let mut all = Vec::from_iter((0..8).map(|i| signer(i, self.coins(i))));
        let pool = w.pool(&mut all, &self.id, BLOCKS, |_| 0).unwrap();
        let coins =
            match self.desk.replay::<Lattice>(&self.rounds, HIT, &w.stores[HIT], &self.bytes(HIT, draw)) {
                Ok(coins) => coins,
                Err(refusal) => return format!("the engine refuses with {refusal:?}"),
            };
        let (id, mut s) = (coins.pool(), signer(HIT, coins));
        let made_up = |i: usize| {
            let commit = digest("glaze/toss-commit", &[&id, &(i as u16).to_le_bytes(), &[1; 32]]);
            [[0; 64], commit, [0; 64]].concat()
        };
        let (mut first, mut secrets) = (Vec::from_iter((0..8).map(made_up)), vec![vec![1; 32]; 8]);
        first[HIT] = s.pool_start(&start(&id, &w.set, BLOCKS), &w.bytes("pool", HIT, 1)).unwrap();
        secrets[HIT] = s.pool_echo(&first.concat()).unwrap();
        let shares = s.pool_toss(&secrets.concat()).unwrap();
        let step =
            lambda(&w.toss(&id, &first, &secrets))[0] - lambda(&w.toss(&id, &pool.first, &pool.secrets))[0];
        let e = |k: usize| (fp(&shares[24 * k..]) - fp(&pool.shares[HIT][24 * k..])) * step.inverse();
        let right = self.shares[HIT].iter().enumerate().filter(|(k, coin)| e(*k) == coin.e).count();
        format!("the id returns {}, the share of E of {right} of 36 attempts", yes(id == self.id))
    }
}

#[test]
fn a_second_start_on_the_same_bytes() {
    let mut r = Recorded::new();
    let but = |out: &[usize]| Vec::from_iter((0..8).filter(|i| !out.contains(i)));
    let (all, short) = ("E, mu and the MAC key of 36 of 36 attempts", |x: Option<Vec<i64>>| yes(x.is_some()));

    report("all eight repeat, no store is read", &r.right(&r.opened([&but(&[]), &[]], &[]).unwrap()), all);
    let found = r.opened([&[HIT], &but(&[HIT])], &but(&[HIT])).unwrap();
    report("hit repeats beside seven cheaters", &r.right(&found), all);
    // A good signer does not start again. The same split of the set opens the coins once this signer is corrupt.
    let seven = r.secret(&but(&[GOOD]), &but(&[HIT, GOOD]));
    report("hit repeats beside six cheaters and a good signer, a short secret shows", short(seven), "no");
    let split = r.opened([&but(&[GOOD]), &[GOOD]], &but(&[HIT])).unwrap();
    report("the same split, with that signer corrupt", &r.right(&split), all);
    r.again[HIT] = r.desk.again(&r.rounds, HIT, &r.w.stores[HIT], &r.bytes(HIT, 1)).unwrap();
    report(
        "hit draws new bytes beside seven cheaters, a short secret shows",
        short(r.secret(&[HIT], &but(&[HIT]))),
        "no",
    );

    report(
        "false links, keys from the repeat",
        &r.false_links(&found),
        "the check passes, 36 of 36 attempts in the window, the first is released yes",
    );
    let blind = Vec::from_iter(found.iter().map(|x| (x.0, x.1, x.2.map(|y| y + Fp::ONE))));
    report("false links, true E and other keys", &r.false_links(&blind), "the check refuses with Nobody");
    report(
        "true links",
        &r.false_links(&[]),
        "the check passes, 4 of 36 attempts in the window, the first is released yes",
    );

    report(
        "replay beside good signers, a new signer",
        &r.second_toss(0),
        "the id returns yes, the share of E of 36 of 36 attempts",
    );
    report("replay on new bytes", &r.second_toss(1), "the engine refuses with OwnEntry");

    // The cheaters keep copies of their coins, and hit gets the recorded replies at its second start.
    let mut starts = 0;
    let mut made = |_, _| {
        let mut coins = Vec::from_iter((0..8).map(|i| r.coins(i)));
        if starts > 0 {
            coins[HIT] =
                r.desk.replay::<Lattice>(&r.rounds, HIT, &r.w.stores[HIT], &r.bytes(HIT, 0)).unwrap();
        }
        starts += 1;
        (coins[HIT].pool(), coins)
    };
    let gain = two_uses(&r.w, HIT, BLOCKS, Between::Signer, |_| 0, &mut made);
    report(
        "all bytes of hit repeat, a new signer",
        &gain.verdict(&r.w, HIT),
        "pools 2, ids 1, releases 3, share yes, forgery yes",
    );
}
