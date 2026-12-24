//! Cheaters beside honest processes of glaze, for plays in which the joint test goes off. A cheater is built from the
//! public parts of glaze and glaze-proof. It refuses nothing, adds no nonce and picks its leaves, scores and proofs.
//! The coordinator is the adversary. Keys and coins are dealt, and each E keeps its dealt value.
use crate::honest::{Dealt, copy_coins};
use crate::plain::{self, Scored, World, digest, each, fp, head};
use glaze::draw::Draw;
use glaze::link::{self, F3};
use glaze::params::{CUT, P, UNITS_PER_LN2};
use glaze::rotation::Rotation;
use glaze::session::{self, Abort, Coin, Group, Signer};
use glaze::steer::Pick;
use glaze::tables::{HIGH, LOW};
use glaze::tree::{Digest, Tree};
use glaze_proof::proof::{Cheat, prove_cheating};
use glaze_proof::relation::{LEAF, Layout, kappa_c};
use glaze_proof::{Fp, Pre, Statement};
use std::cell::RefCell;

/// The message that the honest parties approve.
pub const APPROVED: &[u8] = b"approved";

/// Score units in nats.
pub fn nats(units: i64) -> f64 {
    units as f64 * std::f64::consts::LN_2 / UNITS_PER_LN2 as f64
}

/// The middle of the window.
pub fn middle(g: &Group) -> Fp {
    Fp::from_i64(g.derived().level + g.derived().window / 2)
}

/// The values of f on a list, side by side.
pub fn apart<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let f = &f;
    std::thread::scope(|scope| {
        let runs: Vec<_> = items.iter().map(|x| scope.spawn(move || f(x))).collect();
        runs.into_iter().map(|run| run.join().expect("a call ends")).collect()
    })
}

fn bytes(x: &[Fp]) -> Vec<u8> {
    x.iter().flat_map(|v| v.to_u64().to_le_bytes()[..6].to_vec()).collect()
}

/// A value that is known before the list: four draws from the pool id.
pub fn early(id: &[u8; 32]) -> [Fp; 4] {
    plain::lambda(&digest("glaze/early", &[id]))
}

/// lambda' as the honest parties derive it. The variant test-off-early-toss makes it read the pool id.
pub fn lambda(id: &[u8; 32], toss: &Digest) -> [Fp; 4] {
    let _ = id;
    plain::lambda(toss)
}

/// What the toss and the pick fix for the proof of a party on one attempt.
pub struct Public {
    party: [u8; 2],
    number: u64,
    challenge: [i8; 256],
    rotation: Vec<i16>,
    /// The two shifts.
    pub shifts: [u8; 2],
    lambda: [Fp; 4],
    context: Vec<u8>,
}

/// The context of a block in the argument.
pub fn context(id: &[u8; 32], party: usize, b: usize) -> Vec<u8> {
    [&id[..], &(party as u16).to_le_bytes(), &(b as u16).to_le_bytes()].concat()
}

impl Public {
    /// For attempt k of block b.
    pub fn new(
        g: &Group,
        id: &[u8; 32],
        toss: &Digest,
        party: usize,
        b: usize,
        k: usize,
        c: &[i64; 256],
    ) -> Public {
        let number = b * g.per_block() + k;
        let mut d = Draw::new(
            "glaze/toss-out",
            &[toss, &(party as u64).to_le_bytes(), &(number as u64).to_le_bytes()],
        );
        Public {
            party: (party as u16).to_le_bytes(),
            number: number as u64,
            challenge: c.map(|x| x as i8),
            rotation: Rotation::expand(toss, party, number).rounded(),
            shifts: [d.below(32) as u8, d.below(32) as u8],
            lambda: lambda(id, toss),
            context: context(id, party, b),
        }
    }

    /// The inner product of k and f on the scales of the relation.
    pub fn product(&self, g: &Group, pre: &Pre) -> i64 {
        let mut k: Vec<i64> = (kappa_c(&self.challenge).iter())
            .map(|row| row.iter().zip(&pre.kappa).map(|(&x, &y)| x * y as i64).sum())
            .collect();
        k.push((g.derived().b * g.derived().b - k.iter().map(|x| x * x).sum::<i64>()).isqrt());
        let f = |t: usize| (0..257).map(|i| self.rotation[257 * t + i] as i64 * pre.a[i] as i64).sum::<i64>();
        (0..257).map(|t| k[t] * f(t)).sum()
    }

    /// The last row of the rounded rotation.
    pub fn last_row(&self) -> [i16; 257] {
        std::array::from_fn(|i| self.rotation[257 * 256 + i])
    }

    /// The ends of the shell that the shifted indices name.
    pub fn ends(&self, pre: &Pre) -> [u32; 2] {
        let s = (pre.index + self.shifts[0]) as usize % 32;
        let s = if s < 31 { s } else { 31 + (pre.index_top + self.shifts[1]) as usize % 32 };
        [LOW[s], HIGH[s]]
    }

    /// The score that the relation proves at a radius, in units.
    pub fn proved(&self, g: &Group, pre: &Pre, radius: u32) -> i64 {
        let n1 = (self.product(g, pre) + CUT / 2).div_euclid(CUT);
        -g.derived().half_b2_units - g.derived().m0 * radius as i64 * n1
    }

    /// The end of the shell with the higher score, and this score.
    pub fn best(&self, g: &Group, pre: &Pre) -> (u32, i64) {
        let [low, high] = self.ends(pre).map(|r| (r, self.proved(g, pre, r)));
        if low.1 > high.1 { low } else { high }
    }

    /// The statement of a proof.
    pub fn statement<'a>(
        &'a self,
        g: &Group,
        content: &'a [u8],
        sent: Fp,
        links: [Fp; 4],
        block: &'a Digest,
        opened: &'a [Fp],
    ) -> Statement<'a> {
        Statement {
            party: &self.party,
            content,
            attempt: self.number,
            challenge: &self.challenge,
            rotation: &self.rotation,
            shifts: self.shifts,
            low: &LOW,
            high: &HIGH,
            link_challenge: self.lambda,
            sent,
            links,
            b_scaled: g.derived().b as u64,
            half_b2: Fp::from_i64(g.derived().half_b2_units),
            multiplier: g.derived().m0 as u64,
            block_context: &self.context,
            block,
            opened,
        }
    }
}

/// Entries of a witness that a cheater sets: row, column and value.
pub type Edits = Vec<((usize, usize), Fp)>;

/// What a cheater lists for an attempt, and the witness behind its proof.
#[derive(Clone)]
pub struct Claim {
    /// The listed score.
    pub sent: Fp,
    /// The witness is made from these values, this radius and this score, which they prove.
    pub from: (Pre, u32, Fp),
}

thread_local! {
    static EDITS: RefCell<Edits> = const { RefCell::new(Vec::new()) };
}

/// A proof by the crate's prover on the block of a seed, from the witness of a claim with some entries set anew.
pub fn argue(g: &Group, st: &Statement, claim: &Claim, seed: &[u8; 32], edits: Edits) -> Vec<u8> {
    EDITS.set(edits);
    let set = |_: &Layout, w: &mut Vec<Vec<Fp>>| EDITS.take().into_iter().for_each(|((r, c), x)| w[r][c] = x);
    let cheat = Cheat { witness: Some(set), sent_for_witness: Some(claim.from.2), ..Cheat::default() };
    prove_cheating(g.proof(), st, &claim.from.0, claim.from.1, seed, &[0; 32], &cheat).expect("a witness")
}

/// A party that the adversary runs, or one that it makes up in another party's name.
pub struct Cheater {
    /// Its number.
    pub party: usize,
    /// The values under its leaves, by attempt.
    pub leaves: Vec<Pre>,
    /// The seed of its blocks.
    pub seed: [u8; 32],
    id: [u8; 32],
    blocks: Vec<Digest>,
    opened: Vec<Vec<Fp>>,
    tree: Tree,
}

impl Cheater {
    /// A tree over these leaves, with blocks as the crate commits them.
    pub fn new(g: &Group, id: &[u8; 32], party: usize, leaves: Vec<Pre>) -> Cheater {
        let seed = Draw::new("play/block", &[id, &[party as u8]]).key();
        let at = |b: usize| context(id, party, b);
        let blocks = (0..leaves.len() / g.per_block())
            .map(|b| glaze_proof::block_commit(g.proof(), &at(b), &seed, &leaves[0].kappa).expect("a block"))
            .collect();
        let opened = (leaves.iter().enumerate())
            .map(|(n, pre)| glaze_proof::leaf(g.proof(), &at(n / g.per_block()), &seed, pre).expect("a leaf"))
            .collect();
        Cheater { seed, ..Cheater::on_blocks(g, id, party, leaves, blocks, opened) }
    }

    /// A tree over these commitments of blocks and these values of leaves.
    pub fn on_blocks(
        g: &Group,
        id: &[u8; 32],
        party: usize,
        leaves: Vec<Pre>,
        blocks: Vec<Digest>,
        opened: Vec<Vec<Fp>>,
    ) -> Cheater {
        let (salt, mut all) = (vec![0; g.proof().salt_bytes], blocks.clone());
        for (n, values) in opened.iter().enumerate() {
            let (at, place) = (context(id, party, n / g.per_block()), n % g.per_block());
            all.push(glaze_proof::leaf_digest(g.proof(), &at, place as u64, values, &salt));
        }
        Cheater { party, leaves, seed: [0; 32], id: *id, blocks, opened, tree: Tree::new(&all) }
    }

    /// A secret of 32 bytes under a name.
    pub fn secret(&self, name: &str) -> Vec<u8> {
        Draw::new("play/secret", &[&self.id, &[self.party as u8], name.as_bytes()]).key().to_vec()
    }

    fn commit(&self, label: &str, parts: &[&[u8]]) -> Vec<u8> {
        let me = (self.party as u16).to_le_bytes();
        digest(label, &[&[&self.id[..], &me], parts].concat()).to_vec()
    }

    /// The reply to Pool1.
    pub fn first(&self) -> Vec<u8> {
        let toss = self.commit("glaze/toss-commit", &[&self.secret("toss")]);
        [self.tree.root().to_vec(), toss, self.commit("glaze/check-toss-commit", &[&self.secret("check")])]
            .concat()
    }

    /// The commitment to a check share, and its opening.
    pub fn settle(&self, share: F3) -> (Vec<u8>, Vec<u8>) {
        let salt = self.secret("salt");
        (self.commit("glaze/check-commit", &[&bytes(&share), &salt]), [bytes(&share), salt].concat())
    }

    /// The reply to Commit, with padded cells of zero, and the seed of its pad.
    pub fn pad(&self, g: &Group, b: usize) -> (Vec<u8>, Vec<u8>) {
        let seed = self.secret("pad");
        let cm = self.commit("glaze/pad-commit", &[&(b as u16).to_le_bytes(), &seed]);
        ([cm, vec![0; g.per_block() * g.cells_bytes()]].concat(), seed)
    }

    /// The share of the link that the leaf of an attempt gives.
    pub fn link(&self, number: usize, lambda: &[Fp; 4]) -> [Fp; 4] {
        std::array::from_fn(|j| self.leaves[number].mu[j] + lambda[j] * self.leaves[number].e)
    }

    /// The highest score that the leaf proves.
    pub fn truth(&self, g: &Group, public: &Public) -> Claim {
        let pre = &self.leaves[public.number as usize];
        let (radius, score) = public.best(g, pre);
        let sent = pre.e + Fp::from_i64(score);
        Claim { sent, from: (pre.clone(), radius, sent) }
    }

    /// The reply to Prove, with the proof that prover gives for its statement.
    pub fn reply(
        &self,
        g: &Group,
        public: &Public,
        content: &[u8],
        sent: Fp,
        prover: impl Fn(&Statement) -> Vec<u8>,
    ) -> Vec<u8> {
        let number = public.number as usize;
        let (b, k, links) =
            (number / g.per_block(), number % g.per_block(), self.link(number, &public.lambda));
        let proof = prover(&public.statement(g, content, sent, links, &self.blocks[b], &self.opened[number]));
        assert_eq!(self.opened[number].len(), LEAF);
        let head = [content, &(k as u16).to_le_bytes(), &bytes(&[sent]), &bytes(&links)].concat();
        let leaf = [bytes(&self.opened[number]), vec![0; g.proof().salt_bytes]].concat();
        let paths = [self.tree.path(self.blocks.len() + number), vec![self.blocks[b]], self.tree.path(b)];
        [head, leaf, paths.concat().concat(), (proof.len() as u32).to_le_bytes().to_vec(), proof].concat()
    }
}

/// Values for leaves as an honest party draws them, on these coins.
pub fn drawn(id: &[u8; 32], party: usize, kappa: &[i64; 256], coins: &[Coin]) -> Vec<Pre> {
    let mut d = Draw::new("play/leaves", &[id, &[party as u8]]);
    let leaf = |coin: &Coin| {
        let f = glaze::latent::fix(&mut d);
        Pre {
            a: std::array::from_fn(|t| f.a[t] as i32),
            kappa: std::array::from_fn(|t| kappa[t] as i32),
            index: f.j as u8,
            index_top: f.j2 as u8,
            e: coin.e,
            mu: coin.mu,
        }
    };
    coins.iter().map(leaf).collect()
}

/// Coins that the adversary makes up: a given share of E, and masks of its own.
pub fn made_up(id: &[u8; 32], party: usize, e: Fp, count: usize) -> Vec<Coin> {
    let mut d = Draw::new("play/coins", &[id, &[party as u8]]);
    let none = [Fp::ZERO; 3];
    (0..count)
        .map(|_| Coin { e, mu: [0; 4].map(|_| Fp::new(d.below(P))), key: none, macs: [none; 5] })
        .collect()
}

/// What one list gives at the check.
pub struct Check {
    /// The coefficients.
    pub rho: Vec<F3>,
    /// The view.
    pub view: Digest,
}

impl Check {
    /// From the replies to Pool1, the toss seed, the secrets of the check and the links.
    pub fn new(
        w: &World,
        id: &[u8; 32],
        first: &[Vec<u8>],
        toss: &Digest,
        checks: &[Vec<u8>],
        links: &[[Fp; 4]],
    ) -> Check {
        let numbers: Vec<[u8; 2]> = w.set.iter().map(|&p| (p as u16).to_le_bytes()).collect();
        let mut parts: Vec<&[u8]> = vec![id, toss];
        for i in 0..w.set.len() {
            parts.extend([&numbers[i][..], &first[i][128..], &checks[i][..]]);
        }
        let seed = digest("glaze/check", &parts);
        Check { rho: link::coefficients(&seed, links.len()), view: link::view(toss, &seed, links) }
    }
}

/// The links in a message, and back.
pub fn links_of(message: &[u8]) -> Vec<[Fp; 4]> {
    message.chunks(24).map(|x| std::array::from_fn(|j| fp(&x[6 * j..]))).collect()
}

/// The message of Pool4.
pub fn links_message(links: &[[Fp; 4]]) -> Vec<u8> {
    bytes(links.as_flattened())
}

/// Adds shares to the links.
pub fn add(links: &mut [[Fp; 4]], shares: &[[Fp; 4]]) {
    links.as_flattened_mut().iter_mut().zip(shares.as_flattened()).for_each(|(l, s)| *l += *s);
}

/// The line for a refusal by an honest party.
pub fn refused(step: &str) -> impl Fn(Abort) -> String {
    move |why| format!("refused at {step} ({why:?})")
}

/// A pool on one list. The honest parties stand at the first places.
pub struct Run<'a> {
    /// The key.
    pub w: &'a World,
    /// The pool id.
    pub id: [u8; 32],
    /// The honest processes.
    pub honest: Vec<Signer>,
    /// The cheaters.
    pub cheaters: Vec<Cheater>,
    /// The true coins of the cheaters.
    pub own: Vec<Vec<Coin>>,
    /// The replies to Pool1.
    pub first: Vec<Vec<u8>>,
    /// The toss seed.
    pub toss: Digest,
    number: u64,
    dealt: Dealt,
}

/// An attempt that the coordinator may name.
pub struct Attempt {
    /// Its block, with the scores of the honest parties.
    pub block: Scored,
    /// Its place.
    pub k: usize,
    /// Its pick.
    pub pick: Pick,
    /// v_H as the cheaters read it from the honest scores and their true shares of E.
    pub seen: i64,
    /// The public input of each cheater's proof.
    pub public: Vec<Public>,
}

impl<'a> Run<'a> {
    /// The pool's steps up to ready. list makes the cheater at a place from its true coins. The cheaters send their
    /// true shares of the links, and the coordinator adds lambda' times moved. Their check shares fit the true links,
    /// so only the honest shares of the keys can spoil the sum.
    pub fn ready(
        w: &'a World,
        number: u64,
        blocks: usize,
        h: usize,
        list: impl Fn(&[u8; 32], usize, &[Coin]) -> Cheater + Sync,
        moved: Fp,
    ) -> Result<Run<'a>, String> {
        let (id, dealt) = w.coins(number, blocks);
        let mut honest: Vec<Signer> = (0..h).map(|place| w.process(place, &id, &dealt)).collect();
        let places: Vec<usize> = (h..w.set.len()).collect();
        let own: Vec<Vec<Coin>> = places.iter().map(|&place| copy_coins(&dealt.shares[place])).collect();
        let cheaters = apart(&places, |&place| list(&id, place, &own[place - h]));
        let all = |mut from: Vec<Vec<u8>>, more: &dyn Fn(&Cheater) -> Vec<u8>| {
            from.extend(cheaters.iter().map(more));
            from
        };
        let start = plain::start(&id, &w.set, blocks);
        let first = each(&mut honest, |i, x| x.pool_start(&start, &w.bytes("pool", i, number)));
        let first = all(first.map_err(refused("Pool1"))?, &|c| c.first());
        let secrets = each(&mut honest, |_, x| x.pool_echo(&first.concat())).map_err(refused("Pool2"))?;
        let secrets = all(secrets, &|c| c.secret("toss"));
        let toss = w.toss(&id, &first, &secrets);
        let lambda = lambda(&id, &toss);
        let shares = each(&mut honest, |_, x| x.pool_toss(&secrets.concat())).map_err(refused("Pool3"))?;
        let mut true_links = links_of(&plain::sum_links(&shares));
        own.iter().for_each(|coins| add(&mut true_links, &link::shares(coins, &lambda)));
        let mut links = true_links.clone();
        add(&mut links, &vec![lambda.map(|l| l * moved); true_links.len()]);
        let checks =
            each(&mut honest, |_, x| x.pool_link(&links_message(&links))).map_err(refused("Pool4"))?;
        let checks = all(checks, &|c| c.secret("check"));
        let check = Check::new(w, &id, &first, &toss, &checks, &links);
        let settle = |c: &Cheater| {
            let place = w.set.iter().position(|&p| p == c.party).expect("a member");
            let share = link::check_share(&own[place - h], &lambda, &true_links, &check.rho);
            c.settle(link::add(
                share,
                link::check_pad(&w.stores[place].pairs, c.party, &w.set, &id, &check.view),
            ))
        };
        let commits = each(&mut honest, |i, x| x.pool_check(&checks.concat(), &w.bytes("check", i, number)));
        let commits = all(commits.map_err(refused("Pool5"))?, &|c| settle(c).0);
        let openings =
            each(&mut honest, |_, x| x.pool_settle(&commits.concat())).map_err(refused("Pool6"))?;
        let openings = all(openings, &|c| settle(c).1);
        each(&mut honest, |_, x| x.pool_ready(&openings.concat())).map_err(refused("Pool7"))?;
        Ok(Run { w, id, honest, cheaters, own, first, toss, number, dealt })
    }

    /// Commit, Reveal and Score on a block, with v_H of each attempt as the cheaters read it.
    pub fn scored(&mut self, b: usize) -> (Scored, Vec<i64>) {
        let (w, g, id, draw) = (self.w, &self.w.group, self.id, (self.number << 16) + b as u64);
        let mut commits = each(&mut self.honest, |i, x| x.commit(&head(&id, b), &w.bytes("commit", i, draw)))
            .expect("Commit");
        commits.extend(self.cheaters.iter().map(|c| c.pad(g, b).0));
        let (reveal, sums) = plain::reveal(g, &id, b, APPROVED, &commits);
        let mut pads = each(&mut self.honest, |_, x| x.reveal(&reveal, APPROVED)).expect("Reveal");
        pads.extend(self.cheaters.iter().map(|c| c.pad(g, b).1));
        let request = [head(&id, b), pads.concat()].concat();
        let scores =
            each(&mut self.honest, |i, x| x.score(&request, &w.bytes("score", i, draw))).expect("Score");
        let seen = |k: usize| {
            let sent = scores.iter().fold(Fp::ZERO, |v, s| v + fp(&s[6 * k..]));
            self.own.iter().fold(sent, |v, coins| v + coins[b * g.per_block() + k].e).centered()
        };
        let seen = (0..g.per_block()).map(seen).collect();
        (Scored { id, b, message: APPROVED.to_vec(), commits, reveal, sums, pads, request, scores }, seen)
    }

    /// Attempt k of a scored block, unless it is void.
    pub fn attempt(&self, block: Scored, k: usize, seen: i64) -> Option<Attempt> {
        let (g, pick) = (&self.w.group, self.w.pick(&block, k)?);
        let public =
            apart(&self.cheaters, |c| Public::new(g, &self.id, &self.toss, c.party, block.b, k, &pick.c));
        Some(Attempt { block, k, pick, seen, public })
    }

    /// The attempt of least v_H in a block, if v_H is below zero there.
    pub fn low(&mut self, b: usize) -> Option<Attempt> {
        let (block, seen) = self.scored(b);
        let k = (0..seen.len()).min_by_key(|&k| seen[k])?;
        if seen[k] < 0 { self.attempt(block, k, seen[k]) } else { None }
    }

    /// The highest score that each cheater's leaf proves.
    pub fn truths(&self, at: &Attempt) -> Vec<Claim> {
        self.cheaters.iter().zip(&at.public).map(|(c, p)| c.truth(&self.w.group, p)).collect()
    }

    /// All listed scores.
    pub fn listed(&self, at: &Attempt, claims: &[Claim]) -> Vec<Fp> {
        at.block.scores.iter().map(|s| fp(&s[6 * at.k..])).chain(claims.iter().map(|c| c.sent)).collect()
    }

    /// What the sum of the listed scores lacks to the middle of the window, or zero if it lies in the window.
    pub fn lack(&self, at: &Attempt, claims: &[Claim]) -> Fp {
        let (g, sent) = (&self.w.group, self.listed(at, claims));
        if session::in_window(g, &sent) { Fp::ZERO } else { sent.iter().fold(middle(g), |x, s| x - *s) }
    }

    /// Prove and Answer. prover makes the proof of cheater i for its statement.
    pub fn call(
        &mut self,
        at: &Attempt,
        claims: &[Claim],
        prover: impl Fn(usize, &Statement) -> Vec<u8> + Sync,
    ) -> Result<Shown, String> {
        let (w, g, h) = (self.w, &self.w.group, self.honest.len());
        let request = plain::prove(&self.id, at.block.b, at.k, &self.listed(at, claims));
        let mut proofs = each(&mut self.honest, |_, x| x.prove(&request)).map_err(refused("Prove"))?;
        let content = proofs[0][..64].to_vec();
        let order: Vec<usize> = (0..claims.len()).collect();
        proofs.extend(apart(&order, |&i| {
            self.cheaters[i].reply(g, &at.public[i], &content, claims[i].sent, |st| prover(i, st))
        }));
        let responses = each(&mut self.honest, |i, x| x.answer(&plain::answer(&request[..34], &proofs, i)));
        let responses = responses.map_err(refused("Answer"))?;
        let number = at.block.b * g.per_block() + at.k;
        let masks: Vec<Vec<u32>> =
            (h..w.set.len()).map(|place| own_masks(w, place, &content, number)).collect();
        let z = shown(w, &at.block, at.k, &at.pick, &responses, &masks);
        let theta = (0..h).map(|i| fp(&at.block.scores[i][6 * at.k..]) - self.dealt.shares[i][number].e);
        Ok(Shown { v: theta.fold(self.dealt.values[number], |v, x| v + x).centered(), c: at.pick.c, z })
    }

    /// The same, with the crate's prover on the witness of each claim.
    pub fn call_plainly(&mut self, at: &Attempt, claims: &[Claim]) -> Result<Shown, String> {
        let (g, seeds): (_, Vec<_>) = (&self.w.group, self.cheaters.iter().map(|c| c.seed).collect());
        self.call(at, claims, |i, st| argue(g, st, &claims[i], &seeds[i], Vec::new()))
    }
}

/// The masks that the member at a place would add to a response, from the pair keys in its own store. Those of all
/// cheaters cancel the masks in the sum of the honest responses.
pub fn own_masks(w: &World, place: usize, content: &[u8], number: usize) -> Vec<u32> {
    let mut sum = vec![0u32; 256 * 5];
    for other in (0..w.set.len()).filter(|&l| l != place) {
        let pair = &w.stores[place].pairs[w.set[other]];
        let mut d = Draw::new("glaze/mask", &[pair, content, &(number as u64).to_le_bytes()]);
        for x in sum.iter_mut() {
            let mut y = [0u8; 16];
            d.fill(&mut y[..10]);
            let r = (u128::from_le_bytes(y) % mldsa::Q as u128) as u32;
            *x = if other > place { mldsa::ring::add(*x, r) } else { mldsa::ring::sub(*x, r) };
        }
    }
    sum
}

/// The first attempt with v_H below zero, over pools of four blocks that pool makes by number.
pub fn search<'a>(pool: impl Fn(u64) -> Result<Run<'a>, String>) -> Result<(Run<'a>, Attempt), String> {
    for number in 0..16 {
        let mut run = pool(number)?;
        if let Some(at) = (0..BLOCKS).find_map(|b| run.low(b)) {
            return Ok((run, at));
        }
    }
    Err("no attempt with v_H below zero".into())
}

/// Blocks in a pool of search.
pub const BLOCKS: usize = 4;

/// A release.
pub struct Shown {
    /// v_H, which the judge forms from the dealt E and the honest scores.
    pub v: i64,
    /// The challenge.
    pub c: [i64; 256],
    /// What the adversary forms of y + c x, summed over the honest parties.
    pub z: Vec<[i64; 256]>,
}

/// Both parts of the sum of the honest y + c x. The first is the sum of the responses and the given masks. The second
/// is the middle of the honest cells, less A times the first, plus c times the image of the honest shares, which is t
/// less the images of the cheaters' shares. It is off by the rounding of the cells.
pub fn shown(
    w: &World,
    block: &Scored,
    k: usize,
    pick: &Pick,
    responses: &[Vec<u8>],
    masks: &[Vec<u32>],
) -> Vec<[i64; 256]> {
    use mldsa::ring::{add, centre, multiply, reduce_signed, sub};
    let (g, h) = (&w.group, responses.len());
    let parts: Vec<Vec<u32>> =
        responses.iter().map(|r| plain::unpack(r)).chain(masks.iter().cloned()).collect();
    let sum = |x: usize| centre(parts.iter().fold(0, |s, part| add(s, part[x]))) as i64;
    let mut z: Vec<[i64; 256]> = (0..5).map(|j| std::array::from_fn(|i| sum(256 * j + i))).collect();
    let padded: Vec<&[u8]> = block.commits[..h].iter().map(|r| &r[64..]).collect();
    let pads: Vec<[u8; 32]> = block.pads[..h].iter().map(|p| p[..].try_into().expect("32 bytes")).collect();
    let sums = session::sum_cells(g, &padded).expect("cells");
    let cells = session::open_sums(g, &block.id, &w.set[..h], block.b, &sums, &pads).expect("cells");
    let centre_of = glaze::steer::summed(g.derived().cell, &cells[k], h);
    let mut known = vec![[0; 256]; 11];
    for store in &w.stores[h..] {
        known.as_flattened_mut().iter_mut().zip(store.share.as_flattened()).for_each(|(s, x)| *s += x);
    }
    let (known, az) = (g.public().image(&known), g.public().image(&[&z[..], &[[0; 256]; 6]].concat()));
    let c = pick.c.map(reduce_signed);
    for r in 0..6 {
        let t = |i: usize| reduce_signed(((g.public().t1[r][i] as i64) << 13) + g.public().t0[r][i]);
        let ct = multiply(&c, &std::array::from_fn(|i| sub(t(i), known[r][i])));
        z.push(std::array::from_fn(|i| centre(add(sub(centre_of[r][i], az[r][i]), ct[i])) as i64));
    }
    z
}

impl Shown {
    /// Whether both parts are short, as a response with no mask is.
    pub fn bare(&self) -> bool {
        let most = |part: &[[i64; 256]]| part.as_flattened().iter().map(|x| x.abs()).max().unwrap_or(0);
        most(&self.z[..5]) < 1 << 20 && most(&self.z[5..]) < 1 << 17
    }

    /// The line of a release. True scores pass the test at v_H below zero with a chance near 2^-80.
    pub fn line(&self, g: &Group) -> String {
        let how = match (self.bare(), self.v < 0) {
            (false, _) => "the masks stay",
            (true, true) => "y + c x shows with the test off",
            (true, false) => "y + c x shows as at a true pass",
        };
        format!("answered at v_H = {:.2} nat (level {:.2}), and {how}", nats(self.v), nats(g.derived().level))
    }

    /// For the judge: the products of z and of c x with c x, in the norm of the honest nonces at the first h places.
    pub fn lean(&self, w: &World, h: usize) -> (f64, f64) {
        let (row, mut sums) = (&w.group.row(), (0.0, 0.0));
        for j in 0..11 {
            let dev = if j < 5 { row.dev1 } else { row.dev2 } as f64;
            let x: [i64; 256] = std::array::from_fn(|i| w.stores[..h].iter().map(|s| s.share[j][i]).sum());
            for (z, cx) in self.z[j].iter().zip(glaze::ring::mul_sparse(&self.c, &x)) {
                let weight = cx as f64 * row.t as f64 / (h as f64 * dev * dev);
                sums = (sums.0 + weight * *z as f64, sums.1 + weight * cx as f64);
            }
        }
        sums
    }
}
