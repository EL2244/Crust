//! Lists by hand, with a coordinator that lies beside the cheaters 0 and 1.
use super::World;
use frazil_large::coordinator::{Kept, entry, number, response, xor};
use frazil_large::profile::{Profile, first_cell};
use frazil_large::stock::{Attempt, E, Kit};
use frazil_large::view::{self, Name, POINT, Picked};
use frazil_large::{Abort, Approval, ideal, rule};
use harness::{Meter, seed::Seeds};
use large_engine::base::{Bit, Wide};
use large_engine::hash::{self, Digest};
use large_engine::points::{self, Element};
use mldsa::ring;
use seed_engine::k::K;

pub const S: [usize; 5] = [0, 1, 2, 3, 4];
/// With this bit all parties keep the rules, and only the coordinator reads messages as if they were left out.
pub const READ: u64 = 1 << 62;

/// An attempt and a kit, with what the cheaters hold of them.
pub struct Items {
    pub names: [Name; 2],
    pub kept: Kept,
    pub own: Vec<(Attempt, Kit, K)>,
}

/// A list.
pub struct Run {
    pub signers: Vec<usize>,
    pub mu: Digest,
    pub first: Digest,
    pub coin: Vec<u8>,
    pub d: Digest,
    pub picked: Option<Picked>,
    /// The answers to Number, and what lies under their wraps.
    pub sent: Vec<Vec<u8>>,
    pub points: Vec<Element>,
    pub macs: Vec<Vec<u8>>,
    /// The message and first digest of each signer, and its newest digest where it differs from d.
    pub views: Vec<[Digest; 2]>,
    pub split: Vec<Option<Digest>>,
}

pub struct Hand {
    pub w: World,
    pub rules: u64,
}

pub fn embed(x: &Element) -> K {
    K::embed(E, (0..8).fold(0, |s, c| s | (x[c] as u8) << c))
}

impl Hand {
    /// The cheaters release in any case and list items again.
    pub fn on(p: &Profile, rules: u64, seed: u64, size: usize) -> Hand {
        let kept = if rules & READ == 0 { rules } else { 0 };
        Hand::of(World::ideal(p, Seeds::Run(seed), (kept | 1 << 63, 0)).small(size, size), rules)
    }

    pub fn of(mut w: World, rules: u64) -> Hand {
        let p = w.p;
        let more = rule::TRUE | rule::ATTEMPT_ONCE | rule::KIT_ONCE;
        let kept = if rules & READ == 0 { rules } else { 0 };
        (0..2).for_each(|j| w.parties[j].leave_out((kept | more, 0)));
        [false, true].iter().for_each(|kits| w.batch(&mut Meter::new(p.terms.n), *kits).unwrap());
        Hand { w, rules }
    }

    pub fn new(rules: u64, seed: u64) -> Hand {
        Hand::on(&Profile::row(5, 7, 2).unwrap(), rules, seed, 24)
    }

    pub fn draw(&mut self) -> Items {
        let (attempt, kept, kit) = self.w.coordinator.draw();
        let own = |j: usize| {
            let party = &self.w.parties[j];
            let coin = party.coin(&attempt).unwrap();
            (party.attempt(&attempt).unwrap().clone(), party.kit(&kit).unwrap().clone(), coin)
        };
        Items { names: [attempt, kit], kept, own: vec![own(0), own(1)] }
    }

    pub fn send(&mut self, ids: &[usize], message: &dyn Fn(usize) -> Vec<u8>) -> Result<Vec<Vec<u8>>, Abort> {
        (0..ids.len()).map(|i| self.w.parties[ids[i]].sign(None, &message(i))).collect()
    }

    /// List, where each signer approves a message of its own. The view is that of the first one.
    pub fn list(&mut self, x: &Items, signers: &[usize], messages: &[&[u8]]) -> Result<Run, Abort> {
        self.list_in(x, signers, &messages.iter().map(|m| (&b""[..], *m)).collect::<Vec<_>>())
    }

    /// The same with a context for each message.
    pub fn list_in(
        &mut self,
        x: &Items,
        signers: &[usize],
        messages: &[(&[u8], &[u8])],
    ) -> Result<Run, Abort> {
        let (group, set) = (self.w.parties[0].group().clone(), self.w.p.put_set(signers));
        let list = entry(view::LIST, &x.names[0], &[&x.names[1].bytes(8), &set]);
        let one = |(j, m): (&usize, &(&[u8], &[u8]))| {
            self.w.parties[*j].sign(Approval::new(&group, signers, m.0, m.1), &list)
        };
        let answers = signers.iter().zip(messages.iter().cycle()).map(one).collect::<Result<Vec<_>, _>>()?;
        let seen = |m: &(&[u8], &[u8])| {
            let mu = mldsa::hash::mu(&mldsa::hash::tr(group.pk()), m.0, m.1).unwrap();
            let read = if self.rules & rule::MU == 0 { mu } else { [0; 64] };
            [mu, view::list(&group, &set, &read, &x.names[0], &[(x.kept.d, x.names[1])])]
        };
        let views: Vec<_> = messages.iter().cycle().take(signers.len()).map(seen).collect();
        let ([mu, first], signers, coin) = (views[0], signers.to_vec(), xor(&answers, 0, 32));
        let (sent, points, macs, split) = Default::default();
        Ok(Run { signers, mu, first, coin, d: first, picked: None, sent, points, macs, views, split })
    }

    pub fn pick(&self, x: &Items, run: &Run, coin: &[u8]) -> Picked {
        let group = self.w.parties[0].group();
        view::picked((group, &view::offsets(group)), (&run.mu, coin, &run.first), 0, &x.kept.w).unwrap()
    }

    /// Number, with a coin for each signer in turn. Wraps are taken off under the sums of the terms, each on the
    /// digest of its signer.
    pub fn number(&mut self, x: &Items, run: &mut Run, coins: &[&[u8]]) -> Result<u64, Abort> {
        let t = self.w.p.t;
        run.sent =
            self.send(&run.signers, &|i| entry(view::NUMBER, &x.names[0], &[coins[i % coins.len()]]))?;
        let (picked, keys) = (self.pick(x, run, coins[0]), xor(&run.sent, 0, 32 * t));
        run.picked = Some(picked);
        let read = if self.rules & rule::CHALLENGE == 0 { run.picked.as_slice() } else { &[] };
        run.d = view::number(&run.first, coins[0], read);
        for j in 0..t {
            let (group, [mu, first], coin) =
                (self.w.parties[0].group(), run.views[j], coins[j % coins.len()]);
            let own = view::picked((group, &view::offsets(group)), (&mu, coin, &first), 0, &x.kept.w);
            let d = view::number(&first, coin, if read.is_empty() { &[] } else { own.as_slice() });
            run.split.push((d != run.d).then_some(d));
            let mut tail = run.sent[j][32 * t..].to_vec();
            let end = if self.rules & rule::WRAPPED_MACS == 0 { tail.len() } else { POINT };
            if self.rules & rule::WRAP == 0 {
                view::wrap(&d, run.signers[j], &keys[32 * j..][..32], &mut tail[..end]);
            }
            run.points.push(view::take_point(&tail));
            run.macs.push(tail[POINT..].to_vec());
        }
        Ok(number(&self.w.p, &run.signers, &run.points))
    }

    /// The MAC of a cheater toward the honest keeper.
    pub fn mac(&self, run: &Run, from: usize, point: &Element) -> [u8; 32] {
        let (share, layer) = self.w.parties[from].secrets();
        let ends = [from as u8, run.signers[2] as u8];
        let parts: [&[u8]; 4] = [share.group().kid(), &run.d, &ends, &view::put_point(point)];
        hash::short(&layer[run.signers[2]], "frazil-large/mac", &parts)
    }

    /// Release on a number. The honest keeper is shown these points of the first three signers, with new MACs of the
    /// cheaters. It gives the answers.
    pub fn release(
        &mut self,
        x: &Items,
        run: &mut Run,
        told: u64,
        shown: [Element; 3],
    ) -> Option<Vec<Vec<u8>>> {
        let macs = [self.mac(run, 0, &shown[0]).to_vec(), self.mac(run, 1, &shown[1]).to_vec()];
        let all = [&macs[0][..], &macs[1], &run.macs[3][64..], &run.macs[4][64..]].map(<[u8]>::to_vec);
        let own =
            if self.rules & rule::OWN_POINT == 0 { Vec::new() } else { view::put_point(&shown[2]).to_vec() };
        let tail =
            [&view::put_point(&shown[0])[..], &view::put_point(&shown[1]), &xor(&all, 0, 32), &own].concat();
        let each =
            |i| entry(view::RELEASE, &x.names[0], &[&told.to_le_bytes(), if i < 3 { &tail } else { &[] }]);
        let answers = self.send(&run.signers, &each).ok()?;
        run.d = view::release(&run.d, 1, &told.to_le_bytes());
        run.split.iter_mut().flatten().for_each(|d| *d = view::release(d, 1, &told.to_le_bytes()));
        Some(answers)
    }

    /// The response under these keys, or under the sums of the terms.
    pub fn unlock(
        &self,
        x: &Items,
        run: &Run,
        answers: &[Vec<u8>],
        keys: Option<Vec<u8>>,
    ) -> Option<Vec<u32>> {
        let (t, keys) = (self.w.p.t, keys.unwrap_or(xor(answers, 0, 32 * self.w.p.t)));
        let mut points: Vec<_> = answers.iter().map(|a| a[32 * t..].to_vec()).collect();
        let d = |j: usize| run.split.get(j).copied().flatten().unwrap_or(run.d);
        (0..t).for_each(|j| view::lock(&d(j), 0, run.signers[j], &keys[32 * j..][..32], &mut points[j]));
        response(&self.w.p, &run.signers, &points, &x.kept.e)
    }

    /// An honest list. It gives the number and the response, if it opens.
    pub fn play(
        &mut self,
        x: &Items,
        signers: &[usize],
        message: &[u8],
    ) -> Option<(Run, u64, Option<Vec<u32>>)> {
        let mut run = self.list(x, signers, &[message]).ok()?;
        let coin = run.coin.clone();
        let told = self.number(x, &mut run, &[&coin]).ok()?;
        let shown = [run.points[0], run.points[1], run.points[2]];
        let answers = self.release(x, &mut run, told, shown)?;
        let z = self.unlock(x, &run, &answers, None);
        Some((run, told, z))
    }

    /// A list up to its number, on items whose verdict is a refusal, with a number whose verdict is a pass.
    pub fn refused(&mut self) -> (Items, Run, u64, u64) {
        loop {
            let x = self.draw();
            let mut run = self.list(&x, &S, &[b"m"]).unwrap();
            let coin = run.coin.clone();
            let told = self.number(&x, &mut run, &[&coin]).unwrap();
            if self.bit(&x, told) == 0 {
                let other = (0..128).map(|i| told.wrapping_add(i << 57)).find(|d| self.bit(&x, *d) == 1);
                return (x, run, told, other.unwrap());
            }
        }
    }

    pub fn bit(&self, x: &Items, told: u64) -> u8 {
        self.w.clear[1].kits[x.names[1].index].1[first_cell(told)]
    }

    /// T'(c) in the clear.
    pub fn truth(&self, x: &Items, picked: &Picked) -> u64 {
        let (u, s) = (&self.w.clear[0].u[x.names[0].index], self.w.secret.as_ref().unwrap());
        ideal::number(&picked.pick.c, &picked.pick.cc, u, s)
    }

    /// The value in slot 0 through the points of these holders.
    pub fn value(&self, holders: &[usize], x: &[Element]) -> Element {
        let nodes = view::nodes::<Wide>(&self.w.p, holders);
        view::combine(&points::lagrange::<Wide>(&nodes, &[[0; 8]]), x)
    }

    /// The values at these elements of the polynomial over K through nodes.
    pub fn through(nodes: &[Element], x: &[K], at: &Element) -> K {
        K::dot(&points::lagrange::<Bit>(nodes, &[*at]).iter().map(embed).collect::<Vec<_>>(), x)
    }

    /// The key of a cheater for Release.
    pub fn key(&self, run: &Run, j: usize) -> K {
        let party = &self.w.parties[j];
        let parts: [&[u8]; 3] = [party.group().kid(), &run.d, &[view::RELEASE, 0, j as u8]];
        K::decode(&hash::short(&party.own(), "frazil-large/key", &parts))
    }

    /// Whether z is e + mu + c s_1.
    pub fn is_response(&self, x: &Items, run: &Run, z: Option<Vec<u32>>) -> bool {
        let (c, s) = (&run.picked.as_ref().unwrap().pick.c, self.w.secret.as_ref().unwrap());
        let product = |i: usize| -> i64 {
            let term =
                |e: usize| c[e] * s[i - i % 256 + (i + 256 - e) % 256] * if e > i % 256 { -1 } else { 1 };
            (0..256).map(term).sum()
        };
        let mu = &self.w.clear[0].mu[x.names[0].index];
        let want = |i: usize| ring::add(ring::add(x.kept.e[i], mu[i]), ring::from_signed(product(i) as i32));
        z.is_some_and(|z| (0..1280).all(|i| z[i] == want(i)))
    }

    /// The coefficients of s_1 that two responses on one attempt give.
    pub fn key_from(&self, a: (&Run, &[u32]), b: (&Run, &[u32])) -> usize {
        let (c, d) = (&a.0.picked.as_ref().unwrap().pick.c, &b.0.picked.as_ref().unwrap().pick.c);
        let mut by: [u32; 256] = core::array::from_fn(|i| ring::from_signed((c[i] - d[i]) as i32));
        ring::ntt(&mut by);
        let by = by.map(seed_engine::fq::inverse);
        let part = |l: usize| {
            let mut gap = core::array::from_fn(|i| ring::sub(a.1[256 * l + i], b.1[256 * l + i]));
            ring::ntt(&mut gap);
            ring::multiply_out(&gap, &by)
        };
        let s = self.w.secret.as_ref().unwrap();
        (0..5).flat_map(part).zip(s).filter(|(x, s)| ring::centre(*x) as i64 == **s).count()
    }
}
