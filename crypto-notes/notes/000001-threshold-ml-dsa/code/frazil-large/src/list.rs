//! A signer's part of a list: the coin, the number under its wrap and the response under its lock.
use crate::Abort;
use crate::key::Share;
use crate::profile::FACTOR;
use crate::profile::GAMMA;
use crate::profile::first_cell;
use crate::rule;
use crate::stock::Attempt;
use crate::stock::E;
use crate::stock::Kit;
use crate::stock::Load;
use crate::stock::begins;
use crate::view;
use crate::view::Name;
use crate::view::POINT;
use crate::view::Picked;
use large_engine::base::Bit;
use large_engine::base::Wide;
use large_engine::hash;
use large_engine::hash::Digest;
use large_engine::hash::Key;
use large_engine::keys::Keys;
use large_engine::points;
use large_engine::points::Element;
use mldsa::Q;
use mldsa::ring;
use moulin_core::pick::OffsetTable;
use moulin_core::pick::Pick;
use seed_engine::k::K;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// What a signer keeps for the life of its key. Only in a profile with absent holders do its loads change.
pub struct Signer {
    pub share: Share,
    pub keys: Keys,
    pub layer: Zeroizing<Vec<Key>>,
    pub table: OffsetTable,
    readers: [Element; 5],
    /// The forms of the key that batches and responses read.
    pub loads: Vec<Load>,
    /// The rules of this crate that tests leave out. The second number is not read.
    pub without: (u64, u64),
}

/// An attempt and a kit, with their names.
pub struct Position {
    pub names: [Name; 2],
    pub attempt: Box<Attempt>,
    pub kit: Box<Kit>,
}

/// An open list, under the name of its coin.
pub struct List {
    pub name: Name,
    coin: Box<Zeroizing<K>>,
    pub positions: Vec<Position>,
    signers: Vec<usize>,
    rank: usize,
    weight: K,
    mu: Digest,
    d: Digest,
    /// After Number, the challenges and the own points of the numbers.
    picks: Vec<Picked>,
    points: Vec<u8>,
    /// After Release, the reported numbers.
    told: Vec<u8>,
    chain: Digest,
    /// The key of the wrap.
    wrap: Key,
    /// The key for the lock of each body that was sent.
    keys: Vec<Key>,
}

impl Drop for List {
    fn drop(&mut self) {
        self.points.zeroize();
        self.chain.zeroize();
        self.wrap.zeroize();
        self.keys.zeroize();
    }
}

impl Signer {
    /// From a share and its keys.
    pub fn new(share: Share, keys: Keys) -> Signer {
        let (p, layer, mut loads) = (share.group.profile, keys.layer(&share.group.kid), Vec::new());
        if !p.absent {
            loads.push(Load::new([0; 64], p, share.vectors.ring.clone(), &share.vectors.turns));
        }
        let (table, readers) = (view::offsets(&share.group), view::readers());
        Signer { share, keys, layer, table, readers, loads, without: (0, 0) }
    }

    /// The load whose digest begins with these bytes.
    pub fn load(&self, first: &[u8]) -> Option<usize> {
        let mut out = None;
        for i in 0..self.loads.len() {
            if out.is_none() && begins(&self.loads[i].digest, first) {
                out = Some(i);
            }
        }
        out
    }

    /// Whether a rule is in force.
    pub fn holds(&self, rule: u64) -> bool {
        rule::holds(self.without.0, rule)
    }

    /// The point of the cover plus an element whose trace is T'(c) + rho.
    pub fn number(&self, pick: &Pick, attempt: &Attempt, kit: &Kit) -> Element {
        let (mut parts, gamma) = ([[0u64; 8]; 6], &self.share.vectors.gamma);
        for c in 0..8 {
            for k in 0..256 {
                let term = (attempt.u[64 * c + k / 4] as u64).wrapping_mul(pick.c[k] as u64);
                parts[k % 4][c] = parts[k % 4][c].wrapping_add(term << 47);
            }
            for i in 0..GAMMA {
                let weight = (if i == 0 { pick.cc[0] } else { 2 * pick.cc[i] } as u64).wrapping_mul(FACTOR);
                parts[4][c] = parts[4][c].wrapping_add(gamma.plane(c)[i].wrapping_mul(weight));
            }
            parts[kit.lane][c] = parts[kit.lane][c].wrapping_add(kit.rho[c]);
        }
        if self.holds(rule::COVER) {
            parts[5] = kit.cover;
        }
        let [a, b, c, d, e] = self.readers;
        let out = view::combine(&[a, b, c, d, e, points::constant(1)], &parts);
        parts.zeroize();
        out
    }

    /// Appends the points of the bundles of mu + c s_1.
    fn response(pick: &Pick, attempt: &Attempt, load: &Load, out: &mut Vec<u8>) {
        let mut z = Zeroizing::new(vec![0; attempt.mu.len()]);
        respond(pick, &attempt.mu, &load.turns, &mut z);
        wire::put_values(out, &z, 23);
    }

    /// The key for a use under a digest, at a position.
    fn key(&self, what: u8, d: &Digest, position: usize) -> Zeroizing<Key> {
        #[cfg(feature = "lab")]
        let position = position * self.holds(rule::KEY_POSITION) as usize;
        let parts: [&[u8]; 3] = [&self.share.group.kid, d, &[what, position as u8, self.share.me as u8]];
        Zeroizing::new(hash::short(&self.share.own, "frazil-large/key", &parts))
    }

    /// The MAC on points from one signer toward a keeper. One of the two is this signer.
    fn mac(&self, d: &Digest, from: usize, to: usize, points: &[u8]) -> Key {
        let parts: [&[u8]; 4] = [&self.share.group.kid, d, &[from as u8, to as u8], points];
        hash::short(&self.layer[from + to - self.share.me], "frazil-large/mac", &parts)
    }
}

/// The points of the bundles of mu + c s_1, from the turns of a load.
fn respond(pick: &Pick, mu: &[u32], load: &[u32], z: &mut [u32]) {
    let each = mu.len() / 5;
    let turns = 256 / each;
    for i in 0..z.len() {
        let mut sum = mu[i] as u64;
        for e in 0..256 {
            if pick.c[e] != 0 {
                let x = load[2 * each * (5 * (e % turns) + i / each) + each + i % each - e / turns];
                sum = sum.wrapping_add(if pick.c[e] < 0 { Q.wrapping_sub(x) } else { x } as u64);
            }
        }
        z[i] = ring::reduce(sum);
    }
}

/// Whether both pairs are equal. Time does not show which one differs.
fn both((a, b): (&[u8], &[u8]), (c, d): (&[u8], &[u8])) -> bool {
    let mut gap = 0;
    for i in 0..a.len() {
        gap |= a[i] ^ b[i];
    }
    for i in 0..c.len() {
        gap |= c[i] ^ d[i];
    }
    ct::open(gap == 0)
}

/// Adds a MAC to a sum.
fn add_mac(sum: &mut Key, mac: &Key) {
    for k in 0..32 {
        sum[k] ^= mac[k];
    }
}

/// From the own points and those of f others in b: the traces in slot 0, and the points at the further places of the
/// weights, which go by place and then by holder. x has room for f + 1 points.
fn extend(
    weights: &[Element],
    (own, b, n): (&[u8], &[u8], usize),
    x: &mut [Element],
    values: &mut Vec<u8>,
    rest: &mut [u8],
) {
    let (known, each) = (x.len(), POINT * n);
    for i in 0..n {
        x[0] = view::take_point(&own[POINT * i..]);
        for k in 1..known {
            x[k] = view::take_point(&b[each * (k - 1) + POINT * i..]);
        }
        values.extend_from_slice(&view::trace(&view::combine(&weights[..known], x)).to_le_bytes());
        for k in 1..weights.len() / known {
            let point = view::combine(&weights[known * k..][..known], x);
            rest[each * k + POINT * i..][..POINT].copy_from_slice(&view::put_point(&point));
        }
    }
}

impl List {
    /// The list with its first message, on items that the caller has taken out of its stock.
    pub fn start(
        signer: &Signer,
        (signers, mu): (Vec<usize>, &Digest),
        (name, coin): (Name, Box<Zeroizing<K>>),
        positions: Vec<Position>,
        out: &mut Vec<u8>,
    ) -> List {
        let (group, mut rank, mut named) = (&signer.share.group, 0, Vec::with_capacity(positions.len()));
        while signers[rank] != signer.share.me {
            rank += 1;
        }
        let (by, mut byte) = (view::weights::<Bit>(&group.profile, &signers, signer.share.me, 1)[0], 0);
        for c in 0..8 {
            byte |= (by[c] as u8) << c;
        }
        for i in 0..positions.len() {
            named.push((positions[i].attempt.d, positions[i].names[1]));
        }
        if !signer.holds(rule::PAIRS) && named[0].1.index > named[named.len() - 1].1.index {
            (named[0].1, named[1].1) = (named[1].1, named[0].1);
        }
        let (read, n) = (if signer.holds(rule::MU) { *mu } else { [0; 64] }, positions.len());
        let d = view::list(group, &group.profile.put_set(&signers), &read, &name, &named);
        let list = List {
            name,
            coin,
            positions,
            signers,
            rank,
            weight: K::embed(E, byte),
            mu: *mu,
            d,
            picks: Vec::with_capacity(n),
            points: Vec::with_capacity(POINT * n),
            told: Vec::new(),
            chain: [0; 64],
            wrap: [0; 32],
            keys: Vec::with_capacity(n),
        };
        list.put(signer, (view::LIST, 0), &mut [list.coin.times(&list.weight)], out);
        list
    }

    /// Appends terms with their pads, and erases them.
    fn put(&self, signer: &Signer, (what, position): (u8, usize), terms: &mut [K], out: &mut Vec<u8>) {
        let (me, d) = (signer.share.me, if signer.holds(rule::DIGEST) { self.d } else { [0; 64] });
        let what = if signer.holds(rule::USE) { what } else { what.min(view::RELEASE) };
        let at = position as u8 * signer.holds(rule::POSITION) as u8;
        for i in 0..self.signers.len() {
            let l = self.signers[i];
            if l != me {
                let parts: [&[u8]; 3] =
                    [&signer.share.group.kid, &d, &[what, at, me.min(l) as u8, me.max(l) as u8]];
                let (mut pads, mut pad) = (hash::prf(&signer.layer[l], "frazil-large/pad", &parts), K::ZERO);
                for t in 0..terms.len() {
                    if t == 0 || signer.holds(rule::OWNER) {
                        pad = K::draw(&mut pads);
                    }
                    terms[t] = terms[t].plus(&pad);
                }
            }
        }
        for t in 0..terms.len() {
            terms[t].encode(out);
        }
        terms.zeroize();
    }

    /// Appends the terms on the blinds of a position times a factor, with the own key, and gives this key.
    fn blinded(&self, signer: &Signer, label: (u8, usize), factor: &K, out: &mut Vec<u8>) -> Zeroizing<Key> {
        let (key, mut terms) = (signer.key(label.0, &self.d, label.1), vec![K::ZERO; self.signers.len()]);
        let (factor, blinds) =
            (Zeroizing::new(factor.times(&self.weight)), &self.positions[label.1].attempt.blinds);
        for l in 0..terms.len() {
            terms[l] = blinds[l * signer.holds(rule::EACH_BLIND) as usize].times(&factor);
        }
        terms[self.rank] = terms[self.rank].plus(&K::decode(&key[..]));
        self.put(signer, label, &mut terms, out);
        key
    }

    /// Keeps the challenge and the own point of the number at position i. False if Pick fails.
    fn pick(&mut self, signer: &Signer, coin: &[u8], i: usize) -> bool {
        let (x, keys) = (&self.positions[i], (&signer.share.group, &signer.table));
        let Some(picked) = view::picked(keys, (&self.mu, coin, &self.d), i, &x.attempt.w) else {
            return false;
        };
        self.points.extend_from_slice(&view::put_point(&signer.number(&picked.pick, &x.attempt, &x.kit)));
        self.picks.push(picked);
        true
    }

    /// Number, on the reported coin. The caller closes the list at a refusal.
    pub fn number(&mut self, signer: &Signer, coin: &[u8], out: &mut Vec<u8>) -> Result<(), Abort> {
        let (group, me, n) = (&signer.share.group, signer.share.me, self.positions.len());
        let keepers = (group.profile.terms.f + 1) * !group.profile.absent as usize;
        if coin.len() != 32 || !self.picks.is_empty() {
            return Err(Abort::Malformed);
        }
        let mut good = true;
        for i in 0..n {
            good = good && self.pick(signer, coin, i);
        }
        if !good {
            return Err(Abort::Test);
        }
        self.d = view::number(&self.d, coin, &self.picks[..n * signer.holds(rule::CHALLENGE) as usize]);
        out.reserve(32 * (self.signers.len() + keepers) + POINT * n);
        let mut gap = Zeroizing::new(self.coin.plus(&K::decode(coin)));
        if !signer.holds(rule::COIN_BLIND) {
            *gap = K::ZERO;
        }
        let (key, at) = (self.blinded(signer, (view::NUMBER, 0), &gap, out), out.len());
        out.extend_from_slice(&self.points);
        for g in 0..keepers {
            if g != self.rank {
                out.extend_from_slice(&signer.mac(&self.d, me, self.signers[g], &self.points));
            }
        }
        let end = if signer.holds(rule::WRAPPED_MACS) { out.len() } else { at + POINT * n };
        if signer.holds(rule::WRAP) {
            view::wrap(&self.d, me, &key[..], &mut out[at..end]);
        }
        (self.chain, self.wrap) = (view::chain(&self.d, me, &key[..]), *key);
        Ok(())
    }

    /// Adds the MACs toward this keeper: on the given points in b, and on the computed ones in rest.
    fn add_macs(&self, signer: &Signer, (known, b, rest): (&[usize], &[u8], &[u8]), sum: &mut Key) {
        let (p, me, each) = (&signer.share.group.profile, signer.share.me, POINT * self.positions.len());
        for i in 0..p.terms.f * signer.holds(rule::GIVEN_MACS) as usize {
            add_mac(sum, &signer.mac(&self.d, known[i + 1], me, &b[each * i..][..each]));
        }
        for i in p.terms.f + 1..p.t {
            add_mac(sum, &signer.mac(&self.d, self.signers[i], me, &rest[each * (i - p.terms.f)..][..each]));
        }
    }

    /// Whether the points, the sum of MACs and the traces hold at a keeper. b holds the points of f signers and the sum.
    fn agrees(&self, signer: &Signer, told: &[u8], b: &[u8]) -> bool {
        let (p, me, n) = (&signer.share.group.profile, signer.share.me, self.positions.len());
        let (ranks, f, each) = (view::given(p, self.rank), p.terms.f, POINT * n);
        let own = &self.points[..];
        #[cfg(feature = "lab")]
        let own = if signer.holds(rule::OWN_POINT) { own } else { &b[each * f + 32..] };
        let (mut known, mut at, mut sum) =
            (vec![me], vec![p.terms.slot::<Wide>(0)], Zeroizing::new([0u8; 32]));
        for i in 0..f {
            known.push(self.signers[ranks[i]]);
        }
        at.extend_from_slice(&view::nodes::<Wide>(p, &self.signers[f + 1..]));
        let weights = points::lagrange::<Wide>(&view::nodes::<Wide>(p, &known), &at);
        let (mut x, mut rest) =
            (Zeroizing::new(vec![[0; 8]; f + 1]), Zeroizing::new(vec![0; each * at.len()]));
        let mut values = Zeroizing::new(Vec::with_capacity(8 * n));
        extend(&weights, (own, b, n), &mut x, &mut values, &mut rest);
        self.add_macs(signer, (&known, b, &rest), &mut sum);
        let tested = if signer.holds(rule::EACH_TRACE) { told.len() } else { 8 };
        let macs = hash::same(&sum[..], &b[each * f..each * f + 32]) || !signer.holds(rule::MACS);
        macs & hash::same(&values[..tested], &told[..tested])
    }

    /// Whether the key is the own one, and the own points lie on the polynomials, which are given by their values in
    /// slot 0 and at the first f signers.
    fn meets(&self, signer: &Signer, key: &[u8], values: &[u8]) -> bool {
        let (p, n) = (&signer.share.group.profile, self.positions.len());
        let (mut nodes, mut x, mut all) =
            (vec![p.terms.slot::<Wide>(0)], Vec::new(), Vec::with_capacity(POINT * n));
        nodes.extend_from_slice(&view::nodes::<Wide>(p, &self.signers[..p.terms.f]));
        let by = points::lagrange::<Wide>(&nodes, &view::nodes::<Wide>(p, &[signer.share.me]));
        for i in 0..n * nodes.len() {
            x.push(view::take_point(&values[POINT * i..]));
        }
        for i in 0..n {
            all.extend_from_slice(&view::put_point(&view::combine(
                &by,
                &x[nodes.len() * i..][..nodes.len()],
            )));
        }
        let tested = if signer.holds(rule::EACH_TRACE) { POINT * n } else { POINT };
        #[cfg(feature = "lab")]
        let key = if signer.holds(rule::OWN_KEY) { key } else { &self.wrap };
        #[cfg(feature = "lab")]
        let all = if signer.holds(rule::OWN_POINT) { &all } else { &self.points };
        both((&self.wrap, key), (&self.points[..tested], &all[..tested]))
    }

    /// Release with absent holders.
    fn release_on(&mut self, signer: &Signer, b: &[u8], out: &mut Vec<u8>) -> Result<(), Abort> {
        let (p, n) = (&signer.share.group.profile, self.positions.len());
        let (head, each) = (p.chain as usize, POINT * (p.terms.f + 1));
        if self.picks.is_empty() || !self.told.is_empty() || b.len() != head + 32 + each * n {
            return Err(Abort::Malformed);
        }
        let (key, values) = b[head..].split_at(32);
        if !self.meets(signer, key, values) && signer.holds(rule::TRUE) {
            return Err(Abort::Test);
        }
        for i in 0..n {
            self.told.extend_from_slice(&view::trace(&view::take_point(&values[each * i..])).to_le_bytes());
        }
        self.bodies(signer, if p.chain { b[0] as usize } else { 1 }, values, out)
    }

    /// Release, on a count of bodies in a chain and the reported numbers. The caller closes the list at a refusal, and
    /// in any case if it is no chain.
    pub fn release(&mut self, signer: &Signer, b: &[u8], out: &mut Vec<u8>) -> Result<(), Abort> {
        let (p, n) = (&signer.share.group.profile, self.positions.len());
        if p.absent {
            return self.release_on(signer, b, out);
        }
        let (keeper, more, head) =
            (self.rank <= p.terms.f, !signer.holds(rule::OWN_POINT) as usize, p.chain as usize);
        let tail = if keeper { POINT * n * (p.terms.f + more) + 32 } else { 0 };
        if self.picks.is_empty() || !self.told.is_empty() || b.len() != head + 8 * n + tail {
            return Err(Abort::Malformed);
        }
        let (told, rest) = b[head..].split_at(8 * n);
        if keeper && !self.agrees(signer, told, rest) && signer.holds(rule::TRUE) {
            return Err(Abort::Test);
        }
        self.told = told.to_vec();
        self.bodies(signer, if p.chain { b[0] as usize } else { 1 }, told, out)
    }

    /// Further bodies of a chain.
    pub fn next(&mut self, signer: &Signer, b: &[u8], out: &mut Vec<u8>) -> Result<(), Abort> {
        if b.len() != 1 || self.told.is_empty() {
            return Err(Abort::Malformed);
        }
        self.bodies(signer, b[0] as usize, &[], out)
    }

    fn bodies(&mut self, signer: &Signer, count: usize, told: &[u8], out: &mut Vec<u8>) -> Result<(), Abort> {
        let (p, from, mut result) = (&signer.share.group.profile, self.keys.len(), Ok(()));
        if count == 0 || from + count > self.positions.len() {
            return Err(Abort::Malformed);
        }
        self.d = view::release(&self.d, count, &told[..told.len() * signer.holds(rule::TOLD) as usize]);
        out.reserve(count * view::body_bytes(&p.on(if p.absent { 1 } else { p.terms.slots })) + 8);
        for i in from..from + count {
            if result.is_ok() {
                result = self.body(signer, i, out);
            }
        }
        result
    }

    /// In a chain, appends the terms on the bit and gives the key for next.
    fn onward(&self, signer: &Signer, i: usize, bit: &K, out: &mut Vec<u8>) -> Option<Zeroizing<Key>> {
        if signer.share.group.profile.chain {
            Some(self.blinded(signer, (view::NEXT, i), bit, out))
        } else {
            None
        }
    }

    /// In a chain, covers the body and moves the chain.
    fn cover(&mut self, signer: &Signer, i: usize, next: &Option<Zeroizing<Key>>, body: &mut [u8]) {
        if let Some(next) = next {
            view::hide(&self.d, i, signer.share.me, &self.chain, body);
            self.chain = view::next(&self.chain, &next[..32 * signer.holds(rule::NEXT_KEY) as usize]);
        }
    }

    /// The body at position i.
    fn body(&mut self, signer: &Signer, i: usize, out: &mut Vec<u8>) -> Result<(), Abort> {
        let Some(load) = signer.load(&self.positions[i].attempt.load) else { return Err(Abort::Used) };
        let number = u64::from_le_bytes(self.told.as_chunks::<8>().0[i]);
        let (bit, start) = (Zeroizing::new(self.positions[i].kit.bit(first_cell(number))), out.len());
        let key = self.blinded(signer, (view::RELEASE, i), &bit.plus(&K::ONE), out);
        let (next, at) = (self.onward(signer, i, &bit, out), out.len());
        Signer::response(&self.picks[i].pick, &self.positions[i].attempt, &signer.loads[load], out);
        view::lock(&self.d, i, signer.share.me, &key[..], &mut out[at..]);
        self.cover(signer, i, &next, &mut out[start..]);
        self.keys.push(*key);
        Ok(())
    }

    /// Whether this is the own key for the lock of a position whose body was sent.
    pub fn shown(&self, signer: &Signer, position: usize, key: &[u8]) -> bool {
        position < self.keys.len() && (hash::same(&self.keys[position], key) || !signer.holds(rule::SHOWING))
    }
}
