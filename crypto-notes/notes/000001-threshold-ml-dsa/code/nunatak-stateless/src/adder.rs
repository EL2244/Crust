//! The dealt adder of the specification's section 7, run on a plan that is data.
//!
//! The dealer D knows the indices of the pieces of seeds A and B (A is k_E2, held by D and E1; B is k_E1, held by D
//! and E2), and both evaluators know r, the sum of the other indices and the constant. The rounding is the top kappa
//! bits of a + r, where a is the sum of A's and B's indices. D deals the carries of a, the products of each digit's
//! bits and the prefix products of its top bits as XOR shares: E1's half comes from seed A and E2's half is sent. The
//! evaluators then open masked values in exchanges, as the plan says, until they share the carry c_b into place b,
//! open it under a mask, and open each top bit under a mask of its own (the top masks eta).
//!
//! **Views.** Every draw of a round comes from seed A or B under the view V of that round (oracle::prf under the
//! stored seed, with the view as input), so a party that is asked again on a changed input answers under fresh
//! masks. D deals the products on a mask in the round in which that mask is drawn.
//!
//! **Plans.** A plan lists the widths of the digits, low first, and nodes that combine them. A node's value is the
//! pair (G, P) of the carry out of its children and of whether they propagate: G = G_last + sum over i of G_i times
//! the P of each later child. The G of each child but the last, and each child's P that is used, open at the
//! node's exchange, one after the latest exchange of a child node; products of opened values then expand into
//! the openings and products of masks that D deals. The root's G is c_b, which opens in one more exchange.
//!
//! **Shares.** Values are bitsliced: 64 coordinates share a word, and each value of the adder is one plane. A wire
//! has two halves, half 0 held by E1 and half 1 by E2; D holds both. Constant terms go to half 0. Wire 0 is zero.
use crate::oracle::{Key, View, prf};
use crate::wiped::Words;
use mldsa::Stream;
use zeroize::Zeroize;

/// A party's role in a session.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// D, who deals.
    Dealer,
    /// E1.
    First,
    /// E2.
    Second,
}

/// The place of a role: 0 for D, 1 for E1, 2 for E2.
pub fn role_place(role: Role) -> usize {
    match role {
        Role::Dealer => 0,
        Role::First => 1,
        Role::Second => 2,
    }
}

/// A plan of the adder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    /// b: the places below the output.
    pub low: usize,
    /// kappa: the bits of the output.
    pub top: usize,
    /// The widths of the digits, low first, which sum to b.
    pub digits: Vec<usize>,
    /// The nodes, each a list of children from low to high: child c is digit c if c is below the number of digits,
    /// and else node c minus that number, an earlier node. The last node is the root.
    pub nodes: Vec<Vec<usize>>,
}

/// The number of the plan of the nonce (b = 17, kappa = 3) with one exchange for each digit.
pub const NONCE_SERIAL: usize = 0;
/// The number of the plan of the commitment w (b = 15, kappa = 4) with one exchange for each digit.
pub const COMMIT_SERIAL: usize = 1;
/// The number of the plan of the nonce with two exchanges before the carry's: digits in three pairs, then the pairs.
pub const NONCE_PAIRS: usize = 2;
/// The number of the plan of the commitment with two exchanges before the carry's: the three low digits, then that
/// group and the two high digits.
pub const COMMIT_GROUPS: usize = 3;

/// The plan of a number: one of the four above, and the last for any greater number.
pub fn plan_of(which: usize) -> Plan {
    let mut nodes = Vec::new();
    if which == NONCE_SERIAL {
        nodes.push([0, 1].to_vec());
        nodes.push([6, 2].to_vec());
        nodes.push([7, 3].to_vec());
        nodes.push([8, 4].to_vec());
        nodes.push([9, 5].to_vec());
        Plan { low: 17, top: 3, digits: [2, 3, 3, 3, 3, 3].to_vec(), nodes }
    } else if which == COMMIT_SERIAL {
        nodes.push([0, 1].to_vec());
        nodes.push([5, 2].to_vec());
        nodes.push([6, 3].to_vec());
        nodes.push([7, 4].to_vec());
        Plan { low: 15, top: 4, digits: [3, 3, 3, 3, 3].to_vec(), nodes }
    } else if which == NONCE_PAIRS {
        nodes.push([0, 1].to_vec());
        nodes.push([2, 3].to_vec());
        nodes.push([4, 5].to_vec());
        nodes.push([6, 7, 8].to_vec());
        Plan { low: 17, top: 3, digits: [2, 3, 3, 3, 3, 3].to_vec(), nodes }
    } else {
        nodes.push([0, 1, 2].to_vec());
        nodes.push([5, 3, 4].to_vec());
        Plan { low: 15, top: 4, digits: [3, 3, 3, 3, 3].to_vec(), nodes }
    }
}

impl Plan {
    /// The bits of an index: b + kappa.
    pub fn width(&self) -> usize {
        self.low + self.top
    }

    /// The exchange of each node: one after the latest exchange of its child nodes (digits count as 0).
    pub fn node_exchanges(&self) -> Vec<usize> {
        let nd = self.digits.len();
        let mut ex = vec![0usize; self.nodes.len()];
        for k in 0..self.nodes.len() {
            let mut latest = 0;
            for i in 0..self.nodes[k].len() {
                let c = self.nodes[k][i];
                if c >= nd && ex[c - nd] > latest {
                    latest = ex[c - nd];
                }
            }
            let next = latest + 1;
            ex[k] = next;
        }
        ex
    }

    /// The exchanges in all: those of the nodes, and one more that opens the carry into place b.
    pub fn exchanges(&self) -> usize {
        let ex = self.node_exchanges();
        ex[ex.len() - 1] + 1
    }

    /// Whether each child value (digits first, then nodes) needs its P: a child other than the first of its node
    /// does, and so does every child of a node whose own P is needed. The root's P is never needed.
    pub fn needs_p(&self) -> Vec<bool> {
        let nd = self.digits.len();
        let mut need = vec![false; nd + self.nodes.len()];
        for step in 0..self.nodes.len() {
            let k = self.nodes.len() - 1 - step;
            for i in 0..self.nodes[k].len() {
                need[self.nodes[k][i]] = i > 0 || need[nd + k];
            }
        }
        need
    }

    /// The place of the lowest bit of each digit.
    pub fn places(&self) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.digits.len());
        let mut p = 0;
        for d in 0..self.digits.len() {
            out.push(p);
            p += self.digits[d];
        }
        out
    }

    /// Whether the plan is well formed: digits of 1 to 3 places summing to b, nodes of two to four children that
    /// come before them, each child used once, a root that covers every digit, and 2 to 4 bits of output.
    #[cfg(test)]
    fn valid(&self) -> bool {
        let nd = self.digits.len();
        let mut ok = !self.nodes.is_empty();
        let mut sum = 0;
        for d in 0..nd {
            if self.digits[d] == 0 || self.digits[d] > 3 {
                ok = false;
            } else {
                sum += self.digits[d];
            }
        }
        let mut used = vec![false; nd + self.nodes.len()];
        for k in 0..self.nodes.len() {
            if ok {
                ok = mark_children(&self.nodes[k], nd + k, &mut used);
            }
        }
        if !ok {
            return false;
        }
        let mut all = true;
        for c in 0..nd + self.nodes.len() - 1 {
            all = all && used[c];
        }
        sum == self.low && all && self.top >= 2 && self.top <= 4
    }
}

/// Marks the children of one node as used. It gives false unless there are two to four, each below the node's own
/// number and not used before.
#[cfg(test)]
fn mark_children(children: &[usize], own: usize, used: &mut [bool]) -> bool {
    let mut ok = children.len() >= 2 && children.len() <= 4;
    for i in 0..children.len() {
        let c = children[i];
        if ok {
            if c >= own || used[c] {
                ok = false;
            } else {
                used[c] = true;
            }
        }
    }
    ok
}

/// A shared bit for each coordinate: half 0 held by E1, half 1 by E2, both by D. A half that the party lacks is
/// empty.
pub struct Wire {
    /// The halves.
    pub half: [Vec<u64>; 2],
}

impl Drop for Wire {
    fn drop(&mut self) {
        self.half[0].zeroize();
        self.half[1].zeroize();
    }
}

/// A value that is linear in wires: the sum of each wire times a coefficient, plus a constant. Coefficients and
/// constant are known to the evaluators, and would show r to the dealer, who holds the wires alone.
#[derive(Clone)]
pub struct Lin {
    /// The wires.
    pub wires: Vec<usize>,
    /// One coefficient plane for each wire.
    pub coefs: Vec<Vec<u64>>,
    /// The constant plane.
    pub constant: Vec<u64>,
}

impl Drop for Lin {
    fn drop(&mut self) {
        self.coefs.zeroize();
        self.constant.zeroize();
    }
}

/// One side of the relations of one proof, in order: each relation says that the sum of the products of its
/// factors with the other side's, plus both linear parts, is zero. A side's relation lists the factors that one
/// verifier knows.
#[derive(Default)]
pub struct Rel {
    /// The number of products of each relation.
    pub products: Vec<u32>,
    /// The factors, relation after relation.
    pub factors: Vec<Vec<u64>>,
    /// The linear part of each relation.
    pub linear: Vec<Vec<u64>>,
}

impl Rel {
    /// Appends a relation. The factors move in, so that no copy of them is left unwiped.
    fn push(&mut self, mut factors: Vec<Vec<u64>>, linear: Vec<u64>) {
        self.products.push(factors.len() as u32);
        for i in 0..factors.len() {
            self.factors.push(core::mem::take(&mut factors[i]));
        }
        self.linear.push(linear);
    }
}

impl Drop for Rel {
    fn drop(&mut self) {
        for i in 0..self.factors.len() {
            self.factors[i].zeroize();
        }
        for i in 0..self.linear.len() {
            self.linear[i].zeroize();
        }
    }
}

/// The two halves of an operand of a deal.
struct Halves([Vec<u64>; 2]);

impl Drop for Halves {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

/// Working planes.
struct Planes(Vec<Vec<u64>>);

impl Drop for Planes {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

/// Opened values, each with its mask.
struct Opened(Vec<(Vec<u64>, usize)>);

impl Drop for Opened {
    fn drop(&mut self) {
        wipe_opened(&mut self.0);
    }
}

/// Room for the planes that D deals in one round: more than round 0 takes, which deals the most.
const DEALT: usize = 48;
/// Room for the planes that open at one exchange, or at the top.
const OPENED: usize = 12;

/// The proofs: the dealer's, E1's and E2's.
pub const DEALER: usize = 0;
/// E1's proof.
pub const FIRST: usize = 1;
/// E2's proof.
pub const SECOND: usize = 2;

/// x XOR y, word by word.
fn xor(x: &[u64], y: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; x.len()];
    for w in 0..x.len() {
        out[w] = x[w] ^ y[w];
    }
    out
}

/// x AND y, word by word.
fn and(x: &[u64], y: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; x.len()];
    for w in 0..x.len() {
        out[w] = x[w] & y[w];
    }
    out
}

/// The linear part of the relation on a message of half h: half 0 holds the constant, which comes off.
fn linear_part(h: usize, message: &[u64], constant: &[u64]) -> Vec<u64> {
    if h == 0 { xor(message, constant) } else { message.to_vec() }
}

/// The wires of list that the bits of s choose, in increasing order, so that one set of masks has one name.
fn chosen(list: &[usize], s: usize) -> Vec<usize> {
    let mut set = Vec::new();
    for i in 0..list.len() {
        if (s >> i) & 1 == 1 {
            set.push(list[i]);
        }
    }
    for i in 1..set.len() {
        sink(&mut set, i);
    }
    set
}

/// Moves entry i down among the sorted entries before it, to its place.
fn sink(set: &mut [usize], i: usize) {
    for step in 0..i {
        let j = i - step;
        let (before, after) = (set[j - 1], set[j]);
        if before > after {
            set[j - 1] = after;
            set[j] = before;
        }
    }
}

/// A digit's test on the sum of its two values, as a bit: whether it propagates a carry, or whether it makes one.
fn digit_test(sum: usize, size: usize, propagate: bool) -> u8 {
    let mut bit = 0;
    if (propagate && sum == size - 1) || (!propagate && sum >= size) {
        bit = 1;
    }
    bit
}

/// The algebraic normal form of a digit's test: entry 8 rho + s is the coefficient of the monomial of the bits
/// in s when r's digit is rho. The test is [a + rho >= 2^width] for a generate, [a + rho = 2^width - 1] for a
/// propagate.
fn normal_form(width: usize, propagate: bool) -> [u8; 64] {
    let size = 1usize << width;
    let mut t = [0u8; 64];
    for rho in 0..size {
        for a in 0..size {
            t[8 * rho + a] = digit_test(a + rho, size, propagate);
        }
        for i in 0..width {
            for a in 0..size {
                if (a >> i) & 1 == 1 {
                    t[8 * rho + a] ^= t[8 * rho + (a ^ (1 << i))];
                }
            }
        }
    }
    t
}

/// One party's side of the adder for one session side (the nonce or the commitment).
pub struct Adder {
    plan: Plan,
    role: Role,
    words: usize,
    seed_a: Key,
    seed_b: Key,
    stream_a: Stream,
    stream_b: Stream,
    /// The wires; wire 0 is zero.
    pub wires: Vec<Wire>,
    /// Index bits of A (D and E1) and of B (D and E2), and r (the evaluators): one plane a place.
    index_a: Vec<Vec<u64>>,
    index_b: Vec<Vec<u64>>,
    r: Vec<Vec<u64>>,
    /// Wires of the bits of a.
    a: Vec<usize>,
    /// Wires of the monomials of each digit, by the set of bits (0 unused).
    mono: Vec<Vec<usize>>,
    /// Wires of the prefix products of the top bits of a: pre[i] is a_b ... a_(b + i - 1), for i from 1.
    pre: Vec<usize>,
    /// G and P of each digit, then of each node, once known.
    g: Vec<Lin>,
    p: Vec<Lin>,
    /// Mask products dealt so far: the sorted masks and the wire.
    products: Vec<(Vec<usize>, usize)>,
    /// The openings of the current exchange: the value, its mask, and this evaluator's message.
    pending: Vec<(Lin, usize, Words)>,
    /// The opened values of each exchange, with their masks, in order.
    opened: Vec<Vec<(Vec<u64>, usize)>>,
    /// The mask of the carry into place b, and the products pre[i] m of the top.
    carry_mask: usize,
    top_products: Vec<usize>,
    /// The masks eta of the top bits, and the top openings.
    eta: Vec<usize>,
    top_open: Vec<Vec<u64>>,
    /// D's halves for E2, to send; E2's halves from D, and the place of the next.
    out: Vec<u64>,
    inbox: Words,
    at: usize,
    /// The relations of the three proofs, side 0 for the first verifier and side 1 for the second.
    pub rel: [[Rel; 2]; 3],
    /// Set when a message was too short or too long.
    pub malformed: bool,
    /// A test's lie: D deals a product of the last exchange false, and goes on from it.
    #[cfg(feature = "cheat")]
    pub false_deal: bool,
}

impl Drop for Adder {
    fn drop(&mut self) {
        self.seed_a.zeroize();
        self.seed_b.zeroize();
        for i in 0..self.index_a.len() {
            self.index_a[i].zeroize();
        }
        for i in 0..self.index_b.len() {
            self.index_b[i].zeroize();
        }
        self.r.zeroize();
        self.top_open.zeroize();
        for i in 0..self.opened.len() {
            wipe_opened(&mut self.opened[i]);
        }
        self.out.zeroize();
    }
}

/// Wipes the planes of the values opened at one exchange.
fn wipe_opened(values: &mut [(Vec<u64>, usize)]) {
    for i in 0..values.len() {
        values[i].0.zeroize();
    }
}

impl Adder {
    /// A party's adder for words times 64 coordinates. D passes index planes of A and B, E1 those of A and r, E2
    /// those of B and r; planes that the role lacks are empty. Seeds A and B are the stored seeds k_E2 and k_E1
    /// (zero where the role lacks them).
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        which: usize,
        role: Role,
        words: usize,
        seed_a: Key,
        seed_b: Key,
        index_a: Vec<Vec<u64>>,
        index_b: Vec<Vec<u64>>,
        r: Vec<Vec<u64>>,
    ) -> Adder {
        let zero = Wire { half: [vec![0u64; words], vec![0u64; words]] };
        let stream_a = prf(&seed_a, b"adder", &[]);
        let stream_b = prf(&seed_b, b"adder", &[]);
        Adder {
            plan: plan_of(which),
            role,
            words,
            seed_a,
            seed_b,
            stream_a,
            stream_b,
            wires: vec![zero],
            index_a,
            index_b,
            r,
            a: Vec::new(),
            mono: Vec::new(),
            pre: Vec::new(),
            g: Vec::new(),
            p: Vec::new(),
            products: Vec::new(),
            pending: Vec::new(),
            opened: Vec::new(),
            carry_mask: 0,
            top_products: Vec::new(),
            eta: Vec::new(),
            top_open: Vec::new(),
            out: Vec::with_capacity(DEALT * words),
            inbox: Words(Vec::new()),
            at: 0,
            rel: Default::default(),
            malformed: false,
            #[cfg(feature = "cheat")]
            false_deal: false,
        }
    }

    /// The plan.
    pub fn plan(&self) -> &Plan {
        &self.plan
    }

    /// Whether this role holds half h.
    fn holds(&self, h: usize) -> bool {
        match self.role {
            Role::Dealer => true,
            Role::First => h == 0,
            Role::Second => h == 1,
        }
    }

    /// Starts the draws of a round under its view.
    pub fn key(&mut self, view: &View) {
        self.stream_a = prf(&self.seed_a, b"adder", view);
        self.stream_b = prf(&self.seed_b, b"adder", view);
    }

    fn draw(stream: &mut Stream, words: usize) -> Vec<u64> {
        let mut out = vec![0u64; words];
        let mut b = [0u8; 8];
        for w in 0..words {
            stream.squeeze(&mut b);
            out[w] = u64::from_le_bytes(b);
        }
        out
    }

    fn empty(&self) -> Vec<u64> {
        Vec::new()
    }

    fn push_wire(&mut self, half0: Vec<u64>, half1: Vec<u64>) -> usize {
        self.wires.push(Wire { half: [half0, half1] });
        self.wires.len() - 1
    }

    /// A new mask: half 0 from seed A, half 1 from seed B.
    fn mask(&mut self) -> usize {
        let h0 = if self.holds(0) { Adder::draw(&mut self.stream_a, self.words) } else { self.empty() };
        let h1 = if self.holds(1) { Adder::draw(&mut self.stream_b, self.words) } else { self.empty() };
        self.push_wire(h0, h1)
    }

    /// The halves of a wire that this role holds, XORed with another's: for the operands of a deal.
    fn halves(&self, x: usize, y: usize) -> Halves {
        let h0 =
            if self.holds(0) { xor(&self.wires[x].half[0], &self.wires[y].half[0]) } else { self.empty() };
        let h1 =
            if self.holds(1) { xor(&self.wires[x].half[1], &self.wires[y].half[1]) } else { self.empty() };
        Halves([h0, h1])
    }

    /// Deals x = y z + lin. E1's half comes from seed A, and D sends E2's half. Records the relation of D's proof.
    fn deal(&mut self, y: &[Vec<u64>; 2], z: &[Vec<u64>; 2], lin: &[Vec<u64>; 2]) -> usize {
        let x1 = if self.holds(0) { Adder::draw(&mut self.stream_a, self.words) } else { self.empty() };
        let mut x2 = self.empty();
        if self.role == Role::Dealer {
            x2 = vec![0u64; self.words];
            for w in 0..self.words {
                let value = ((y[0][w] ^ y[1][w]) & (z[0][w] ^ z[1][w])) ^ lin[0][w] ^ lin[1][w];
                x2[w] = value ^ x1[w];
                self.out.push(x2[w]);
            }
            #[cfg(feature = "cheat")]
            self.deal_falsely(&mut x2);
        }
        if self.role == Role::Second {
            x2 = self.take();
        }
        if self.holds(0) {
            let product = Words(and(&y[0], &z[0]));
            let sum = Words(xor(&product.0, &lin[0]));
            let linear = xor(&sum.0, &x1);
            self.rel[DEALER][0].push(vec![y[0].clone(), z[0].clone()], linear);
        }
        if self.holds(1) {
            let product = Words(and(&y[1], &z[1]));
            let sum = Words(xor(&product.0, &lin[1]));
            let linear = xor(&sum.0, &x2);
            self.rel[DEALER][1].push(vec![z[1].clone(), y[1].clone()], linear);
        }
        self.push_wire(x1, x2)
    }

    /// A test's lie on the first value dealt at the last exchange: its first word is flipped, in D's copy and in the
    /// message to E2 alike.
    #[cfg(feature = "cheat")]
    fn deal_falsely(&mut self, x2: &mut [u64]) {
        if self.false_deal && self.opened.len() + 1 == self.plan.exchanges() {
            self.false_deal = false;
            x2[0] = !x2[0];
            let at = self.out.len() - self.words;
            self.out[at] = x2[0];
        }
    }

    /// E2's next dealt plane from the inbox, or zeros and the mark malformed if the inbox is short.
    fn take(&mut self) -> Vec<u64> {
        let mut out = vec![0u64; self.words];
        if self.at + self.words > self.inbox.0.len() {
            self.malformed = true;
            return out;
        }
        for w in 0..self.words {
            out[w] = self.inbox.0[self.at + w];
        }
        self.at += self.words;
        out
    }

    /// The product of two wires, dealt.
    fn product(&mut self, y: usize, z: usize) -> usize {
        let yh = self.halves(y, 0);
        let zh = self.halves(z, 0);
        let lin = self.halves(0, 0);
        self.deal(&yh.0, &zh.0, &lin.0)
    }

    /// Gives D's halves for E2 so far, and empties the queue.
    pub fn dealt(&mut self) -> Vec<u64> {
        let mut out = Vec::with_capacity(DEALT * self.words);
        core::mem::swap(&mut out, &mut self.out);
        out
    }

    /// E2 takes D's halves of a round. Anything left over from the last round is malformed.
    pub fn receive(&mut self, words: Vec<u64>) {
        if self.at != self.inbox.0.len() {
            self.malformed = true;
        }
        self.inbox = Words(words);
        self.at = 0;
    }

    /// Whether E2 used every dealt plane that it received.
    pub fn all_taken(&self) -> bool {
        self.at == self.inbox.0.len()
    }

    /// Round 0: D deals the carries of a = A + B, the products of each digit's bits and the prefix products of the
    /// top bits, under the first view. E1 draws its halves, and E2 takes its halves from D's message.
    pub fn deal_round(&mut self, view: &View) {
        self.key(view);
        let width = self.plan.width();
        let mut carry = 0usize;
        for i in 0..width {
            // a_i = A_i + B_i + k_i, with the carry k_i dealt (k_0 = 0).
            let h0 =
                if self.holds(0) { xor(&self.index_a[i], &self.wires[carry].half[0]) } else { self.empty() };
            let h1 =
                if self.holds(1) { xor(&self.index_b[i], &self.wires[carry].half[1]) } else { self.empty() };
            let ai = self.push_wire(h0, h1);
            self.a.push(ai);
            if i + 1 < width {
                // k_(i+1) = maj(A_i, B_i, k_i) = (A_i + k_i)(B_i + k_i) + k_i.
                let y0 = if self.holds(0) {
                    xor(&self.index_a[i], &self.wires[carry].half[0])
                } else {
                    self.empty()
                };
                let y1 = if self.holds(1) { self.wires[carry].half[1].clone() } else { self.empty() };
                let z0 = if self.holds(0) { self.wires[carry].half[0].clone() } else { self.empty() };
                let z1 = if self.holds(1) {
                    xor(&self.index_b[i], &self.wires[carry].half[1])
                } else {
                    self.empty()
                };
                let lin = self.halves(carry, 0);
                let (y, z) = (Halves([y0, y1]), Halves([z0, z1]));
                carry = self.deal(&y.0, &z.0, &lin.0);
            }
        }
        let places = self.plan.places();
        for d in 0..self.plan.digits.len() {
            let size = 1usize << self.plan.digits[d];
            let mut m = vec![0usize; size];
            for s in 1..size {
                let low = s & s.wrapping_neg();
                if s == low {
                    m[s] = self.a[places[d] + (low as u64).trailing_zeros() as usize];
                } else {
                    m[s] = self.product(m[low], m[s ^ low]);
                }
            }
            self.mono.push(m);
        }
        let b = self.plan.low;
        self.pre = vec![0, self.a[b]];
        for i in 2..self.plan.top {
            let next = self.product(self.a[b + i - 1], self.pre[i - 1]);
            self.pre.push(next);
        }
        self.digit_values();
    }

    /// G and P of each digit, as linear values of its monomials with coefficients that r's digit gives. The
    /// places of the nodes stay empty until their exchanges.
    fn digit_values(&mut self) {
        let places = self.plan.places();
        for d in 0..self.plan.digits.len() {
            let width = self.plan.digits[d];
            let generate = self.digit_value(d, places[d], width, false);
            let propagate = self.digit_value(d, places[d], width, true);
            self.g.push(generate);
            self.p.push(propagate);
        }
        for _ in 0..self.plan.nodes.len() {
            self.g.push(Lin { wires: Vec::new(), coefs: Vec::new(), constant: Vec::new() });
            self.p.push(Lin { wires: Vec::new(), coefs: Vec::new(), constant: Vec::new() });
        }
    }

    fn digit_value(&self, d: usize, place: usize, width: usize, propagate: bool) -> Lin {
        let size = 1usize << width;
        let mut wires = Vec::with_capacity(size - 1);
        for s in 1..size {
            wires.push(self.mono[d][s]);
        }
        if self.role == Role::Dealer {
            return Lin { wires, coefs: Vec::new(), constant: Vec::new() };
        }
        let table = normal_form(width, propagate);
        let mut coefs = Planes(vec![vec![0u64; self.words]; size]);
        for w in 0..self.words {
            for rho in 0..size {
                let mut equal = !0u64;
                for j in 0..width {
                    let bit = self.r[place + j][w];
                    equal &= if (rho >> j) & 1 == 1 { bit } else { !bit };
                }
                for s in 0..size {
                    if table[8 * rho + s] == 1 {
                        coefs.0[s][w] ^= equal;
                    }
                }
            }
        }
        let constant = coefs.0[0].clone();
        let mut out = Vec::with_capacity(size - 1);
        for s in 1..size {
            out.push(coefs.0[s].clone());
        }
        Lin { wires, coefs: out, constant }
    }

    /// The openings of node k: (child place in the node, true for its P), G first.
    fn openings_of(&self, k: usize, need: &[bool]) -> Vec<(usize, bool)> {
        let nd = self.plan.digits.len();
        let children = self.plan.nodes[k].clone();
        let last = children.len() - 1;
        let mut out = Vec::new();
        for i in 0..last {
            out.push((i, false));
        }
        for i in 0..children.len() {
            if i > 0 || need[nd + k] {
                out.push((i, true));
            }
        }
        out
    }

    /// This evaluator's share of a linear value: half h of each wire times its coefficient, and the constant in
    /// half 0.
    fn share(&self, value: &Lin, h: usize) -> Vec<u64> {
        let mut out = if h == 0 { value.constant.clone() } else { vec![0u64; self.words] };
        for t in 0..value.wires.len() {
            let half = &self.wires[value.wires[t]].half[h];
            let coef = &value.coefs[t];
            for w in 0..self.words {
                out[w] ^= half[w] & coef[w];
            }
        }
        out
    }

    /// Opens a value under a new mask: records the relations, and gives this evaluator's message (empty for D).
    fn say(&mut self, value: Lin) -> Vec<u64> {
        let m = self.mask();
        let mut message = Vec::new();
        for h in 0..2 {
            if self.holds(h) {
                message = self.say_half(&value, m, h);
            }
        }
        self.pending.push((value, m, Words(message.clone())));
        message
    }

    /// Records the relations of half h of an opening under mask m, and gives the message of that half (empty for D).
    fn say_half(&mut self, value: &Lin, m: usize, h: usize) -> Vec<u64> {
        let mut factors = Vec::with_capacity(value.wires.len());
        for t in 0..value.wires.len() {
            factors.push(self.wires[value.wires[t]].half[h].clone());
        }
        let mask = self.wires[m].half[h].clone();
        self.rel[FIRST + h][0].push(factors, mask);
        if self.role == Role::Dealer {
            return Vec::new();
        }
        let own = self.masked_share(value, m, h);
        let linear = linear_part(h, &own, &value.constant);
        self.rel[FIRST + h][1].push(value.coefs.clone(), linear);
        own
    }

    /// This evaluator's share of a value plus its half of mask m.
    fn masked_share(&self, value: &Lin, m: usize, h: usize) -> Vec<u64> {
        let mut own = self.share(value, h);
        for w in 0..self.words {
            let mask = self.wires[m].half[h][w];
            own[w] ^= mask;
        }
        own
    }

    /// The values that open at exchange e (from 1), with their masks drawn under the round's view. An evaluator
    /// gives its messages, one plane each, in order; D gives none.
    pub fn open(&mut self, e: usize, view: &View) -> Vec<u64> {
        self.key(view);
        self.pending = Vec::new();
        let mut out = Vec::with_capacity(OPENED * self.words);
        let need = self.plan.needs_p();
        let nd = self.plan.digits.len();
        if e == self.plan.exchanges() {
            let root = self.g[nd + self.plan.nodes.len() - 1].clone();
            let message = Words(self.say(root));
            self.carry_mask = self.pending[0].1;
            out.extend_from_slice(&message.0);
            return out;
        }
        let ex = self.plan.node_exchanges();
        for k in 0..self.plan.nodes.len() {
            if ex[k] == e {
                self.open_node(k, &need, &mut out);
            }
        }
        out
    }

    /// Opens the children's values that node k needs, and appends this evaluator's messages.
    fn open_node(&mut self, k: usize, need: &[bool], out: &mut Vec<u64>) {
        let list = self.openings_of(k, need);
        for j in 0..list.len() {
            let child = self.plan.nodes[k][list[j].0];
            let value = if list[j].1 { self.p[child].clone() } else { self.g[child].clone() };
            let message = Words(self.say(value));
            out.extend_from_slice(&message.0);
        }
    }

    /// The masks of the openings of exchange e, sorted into the lists that each product of node k multiplies.
    fn product_lists(&self, k: usize, masks: &[usize]) -> Vec<Vec<usize>> {
        let need = self.plan.needs_p();
        let list = self.openings_of(k, &need);
        let children = self.plan.nodes[k].clone();
        let last = children.len() - 1;
        let mut out = Vec::new();
        // G: for each i below last, the G of child i and the P of each later child.
        for i in 0..last {
            let mut ops = Vec::new();
            for j in 0..list.len() {
                if (list[j].0 == i && !list[j].1) || (list[j].0 > i && list[j].1) {
                    ops.push(masks[j]);
                }
            }
            out.push(ops);
        }
        let nd = self.plan.digits.len();
        if need[nd + k] {
            let mut ops = Vec::new();
            for j in 0..list.len() {
                if list[j].1 {
                    ops.push(masks[j]);
                }
            }
            out.push(ops);
        }
        out
    }

    /// The dealt product of a sorted list of at least two masks, dealing it and its prefixes if new.
    fn mask_product(&mut self, set: &[usize]) -> usize {
        let found = self.product_place(set);
        if found < self.products.len() {
            return self.products[found].1;
        }
        let n = set.len();
        let head = if n == 2 { set[0] } else { self.mask_product(&set[..n - 1]) };
        let wire = self.product(head, set[n - 1]);
        self.products.push((set.to_vec(), wire));
        wire
    }

    /// The place of the first dealt product of a set of masks, or the number of dealt products if there is none.
    fn product_place(&self, set: &[usize]) -> usize {
        let count = self.products.len();
        let mut found = count;
        for i in 0..count {
            if found == count && self.products[i].0 == set {
                found = i;
            }
        }
        found
    }

    /// The masks of the pending openings, in order.
    fn pending_masks(&self) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.pending.len());
        for i in 0..self.pending.len() {
            out.push(self.pending[i].1);
        }
        out
    }

    /// D deals the products on the masks of exchange e, and E1 and E2 take their halves, in one order: node by
    /// node, product by product, and for each product every set of two or more of its masks, by increasing bit
    /// pattern. At the last exchange they are the products of the top's prefixes with the carry's mask.
    pub fn deal_products(&mut self, e: usize) {
        if e == self.plan.exchanges() {
            let m = self.carry_mask;
            self.top_products = vec![0];
            for i in 1..self.plan.top {
                let wire = self.product(self.pre[i], m);
                self.top_products.push(wire);
            }
            return;
        }
        let masks = self.pending_masks();
        let ex = self.plan.node_exchanges();
        let mut at = 0;
        for k in 0..self.plan.nodes.len() {
            if ex[k] == e {
                at += self.deal_node(k, &masks, at);
            }
        }
    }

    /// Deals the products on the masks of node k, which start at place at, and gives their number.
    fn deal_node(&mut self, k: usize, masks: &[usize], at: usize) -> usize {
        let need = self.plan.needs_p();
        let count = self.openings_of(k, &need).len();
        let lists = self.product_lists(k, &masks[at..at + count]);
        for l in 0..lists.len() {
            self.deal_sets(&lists[l]);
        }
        count
    }

    /// Deals the product of every set of two or more of the masks of one product, by increasing bit pattern.
    fn deal_sets(&mut self, ops: &[usize]) {
        for s in 1..(1usize << ops.len()) {
            let set = chosen(ops, s);
            if set.len() >= 2 {
                self.mask_product(&set);
            }
        }
    }

    /// The product of opened values (e_i + m_i), expanded: for each set S of the masks, the product of the masks in
    /// S (dealt) times the product of the other openings. The dealer gets the wires alone.
    fn expand(&mut self, ops: &[(Vec<u64>, usize)]) -> Lin {
        let n = ops.len();
        let mut wires = Vec::new();
        let mut coefs = Vec::new();
        let dealer = self.role == Role::Dealer;
        let mut constant = if dealer { Vec::new() } else { vec![!0u64; self.words] };
        if !dealer {
            for i in 0..n {
                let last = Words(constant);
                constant = and(&last.0, &ops[i].0);
            }
        }
        let mut masks = Vec::with_capacity(n);
        for i in 0..n {
            masks.push(ops[i].1);
        }
        for s in 1..(1usize << n) {
            let set = chosen(&masks, s);
            let wire = if set.len() == 1 { set[0] } else { self.mask_product(&set) };
            wires.push(wire);
            if !dealer {
                let mut coef = vec![!0u64; self.words];
                for i in 0..n {
                    if (s >> i) & 1 == 0 {
                        let last = Words(coef);
                        coef = and(&last.0, &ops[i].0);
                    }
                }
                coefs.push(coef);
            }
        }
        Lin { wires, coefs, constant }
    }

    /// a + b for linear values.
    fn sum(&self, x: &Lin, y: &Lin) -> Lin {
        let mut wires = x.wires.clone();
        wires.extend_from_slice(&y.wires);
        let mut coefs = x.coefs.clone();
        for i in 0..y.coefs.len() {
            coefs.push(y.coefs[i].clone());
        }
        let constant = if self.role == Role::Dealer { Vec::new() } else { xor(&x.constant, &y.constant) };
        Lin { wires, coefs, constant }
    }

    /// E1 and E2 take the other's messages of exchange e and learn each opened value. D passes an empty list.
    /// Then all compute the G and P of the nodes of exchange e. It gives false on a message of the wrong length.
    pub fn hear(&mut self, e: usize, other: &[u64]) -> bool {
        let count = self.pending.len();
        let dealer = self.role == Role::Dealer;
        if !dealer && other.len() != count * self.words {
            return false;
        }
        let mut values = Opened(Vec::with_capacity(count));
        for j in 0..count {
            let mut value = Vec::new();
            if !dealer {
                let theirs = &other[j * self.words..(j + 1) * self.words];
                value = xor(&self.pending[j].2.0, theirs);
                let h = if self.role == Role::First { 1 } else { 0 };
                let linear = if h == 0 { xor(theirs, &self.pending[j].0.constant) } else { theirs.to_vec() };
                let coefs = self.pending[j].0.coefs.clone();
                self.rel[FIRST + h][1].push(coefs, linear);
            }
            values.0.push((value, self.pending[j].1));
        }
        self.opened.push(values.0.clone());
        if e == self.plan.exchanges() {
            return true;
        }
        let need = self.plan.needs_p();
        let ex = self.plan.node_exchanges();
        let mut at = 0;
        for k in 0..self.plan.nodes.len() {
            if ex[k] == e {
                at += self.combine_node(k, &need, &values.0, at);
            }
        }
        true
    }

    /// The G and P of node k from its opened values, which start at place at. It gives their number.
    fn combine_node(&mut self, k: usize, need: &[bool], values: &[(Vec<u64>, usize)], at: usize) -> usize {
        let nd = self.plan.digits.len();
        let list = self.openings_of(k, need);
        let children = self.plan.nodes[k].clone();
        let last = children.len() - 1;
        let mut g = self.g[children[last]].clone();
        for i in 0..last {
            let mut ops = Opened(Vec::new());
            for j in 0..list.len() {
                if (list[j].0 == i && !list[j].1) || (list[j].0 > i && list[j].1) {
                    ops.0.push(values[at + j].clone());
                }
            }
            let term = self.expand(&ops.0);
            g = self.sum(&g, &term);
        }
        let mut p = Lin { wires: Vec::new(), coefs: Vec::new(), constant: Vec::new() };
        if need[nd + k] {
            let mut ops = Opened(Vec::new());
            for j in 0..list.len() {
                if list[j].1 {
                    ops.0.push(values[at + j].clone());
                }
            }
            p = self.expand(&ops.0);
        }
        self.g[nd + k] = g;
        self.p[nd + k] = p;
        list.len()
    }

    /// The top bits under masks eta, drawn under the view of the round of the proofs: bit i of a_top + c_b is
    /// a_(b + i) + pre_i (e + m), with e the opened carry and m its mask. An evaluator gives its messages.
    pub fn top(&mut self, view: &View) -> Vec<u64> {
        self.key(view);
        self.pending = Vec::new();
        let b = self.plan.low;
        let ones = vec![!0u64; self.words];
        let dealer = self.role == Role::Dealer;
        let last = self.opened.len() - 1;
        let e = Words(if dealer { Vec::new() } else { self.opened[last][0].0.clone() });
        let mut out = Vec::with_capacity(OPENED * self.words);
        for i in 0..self.plan.top {
            let value = if i == 0 {
                let coefs = if dealer { Vec::new() } else { vec![ones.clone(), ones.clone()] };
                let constant = if dealer { Vec::new() } else { e.0.clone() };
                Lin { wires: vec![self.a[b], self.carry_mask], coefs, constant }
            } else {
                let coefs = if dealer { Vec::new() } else { vec![ones.clone(), e.0.clone(), ones.clone()] };
                let constant = if dealer { Vec::new() } else { vec![0u64; self.words] };
                Lin { wires: vec![self.a[b + i], self.pre[i], self.top_products[i]], coefs, constant }
            };
            let message = Words(self.say(value));
            out.extend_from_slice(&message.0);
        }
        self.eta = self.pending_masks();
        out
    }

    /// E1 and E2 take the other's top messages; it gives false on a wrong length.
    pub fn hear_top(&mut self, other: &[u64]) -> bool {
        let count = self.pending.len();
        if other.len() != count * self.words {
            return false;
        }
        let h = if self.role == Role::First { 1 } else { 0 };
        self.top_open = Vec::with_capacity(count);
        for j in 0..count {
            let theirs = &other[j * self.words..(j + 1) * self.words];
            self.top_open.push(xor(&self.pending[j].2.0, theirs));
            let linear = if h == 0 { xor(theirs, &self.pending[j].0.constant) } else { theirs.to_vec() };
            let coefs = self.pending[j].0.coefs.clone();
            self.rel[FIRST + h][1].push(coefs, linear);
        }
        true
    }

    /// This evaluator's halves of the masks eta, plane after plane.
    pub fn eta_halves(&self) -> Vec<u64> {
        let h = if self.role == Role::First { 0 } else { 1 };
        let mut out = Vec::with_capacity(OPENED * self.words);
        for i in 0..self.eta.len() {
            out.extend_from_slice(&self.wires[self.eta[i]].half[h]);
        }
        out
    }

    /// D's copy of one evaluator's halves of eta (0 for E1, 1 for E2), for its MAC.
    pub fn eta_of(&self, h: usize) -> Vec<u64> {
        let mut out = Vec::with_capacity(OPENED * self.words);
        for i in 0..self.eta.len() {
            out.extend_from_slice(&self.wires[self.eta[i]].half[h]);
        }
        out
    }

    /// The rounding of each coordinate after the other's halves of eta: the top bits plus the top of r.
    pub fn output(&self, other_eta: &[u64]) -> Option<Vec<u32>> {
        let top = self.plan.top;
        if other_eta.len() != top * self.words || self.top_open.len() != top {
            return None;
        }
        let h = if self.role == Role::First { 0 } else { 1 };
        let b = self.plan.low;
        let mut out = vec![0u32; 64 * self.words];
        for i in 0..top {
            let own = &self.wires[self.eta[i]].half[h];
            for w in 0..self.words {
                let bits = self.top_open[i][w] ^ own[w] ^ other_eta[i * self.words + w];
                for c in 0..64 {
                    out[64 * w + c] |= (((bits >> c) & 1) as u32) << i;
                }
            }
        }
        let mask = (1u32 << top) - 1;
        for c in 0..out.len() {
            let mut high = 0u32;
            for i in 0..top {
                high |= (((self.r[b + i][c / 64] >> (c % 64)) & 1) as u32) << i;
            }
            out[c] = (out[c] + high) & mask;
        }
        Some(out)
    }
}

/// The planes of values, width planes of them: plane p holds bit p of each value. The number of values is a
/// multiple of 64.
pub fn slice(values: &[u32], width: usize) -> Vec<Vec<u64>> {
    let words = values.len() / 64;
    let mut planes = vec![vec![0u64; words]; width];
    for c in 0..values.len() {
        for p in 0..width {
            planes[p][c / 64] |= (((values[c] >> p) & 1) as u64) << (c % 64);
        }
    }
    planes
}

#[cfg(test)]
mod tests;
