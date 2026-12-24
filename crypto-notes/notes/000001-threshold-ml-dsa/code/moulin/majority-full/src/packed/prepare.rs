//! Rounds 2 to 17 of a packed batch, up to the commit point, as in section 4 of the packed form: the deal,
//! the squares, the nonce blocks and the noise and mask bits on units and groups, the audit, the
//! coordinator's `w^pub`, the echo held and the packed check. The coordinator runs the same steps with no
//! shares. It reads the opened nonce values `x - x̂` that it folds into `w^pub`.
use std::sync::Arc;

use crate::End;
use crate::audit::{Drawn, Rounding, candidates, rounded};
use crate::batch::{CoordinatorPart, Outputs, Preparing, cross, entries_of, fresh_of};
use crate::circuit::Coin;
use crate::dealt::Points;
use crate::dist::{ATTEMPTS, BITS, CANDIDATES, COORDINATES, M, SIGNS, V};
use crate::engine::Data;
use crate::field::{Fp, Fq};
use crate::fips::{LEN_K, LEN_L};
use crate::hadamard::PALEY;
use crate::link::{Link, Received, TOLD};
use crate::ntt::{self, N};
use crate::packed::blocks::{across_units, by_coefficient};
use crate::packed::check::check_packed;
use crate::packed::deal::{PackedPoints, exchange_packed_deal, mixing_at};
use crate::packed::given::Gives;
use crate::packed::given::{given_at, given_form};
use crate::packed::layout::{self, filled};
use crate::packed::program::{Layout, Packed};
use crate::packed::reveal::{Reveal, counts};
use crate::packed::routes::Packing;
use crate::packed::shape::Shape;
use crate::params::{POLYNOMIALS, Params};
use crate::prep::Running;
use crate::program::{By, Dealt, HALF, Mapping, Masked, Program, Wires};
use crate::quorum::Side;
use crate::rounds;
use crate::secret::{Secret, Tidy};
use crate::signing::{Attempt, add_into};
use crate::task::Kind;
use crate::wire::{Field, Name, Route, Vector, read_values, write_values};

/// The runs of a block: the 14 signs, the seven bits and the last sign.
const RUNS: usize = SIGNS + BITS + 1;
/// The bits of one group for the noise E and the two mask candidates.
const COIN_SIGNS: usize = 764;
/// The output values mod q at the end of the deal that the check takes.
const CHECK_Q: usize = 32;

/// The numbers from 0 to count - 1.
fn upto(count: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        out.push(i);
    }
    out
}

/// Each vector times its factor, wire by wire.
fn scaled(program: &mut Program, x: &[Wires], factors: &[Fp]) -> Vec<Wires> {
    let mut out = Vec::with_capacity(x.len());
    for i in 0..x.len() {
        out.push(program.lanes(&[(x[i], By::number(factors[i]))]));
    }
    out
}

/// The products of a relation on each value, interleaved: for value j, the j-th wire of each vector in turn.
fn by_value(program: &mut Program, x: &[Wires]) -> Wires {
    let len = x[0].len();
    let mut wires = Vec::with_capacity(len * x.len());
    for j in 0..len {
        for i in 0..x.len() {
            wires.push(program.at(x[i], j));
        }
    }
    program.list(&wires)
}

/// What each round of a packed batch reads: the shape of S, the coordinator's own entry of each return field,
/// and the coordinator's tables for returned shares. The own entry is the sums of the full-degree masks'
/// offsets received in round 2, and is empty at a party. A party has no tables.
pub struct Ground {
    pub shape: Shape,
    pub own: Vec<u8>,
    pub tables: Option<Arc<Gives>>,
}

/// One round of a packed batch. Its fields are, in order: the Reveal values of the second program if `summed`
/// is set, then the PackedReveals that wait in the packed program, then `fields`. The coordinator's entry of
/// the reveals is `ground.own`, the offsets of the full-degree masks. A party's entry is its relation values
/// less their masks. `ground.tables` holds the coordinator's tables for returned shares. `gives` is false for
/// the round of the echo held, in which no reveal may return shares. Returns the received round and the index
/// of the first of `fields` in it.
pub async fn exchange_packed<P: Running>(
    role: &mut P,
    packed: &mut Packed,
    ground: &Ground,
    gives: bool,
    fields: Vec<Field>,
    data: Data,
    summed: bool,
) -> Result<(Received, usize), End> {
    let (reveals, entry) = clearing!(packed.schedule());
    let k = packed.layout.k;
    if !gives {
        // Once the echo held is sent, no reply returns shares. A party has all its shares in hand when it
        // sends held.
        let (sides, _) = counts(&reveals, k);
        assert!(
            sides[0] == 0 && sides[1] == 0,
            "no reveal gives shares in the round of the echo held or after it"
        );
    }
    let (mut all_fields, mut all_data) =
        (Vec::with_capacity(fields.len() + 2), Vec::with_capacity(data.len() + 2));
    if summed {
        all_fields.push(Field::revealed(packed.summed.waiting()));
        all_data.push(role.revealed(&packed.summed));
    }
    let at = all_fields.len();
    all_fields.push(give_field(&ground.shape, &reveals, k, &ground.tables));
    all_data.push(if role.link().is_some() { clearing!(write_values(&entry)) } else { ground.own.clone() });
    drop(entry);
    all_fields.extend_from_slice(&fields);
    crate::prep::append(&mut all_data, data);
    clearing!(());
    let received = role.carry(all_fields, all_data).await?;
    if summed {
        packed.summed.receive(&received.values::<Fp>(0));
    }
    let (mut to_s, mut to_w) = (Secret::default(), Secret::default());
    if let Some(link) = role.link() {
        clearing!(given_points(
            &ground.shape,
            link.place,
            &reveals,
            k,
            received.private(at),
            &mut to_s,
            &mut to_w
        ));
    }
    let held = received.held(at);
    let mut reads = Vec::with_capacity(held.len());
    for i in 0..held.len() {
        reads.push(read_values::<Fp>(&held[i]));
    }
    clearing!(packed.receive(&to_s, &to_w, &received.values::<Fp>(at), &reads));
    Ok((received, at + 1))
}

/// The field that carries a round's PackedReveals. Each party of S sends its values of all reveals less their
/// masks. In its private part it receives its shares returned to S and to W. The values of side 2 come back
/// in the common part. Only the coordinator holds the tables by which it reads slots and returns shares.
fn give_field(shape: &Shape, reveals: &[Reveal], k: usize, gives: &Option<Arc<Gives>>) -> Field {
    let (sides, revealed) = counts(reveals, k);
    let parties = shape.parties();
    let (mut sent, mut private) = (Vec::with_capacity(parties.len()), Vec::with_capacity(parties.len()));
    for i in 0..parties.len() {
        let mut entry = Vec::with_capacity(1);
        entry.push(Vector::values(revealed));
        sent.push(entry);
        let [wide, kept] = given_form(shape, parties[i], [sides[0], sides[1]]);
        let mut part = Vec::with_capacity(2);
        part.push(Vector::values(wide));
        part.push(Vector::values(kept));
        private.push(part);
    }
    let mut common = Vec::with_capacity(1);
    common.push(Vector::values(sides[2]));
    let mut packing = Packing { sent, private, common, k, ..Default::default() };
    (packing.reveals, packing.gives) = (reveals.to_vec(), gives.clone());
    Field::give(packing)
}

/// A party's shares returned to S and to W in its private part of a return field (`given_form` and
/// `given_at`). Each is filled with 0 where the party takes 0 with no message. A party that is not a signer
/// gets no shares of W.
fn given_points(
    shape: &Shape,
    place: usize,
    reveals: &[Reveal],
    k: usize,
    private: &[u8],
    to_s: &mut Secret<Vec<Fp>>,
    to_w: &mut Secret<Vec<Fp>>,
) {
    let (sides, _) = counts(reveals, k);
    let (parties, party) = (shape.parties(), shape.parties()[place]);
    let [wide, kept] = given_form(shape, party, [sides[0], sides[1]]);
    let first = Vector::values(wide).len();
    assert!(
        private.len() == first + Vector::values(kept).len(),
        "the private part holds the returned shares"
    );
    let (on_s, on_w) = (
        Secret::new(read_values::<Fp>(&private[..first])),
        Secret::new(read_values::<Fp>(&private[first..])),
    );
    *to_s = Secret::new(filled(sides[0], &given_at(parties, shape.f(), party, sides[0]), &on_s[..wide]));
    if shape.keeps(place) {
        *to_w = Secret::new(filled(
            sides[1],
            &given_at(shape.signers(), shape.f(), party, sides[1]),
            &on_w[..kept],
        ));
    }
}

/// The places, among the working values, of the masks of a block's mixed product. Its full-degree masks sit
/// at the same places. They are `mixing_at` of the block's 44 c places.
fn mixing_places(layout: &Layout, c: usize, b: usize) -> Vec<u32> {
    let mut at = Vec::with_capacity(PALEY * c);
    for v in 0..PALEY * c {
        at.push(mixing_at(layout.width, c, PALEY * c * b + v) as u32);
    }
    at
}

/// Whether this is the link of a party that is no signer.
fn helps(shape: &Shape, link: Option<&Link>) -> bool {
    match link {
        Some(link) => !shape.keeps(link.place),
        None => false,
    }
}

/// A party's link if the party is a signer, and none at a helper or at the coordinator.
fn signer_link<'a>(shape: &Shape, link: Option<&'a Link>) -> Option<&'a Link> {
    match link {
        Some(link) => {
            if shape.keeps(link.place) {
                Some(link)
            } else {
                None
            }
        }
        None => None,
    }
}

/// The candidates below count that are not in live.
fn not_live(live: &[usize], count: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(count);
    for c in 0..count {
        let mut found = false;
        for i in 0..live.len() {
            found = found || live[i] == c;
        }
        if !found {
            out.push(c);
        }
    }
    out
}

/// The places of the full-degree masks that unpack `cx`, the rounding masks of these candidates, 11 c for
/// each.
fn cx_covers(layout: &Layout, c: usize, live: &[usize]) -> Vec<u32> {
    let mut at = Vec::with_capacity(11 * c * live.len());
    for i in 0..live.len() {
        for v in 0..11 * c {
            at.push((layout.width * layout.mixing + 11 * c * live[i] + v) as u32);
        }
    }
    at
}

/// A block's 22 runs of the sources a and of the inverse roots delta, each of 44 c values. Their products are
/// the signs.
fn runs(a: Wires, delta: Wires, c: usize, b: usize) -> ([Wires; RUNS], [Wires; RUNS]) {
    let (mut x, mut y) = ([a; RUNS], [a; RUNS]);
    for j in 0..RUNS {
        let at = PALEY * c * (RUNS * b + j);
        x[j] = a.slice(at..at + PALEY * c);
        y[j] = delta.slice(at..at + PALEY * c);
    }
    (x, y)
}

/// Half of each weight.
fn halves(weights: &[i64]) -> Vec<Fp> {
    let mut out = Vec::with_capacity(weights.len());
    for i in 0..weights.len() {
        out.push(Fp::from_i64(weights[i]) * HALF);
    }
    out
}

/// Round 4 of a block. It forms three masked reveals, each of products of a and delta with one value per
/// coordinate: half the inner product of `V` with the signs, the bit count nb of step 2 of Block, and the
/// last sign of step 4.
fn block_sums(program: &mut Program, x: &[Wires; RUNS], y: &[Wires; RUNS]) -> [Masked; 3] {
    let len = x[0].len();
    let lb_x = scaled(program, &x[..SIGNS], &halves(&V));
    let (lb_x, lb_y) = (by_value(program, &lb_x), by_value(program, &y[..SIGNS]));
    let lb = program.masked(Dealt::Plain, len, [lb_x, lb_y], None);
    let lc_x = scaled(program, &x[SIGNS..SIGNS + BITS], &[HALF; BITS]);
    let (lc_x, lc_y) = (by_value(program, &lc_x), by_value(program, &y[SIGNS..SIGNS + BITS]));
    let seven =
        program.lanes(&[(Wires::repeat(program.one(), len), By::number(Fp::from_i64(BITS as i64) * HALF))]);
    let lc = program.masked(Dealt::Plain, len, [lc_x, lc_y], Some(seven));
    let sg = program.masked(Dealt::Plain, len, [x[RUNS - 1], y[RUNS - 1]], None);
    [lb, lc, sg]
}

/// Round 5 of a block. It forms the entries of step 2 of Block: half the inner product of `M` with the signs,
/// plus half the inner product of `V` with the signs times the bit count nb. These come from the first two
/// sums of round 4. They form a mixed product under the block's mixing masks, which gives the entries mixed
/// by the Hadamard matrix within each unit.
fn block_mixed(
    packed: &mut Packed,
    x: &[Wires; RUNS],
    y: &[Wires; RUNS],
    sums: &[Masked; 3],
    c: usize,
    b: usize,
) -> Wires {
    let la_x = scaled(&mut packed.wide, &x[..SIGNS], &halves(&M));
    let (mut xs, mut ys) = (Vec::with_capacity(SIGNS + 1), Vec::with_capacity(SIGNS + 1));
    for i in 0..SIGNS {
        xs.push(la_x[i]);
        ys.push(y[i]);
    }
    xs.push(sums[0].values);
    ys.push(sums[1].values);
    let (xs, ys) = (by_value(&mut packed.wide, &xs), by_value(&mut packed.wide, &ys));
    let at = mixing_places(&packed.layout, c, b);
    packed.mixed([xs, ys], &at)
}

/// The image under the public matrix of each run of COORDINATES values mod q, in a row, with LEN_K values for
/// each run. The coordinator's caller supplies it, so that no file of the packed batch names a key.
pub trait Images {
    fn images(&self, values: &[Fq]) -> Vec<Fq>;
}

/// A block after round 6. It holds the nonce x on W by coefficient. At the coordinator it also holds the
/// opened values by coefficient, which are 0 at a party.
struct Made {
    nx: Wires,
    revealed: Vec<Fp>,
}

/// The values of candidate c, `COORDINATES` of them, or none where the vector holds none.
fn candidate<T: Copy>(all: &[T], c: usize) -> &[T] {
    let (start, end) = (COORDINATES * c, COORDINATES * (c + 1));
    if end <= all.len() { &all[start..end] } else { &all[..0] }
}

/// The NTT of each run of N values.
fn forward_each(values: &mut [Fp]) {
    let mut at = 0;
    while at + N <= values.len() {
        ntt::forward(&mut values[at..at + N]);
        at += N;
    }
}

/// What a packed batch holds from its deal to its check: the packed program, what each round reads and the
/// rounding. A signer also holds the rounding masks `cx` mod P and `mq` mod q. The wires `m` carry the key's
/// mask. The coordinator holds the summed rounding messages `dy`.
struct Flow {
    packed: Packed,
    ground: Ground,
    on: Rounding,
    attempts: usize,
    cx: Secret<Vec<Fp>>,
    mq: Secret<Vec<Fq>>,
    m: Wires,
    dy: Vec<Fq>,
}

impl Flow {
    /// The slots of each value, the packed values of a unit and the count of candidates.
    fn sizes(&self) -> (usize, usize, usize) {
        let k = self.packed.layout.k;
        (k, N.div_ceil(k), candidates(Kind::Packed, self.attempts))
    }
}

/// Round 2: the deal, each party's hashes of its run keys with every other party, and the first salt. It
/// gives the flow.
async fn deal_round<P: Preparing>(
    role: &mut P,
    attempts: usize,
    params: &Params,
    coordinator: &Option<CoordinatorPart>,
) -> Result<Flow, End> {
    let quorum = role.quorum().clone();
    let mut fields = Vec::with_capacity(2);
    fields.push(Field::new(Route::Told, [Vector::bytes(TOLD * (quorum.count(Side::Old) - 1))]));
    fields.push(Field::new(Route::Added, [Vector::bytes(64)]));
    let mut data = Vec::with_capacity(2);
    data.push(match role.link() {
        Some(link) => link.key_hashes(),
        None => Vec::new(),
    });
    data.push(fresh_of(coordinator, 0));
    let (points, received) = exchange_packed_deal(role, attempts, fields, data).await?;
    let first_salt = received.common(2).try_into().expect("a salt has 64 bytes");
    let on = Rounding::of(*params, &quorum, role.rid(), first_salt);
    // The coordinator's entry of each later return field is the offsets of the full-degree masks that it
    // received here.
    let mut own = Vec::new();
    if role.link().is_none() {
        let told = received.held(0);
        for i in 0..told.len() {
            own.extend_from_slice(&told[i]);
        }
    }
    drop(received);
    let shape = Shape::of(&quorum);
    let tables = if role.link().is_none() { Some(Arc::new(Gives::new(&shape))) } else { None };
    let PackedPoints { layout, plain, mut kept, mut kept_q, covers } = points;
    // The deal gives a helper zeros in place of output values, and a helper keeps nothing past the commit
    // point.
    if helps(&shape, role.link()) {
        (kept, kept_q) = (Secret::default(), Secret::default());
    }
    let ground = Ground { shape, own, tables };
    let mut packed = clearing!(Packed::new(layout, plain, kept, kept_q, covers, 2 * layout.signs));
    let (k, c, count) = (layout.k, N.div_ceil(layout.k), candidates(Kind::Packed, attempts));
    let cx = cx_covers(&layout, c, &upto(count));
    let cx = packed.hidden(&cx);
    let cx = by_coefficient(&mut packed.summed, cx, k, c);
    let cx = clearing!(packed.summed.points_at(cx));
    let q = packed.kept_q.len();
    let mq =
        clearing!(Secret::new(if q < CHECK_Q { Vec::new() } else { packed.kept_q[..q - CHECK_Q].to_vec() }));
    let m = packed.summed.take(Dealt::Kept, COORDINATES);
    Ok(Flow { packed, ground, on, attempts, cx, mq, m, dy: Vec::new() })
}

/// Rounds 3 and 4. Round 3 carries the squares with the echo dealt, the rounding parties' messages and the
/// second salt. Round 4 carries each block's three sums, the noise and mask bits (1 + a delta)/2 and the
/// audit. It gives the audit's draw, each block's three sums and the bits.
async fn audit_rounds<P: Preparing>(
    role: &mut P,
    flow: &mut Flow,
    params: &Params,
    coordinator: &Option<CoordinatorPart>,
) -> Result<(Drawn, Vec<[Masked; 3]>, Wires), End> {
    let (_, c, count) = flow.sizes();
    let mut fields = rounds::empty(Name::Dealt);
    fields.push(Field::new(Route::Kept, [Vector::values_q(COORDINATES * count)]).from(Side::Rounders));
    fields.push(Field::new(Route::Added, [Vector::bytes(64)]));
    let mut data = Vec::with_capacity(3);
    data.push(Vec::new());
    data.push(match role.link() {
        Some(link) => clearing!(flow.on.field(link, &flow.cx, &flow.mq)),
        None => Vec::new(),
    });
    data.push(fresh_of(coordinator, 1));
    let (received, first) =
        exchange_packed(role, &mut flow.packed, &flow.ground, true, fields, data, false).await?;
    let drawn = Drawn::packed(&flow.on.rid, received.common(first + 2), flow.attempts);
    let held = received.held(first + 1);
    for i in 0..held.len() {
        flow.dy.extend_from_slice(&read_values::<Fq>(&held[i]));
    }
    drop(received);
    let (a, delta, signs) =
        (Wires::dealt(0..flow.packed.layout.signs), flow.packed.delta, flow.packed.layout.signs);
    let blocks = flow.attempts / ATTEMPTS;
    let mut sums = Vec::with_capacity(blocks);
    for b in 0..blocks {
        let (x, y) = runs(a, delta, c, b);
        sums.push(block_sums(&mut flow.packed.wide, &x, &y));
    }
    let first_coin = RUNS * PALEY * c * blocks;
    let (coin_a, coin_d) = (a.slice(first_coin..signs), delta.slice(first_coin..signs));
    let half_a = flow.packed.wide.lanes(&[(coin_a, By::number(HALF))]);
    let half =
        flow.packed.wide.lanes(&[(Wires::repeat(flow.packed.wide.one(), coin_a.len()), By::number(HALF))]);
    let bits = flow.packed.wide.masked(Dealt::Plain, coin_a.len(), [half_a, coin_d], Some(half)).values;
    let fields = drawn.fields();
    let mut values = Points::default();
    (values.kept, values.kept_q) =
        (clearing!(Secret::new(flow.cx.to_vec())), clearing!(Secret::new(flow.mq.to_vec())));
    // Rounding parties list their audited seeds and signers send the audit's rows. A helper holds no output
    // values, so it sends neither.
    let signer = signer_link(&flow.ground.shape, role.link());
    let data = entries_of(signer, &drawn, params, &values);
    let (received, first) =
        exchange_packed(role, &mut flow.packed, &flow.ground, true, fields, data, false).await?;
    assert!(first == 1, "the reveals come first in round 4");
    if let Some(coordinator) = coordinator {
        role.audit(&drawn, &flow.on, &coordinator.first, &flow.dy, &received)?;
    }
    Ok((drawn, sums, bits))
}

/// Rounds 5 and 6. Round 5 computes each block's mixed product and the digit products of each group's
/// comparisons. Round 6 computes each block's nonce x under the full-degree masks that unpack `cx` of its
/// live candidates, and the first level of the comparisons. It gives the groups and each block's nonce on W,
/// with its opened values at the coordinator.
async fn block_rounds<P: Preparing>(
    role: &mut P,
    flow: &mut Flow,
    drawn: &Drawn,
    sums: &[[Masked; 3]],
    bits: Wires,
) -> Result<(Vec<Coin>, Vec<Made>), End> {
    let (k, c, count) = flow.sizes();
    let (a, delta, blocks) = (Wires::dealt(0..flow.packed.layout.signs), flow.packed.delta, sums.len());
    let mut ly = Vec::with_capacity(blocks);
    for b in 0..blocks {
        let (x, y) = runs(a, delta, c, b);
        ly.push(block_mixed(&mut flow.packed, &x, &y, &sums[b], c, b));
    }
    let groups = flow.attempts.div_ceil(k);
    let mut coins = Vec::with_capacity(groups);
    for g in 0..groups {
        coins.push(Coin::of_bits(bits.slice(COIN_SIGNS * g..COIN_SIGNS * (g + 1))));
        coins[g].pairs(&mut flow.packed.wide);
    }
    exchange_packed(role, &mut flow.packed, &flow.ground, true, Vec::new(), Data::new(), false).await?;
    let mut made = Vec::with_capacity(blocks);
    for b in 0..blocks {
        let across = across_units(&mut flow.packed.wide, ly[b], c);
        let at = cx_covers(&flow.packed.layout, c, &drawn.live[ATTEMPTS * b..ATTEMPTS * (b + 1)]);
        made.push(flow.packed.nx([sums[b][2].values, across], &at));
    }
    // The full-degree masks for `cx` of the audited candidates, which are those that are not live, serve no
    // reveal.
    let audited = cx_covers(&flow.packed.layout, c, &not_live(&drawn.live, count));
    for i in 0..audited.len() {
        assert!(!flow.packed.served(audited[i]), "the cover of an audited candidate serves no reveal");
    }
    level(&mut flow.packed.wide, &mut coins, 1);
    exchange_packed(role, &mut flow.packed, &flow.ground, true, Vec::new(), Data::new(), false).await?;
    let mut blocks_made = Vec::with_capacity(blocks);
    for b in 0..blocks {
        let (number, place) = made[b];
        let nx = flow.packed.on_w(number);
        let nx = by_coefficient(&mut flow.packed.summed, nx, k, c);
        let read = flow.packed.read_at(place);
        let revealed =
            if read.is_empty() { vec![Fp::ZERO; nx.len()] } else { layout::by_coefficient(k, &read) };
        blocks_made.push(Made { nx, revealed });
    }
    Ok((coins, blocks_made))
}

/// Round 7: each attempt's u' on the second program, the second level of the comparisons, and the
/// coordinator's `w^pub`. The coordinator forms `w^pub` as the image of the rounded opened nonce plus `dy`.
/// It gives each attempt's u' and `w^pub`.
async fn attempt_round<P: Preparing, I: Images>(
    role: &mut P,
    flow: &mut Flow,
    params: &Params,
    key: Option<&I>,
    drawn: &Drawn,
    made: &[Made],
    coins: &mut [Coin],
) -> Result<(Vec<Masked>, Vec<Fq>), End> {
    let slots = flow.packed.summed.map(flow.m, Mapping::Slots);
    let mut mirrored = Vec::with_capacity(N * POLYNOMIALS);
    for q in 0..N {
        for b in 0..POLYNOMIALS {
            mirrored.push(flow.packed.summed.at(slots, N * b + N - 1 - q));
        }
    }
    let mirrored = flow.packed.summed.list(&mirrored);
    let mut u = Vec::with_capacity(flow.attempts);
    for i in 0..flow.attempts {
        let at = COORDINATES * (i % ATTEMPTS);
        u.push(cross(
            &mut flow.packed.summed,
            params,
            made[i / ATTEMPTS].nx.slice(at..at + COORDINATES),
            mirrored,
        ));
    }
    level(&mut flow.packed.wide, coins, 2);
    let mut y = Vec::new();
    if key.is_some() {
        for i in 0..flow.attempts {
            let revealed = &made[i / ATTEMPTS].revealed[COORDINATES * (i % ATTEMPTS)..][..COORDINATES];
            let mut yi = rounded(params, revealed, &vec![0; COORDINATES]).to_vec();
            add_into(&mut yi, candidate(&flow.dy, drawn.live[i]));
            y.extend_from_slice(&yi);
        }
    }
    let word = match key {
        Some(key) => write_values(&key.images(&y)),
        None => Vec::new(),
    };
    let mut data = Data::new();
    data.push(word);
    let mut fields = Vec::with_capacity(1);
    fields.push(Field::new(Route::Added, [Vector::values_q(LEN_K * flow.attempts)]));
    let (received, first) =
        exchange_packed(role, &mut flow.packed, &flow.ground, true, fields, data, true).await?;
    Ok((u, received.values(first)))
}

/// Rounds 8 to 11: the last three levels of the comparisons, then each candidate's bit `[r < P]` in the
/// common part. Each candidate also gets its Keep on W of E + r and the cell bits. Last comes the echo held,
/// sent once all returned shares are in hand. It gives each attempt that is not void with its noise and mask
/// values on W.
async fn coin_rounds<P: Preparing>(
    role: &mut P,
    flow: &mut Flow,
    coins: &mut [Coin],
) -> Result<Vec<(usize, Wires)>, End> {
    // A ? inside a loop does not translate to Lean. So the loop stops at the first error and raises it after
    // the loop.
    let (mut r, mut exchanged) = (3, Ok(()));
    while r < 6 && exchanged.is_ok() {
        level(&mut flow.packed.wide, coins, r);
        exchanged =
            match exchange_packed(role, &mut flow.packed, &flow.ground, true, Vec::new(), Data::new(), false)
                .await
            {
                Ok(_) => Ok(()),
                Err(end) => Err(end),
            };
        r += 1;
    }
    exchanged?;
    let mut tied = Vec::with_capacity(CANDIDATES * coins.len());
    for g in 0..coins.len() {
        coins[g].bounds(&mut flow.packed.wide);
    }
    for g in 0..coins.len() {
        for candidate in 0..CANDIDATES {
            let gn_gr = coins[g].gn_gr(&mut flow.packed.wide, candidate);
            let hot = coins[g].hot(&mut flow.packed.wide, candidate);
            let both = flow.packed.wide.concat(&[Wires::run(gn_gr, 1), hot]);
            tied.push(flow.packed.tie(both));
        }
    }
    let mut data = Data::new();
    data.push(Vec::new());
    exchange_packed(role, &mut flow.packed, &flow.ground, false, rounds::empty(Name::Held), data, false)
        .await?;
    good_coins(&mut flow.packed, coins, &tied, flow.attempts)
}

/// The image that an attempt starts with: all of `w^pub` at a party, from the list of round 7, and the image
/// of `dy` alone at the coordinator. `load` adds the image of the rounded opened nonce, or 0 at a party.
fn image_of<I: Images>(key: Option<&I>, dy: &[Fq], images: &[Fq], number: usize) -> Vec<Fq> {
    match key {
        Some(key) => key.images(dy),
        None => images[LEN_K * number..][..LEN_K].to_vec(),
    }
}

/// The first LEN_L values, on which the response lies, or all values if there are fewer.
fn first_part(values: &[Fq]) -> Vec<Fq> {
    let count = if values.len() < LEN_L { values.len() } else { LEN_L };
    values[..count].to_vec()
}

/// What a signer keeps past the commit point, read before the check takes the second program. It keeps its
/// shares of `m`. For each attempt that is not void it keeps the opened part of its nonce and its values. The
/// opened part holds the coordinator's values, or 0 at a party.
fn outputs_of<I: Images>(
    flow: &Flow,
    key: Option<&I>,
    drawn: &Drawn,
    made: &[Made],
    u: &[Masked],
    images: &[Fq],
    good: &[(usize, Wires)],
) -> Outputs {
    let mut kept = Vec::with_capacity(good.len());
    for i in 0..good.len() {
        let (number, coin) = good[i];
        let c = drawn.live[number];
        let block = &made[number / ATTEMPTS];
        let at = COORDINATES * (number % ATTEMPTS);
        let mut gate = flow.packed.summed.points_at(block.nx.slice(at..at + COORDINATES));
        forward_each(&mut gate);
        gate.extend_from_slice(&flow.packed.summed.points_at(u[number].values));
        let image = image_of(key, candidate(&flow.dy, c), images, number);
        let z = first_part(candidate(&flow.dy, c));
        let (coin, mq) = (flow.packed.summed.points_at(coin), Secret::new(candidate(&flow.mq, c).to_vec()));
        let revealed = block.revealed[at..at + COORDINATES].to_vec();
        kept.push(Some((number, revealed, Attempt { image, z, gate, coin, mq })));
    }
    Outputs { m: flow.packed.summed.points_at(flow.m), attempts: kept }
}

/// Rounds 2 to 17 of a packed batch, at a party of S or at the coordinator. It gives what a signer keeps past
/// the commit point; a helper's outputs hold nothing that it keeps.
pub async fn prepare_packed<P: Preparing, I: Images>(
    role: &mut P,
    attempts: usize,
    params: &Params,
    coordinator: Option<CoordinatorPart>,
    key: Option<&I>,
) -> Result<Outputs, End> {
    let mut flow = deal_round(role, attempts, params, &coordinator).await?;
    let (drawn, sums, bits) = audit_rounds(role, &mut flow, params, &coordinator).await?;
    let (mut coins, made) = block_rounds(role, &mut flow, &drawn, &sums, bits).await?;
    let (u, images) = attempt_round(role, &mut flow, params, key, &drawn, &made, &mut coins).await?;
    let good = coin_rounds(role, &mut flow, &mut coins).await?;
    let outputs = clearing!(outputs_of(&flow, key, &drawn, &made, &u, &images, &good));
    check_packed(role, &mut flow.packed).await?;
    Ok(outputs)
}

/// One level of each group's comparisons, and after levels 1 and 2 the joins.
fn level(program: &mut Program, coins: &mut [Coin], r: usize) {
    for g in 0..coins.len() {
        coins[g].level(program, r);
    }
    if r < 3 {
        for g in 0..coins.len() {
            coins[g].joins(program, r);
        }
    }
}

/// Test::SquareOrBit on one group's revealed bits `[r < P]`, slot by slot, where candidate c of slot s lies
/// at k c + s. It gives the first good candidate of each slot, or None for a void attempt. It also gives the
/// failure found after all slots, so that no loop ends early.
pub(crate) fn slot_firsts(revealed: &[Fp], k: usize) -> (Tidy<Option<usize>>, Result<(), End>) {
    let (mut firsts, mut fault) = (Tidy::with_capacity(k), Ok(()));
    for s in 0..k {
        let mut slot = [Fp::ZERO; CANDIDATES];
        for c in 0..CANDIDATES {
            slot[c] = revealed[k * c + s];
        }
        match Coin::good_in(&slot) {
            Ok(first) => firsts.push(first),
            Err(end) => {
                fault = Err(end);
                firsts.push(None);
            }
        }
    }
    (firsts, fault)
}

/// Test::SquareOrBit on all revealed bits `[r < P]`, slot by slot. For each attempt that is not void it gives
/// the attempt's number and its E + r and cell bits on W. Slot s of group g serves attempt k g + s, and slots
/// past the attempts serve nothing.
fn good_coins(
    packed: &mut Packed,
    coins: &[Coin],
    tied: &[usize],
    attempts: usize,
) -> Result<Vec<(usize, Wires)>, End> {
    let k = packed.layout.k;
    let (mut good, mut fault) = (Vec::new(), Ok(()));
    for g in 0..coins.len() {
        let (firsts, found) = slot_firsts(packed.clear_at(coins[g].revealed_at()), k);
        if found.is_err() {
            fault = found;
        }
        for s in 0..k {
            if let (Some(c), true) = (firsts[s], k * g + s < attempts) {
                {
                    let out = packed.on_w(tied[CANDIDATES * g + c]);
                    let (mut wires, len) = (Vec::new(), out.len() / k);
                    for p in 0..len {
                        wires.push(packed.summed.at(out, k * p + s));
                    }
                    good.push((k * g + s, packed.summed.list(&wires)));
                }
            }
        }
    }
    fault?;
    Ok(good)
}
