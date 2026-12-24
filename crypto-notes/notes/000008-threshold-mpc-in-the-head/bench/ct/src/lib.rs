//! The code of rust/ as operations for tools/ct.

#[path = "../../../../../tools/ct/ct.rs"]
mod ct;
#[path = "../../../../000006-faest/bench/ct/src/ops.rs"]
mod ops;
#[path = "../../../../000006-faest/bench/ct/src/replay.rs"]
mod replay;
#[path = "../../../../000006-faest/bench/ct/src/system.rs"]
mod system;

use mqom::equations::{self, Equation, Vectors};
use mqom::field::embed_all;
use mqom::hash::{self, Prefix};
use mqom::line::{self, Line};
use mqom::{FAST, Params, Presignature, Public, PublicKey, SecretKey, VARIABLES, challenge::Challenge, tree};
use mqom_threshold::record::{MAC_KEY, Record, Seed};
use mqom_threshold::{KeyShare, MemoryStore, Order, PartySet, Request, RoundPrice, Rule, Sid, Store, Ticket};
use mqom_threshold::{SOURCES, forest, presign::lines, quadratic, sharing::Sharing, sign::Digests};
use ops::{Bytes, Ops, Out, Work, mark};
use std::hint::black_box;
use std::{arch::asm, ffi::c_char, time::Duration};
use tf_cli::Backend;
use tf_core::{BitMatrix, Gf128, Prg, bits, shake::tagged_hash};
use tf_mpc::{Abb, Input, Product, Security, Shared, clear::Clear};
use tf_net::{Link, Net, Result};

type Set = &'static Params;

const COINS: &str = "Coins:32,Fill:random|zeros|ones|sparse|dense";
const SIGNER: &str = "Share:64,Pairs:96,Seed:32,public=624";

#[unsafe(no_mangle)]
unsafe extern "C" fn ct_open(argument: *const c_char) -> Option<&'static ct::Lib> {
    let group: fn(&mut Ops, Set) = match unsafe { ops::group(argument) } {
        "field" => |ops, set| field(ops, set, GUARDED),
        "bare" => |ops, set| field(ops, set, None),
        "signer" => signer,
        "rounds" => rounds,
        "local" => local,
        "party" => party,
        _ => return None,
    };
    let mut ops = Ops::default();
    Params::ALL.into_iter().for_each(|set| group(&mut ops, set));
    Some(ops.library(c"mqom"))
}

/// An inner function, in the mode that the public calls set for it. The group "bare" leaves the mode as it is.
fn inner(ops: &mut Ops, names: [&str; 3], mxcsr: Option<u32>, run: impl Fn(Bytes, &mut Out) + 'static) {
    ops.plain(names, move |x, out| in_mode(mxcsr, || run(x, out)));
}

const GUARDED: Option<u32> = Some(0x1fbf);

fn in_mode<T>(mxcsr: Option<u32>, call: impl FnOnce() -> T) -> T {
    let mut saved = 0u32;
    unsafe { asm!("vstmxcsr [{}]", in(reg) &mut saved, options(nostack)) };
    unsafe { asm!("vldmxcsr [{}]; lfence", in(reg) &mxcsr.unwrap_or(saved), options(nostack)) };
    mark();
    let result = call();
    unsafe { asm!("lfence; vldmxcsr [{}]", in(reg) &saved, options(nostack)) };
    result
}

fn block(x: &mut Bytes) -> Gf128 {
    Gf128::from_bytes(x.array())
}

fn blocks(bytes: &[u8]) -> Vec<Gf128> {
    bytes.as_chunks().0.iter().map(|&block| Gf128::from_bytes(block)).collect()
}

/// One equation of a fixed key, which keeps calls short so that small differences show.
fn equation(set: Set) -> &'static [Equation] {
    &equations::expand(set, &[1; 32]).leak()[..1]
}

fn field(ops: &mut Ops, set: Set, mode: Option<u32>) {
    let (field, width, equation) = (set.field, set.field.bits() / 8, &equation(set)[0]);
    let halves = move |x: Bytes| {
        let halves = [0, 1].map(|i| field.parse(&x.0[i * x.0.len() / 2..][..x.0.len() / 2]));
        mark();
        halves
    };
    let pair = format!("A:{0},B:{0}", VARIABLES * width);
    inner(ops, [set.name(), "embed", "X:32"], mode, |x, out| out.put(&embed_all(x.0)));
    inner(ops, [set.name(), "mul", &format!("A:{width},B:{width}")], mode, move |x, out| {
        let [a, b] = halves(x);
        out.put(&[field.mul(a[0], b[0]), a[0], b[0]]);
    });
    inner(ops, [set.name(), "dot", &pair], mode, move |x, out| {
        let [a, b] = halves(x);
        out.put(&[field.dot(&a, &b)]);
        out.put(&a);
    });
    inner(ops, [set.name(), "add_products", &pair], mode, move |x, out| {
        let ([a, b], mut sum) = (halves(x), [0; VARIABLES]);
        field.add_products(&mut sum, &a, &b);
        out.put(&sum);
    });
    inner(ops, [set.name(), "scale", "X:16"], mode, move |mut x, out| {
        out.put(&[line::scale(set, black_box(2), block(&mut x))])
    });
    inner(ops, [set.name(), "psi", "X:16"], mode, |mut x, out| out.put(&[tree::psi(block(&mut x))]));
    let matrix = hash::batching_matrix(set, &[1; 32]);
    inner(ops, [set.name(), "batch", "X:32"], mode, move |x, out| {
        out.put(&[line::batch(set, &matrix, &field.parse(x.0))])
    });
    for (name, count) in [("one_vector", 1), ("vectors", set.tau)] {
        inner(ops, [set.name(), name, &format!("X:{}", VARIABLES * width * count)], mode, move |x, out| {
            let vectors = Vectors::new(field, &field.parse(x.0));
            out.put(&field.serialize(&vectors.dot_b(equation)));
            out.put(&vectors.times(equation));
            out.put(&vectors.times_transpose(equation));
        });
    }
}

/// A key, given its solution and then a public key that need not match it.
fn key(set: Set, solution: [u8; 32], x: &mut Bytes) -> SecretKey {
    SecretKey { public: PublicKey::from_bytes(set, &x.array()), x: solution }
}

fn signer(ops: &mut Ops, set: Set) {
    let (name, table) = (set.name(), 16 * set.table_rows());
    inner(ops, [name, "tree", "Master:16,Delta:16,salt=16"], GUARDED, move |mut x, out| {
        let [master, delta, salt] = [(); 3].map(|()| block(&mut x));
        let (leaves, sums) = tree::expand(set, salt, 1, tree::roots(set, salt, master)[1], delta);
        out.put(&sums);
        out.put(&leaves);
    });
    inner(ops, [name, "leaves", &format!("Leaves:{},salt=16", 16 * set.leaves())], GUARDED, move |x, out| {
        let mut leaves = blocks(x.0);
        let salt = leaves.pop().unwrap();
        mark();
        let line = Line::new(set, &line::fold(set, &tree::streams(salt, 1, &leaves)));
        out.put(&[line.key_sum, line.u]);
        out.put(&line.x0);
        out.put(&tree::commit(salt, 1, &leaves));
    });
    inner(ops, [name, "select", &format!("Table:{table},id=32")], GUARDED, move |mut x, out| {
        let (table, challenge) = (blocks(x.slice(table)), Challenge::find(set, x.array()).unwrap());
        mark();
        out.put(&tree::select(set, &challenge.hidden, &table));
    });
    inner(ops, [name, "signature_id", "Hidden:64,public=432"], GUARDED, move |mut x, out| {
        let (hidden, prefix) = (blocks(x.slice(64)).try_into().unwrap(), Prefix::from_bytes(set, &x.array()));
        mark();
        out.put(&prefix.signature_id(&hidden, &x.array()));
    });
    // This step opens the hidden value, so it is among the public inputs.
    ops.plain(
        [name, "finish", &format!("Table:{table},public={}", 96 + Public::bytes(set))],
        move |mut x, out| {
            let (table, hidden, message) =
                (blocks(x.slice(table)), blocks(x.slice(64)).try_into().unwrap(), x.array());
            let presignature = Presignature { public: Public::from_bytes(set, x.0).unwrap(), hidden, table };
            mark();
            out.put(&presignature.finish(&message).unwrap()[52..]);
        },
    );
    ops.plain([name, "keygen", "Key:32,seed=32"], move |mut x, out| {
        mark();
        out.put(&SecretKey::new(set, x.array(), x.array()).public_key().y);
    });
    ops.plain([name, "presign", &format!("Key:32,Roots:{},public=80", 16 * set.tau)], move |mut x, out| {
        let (solution, roots) = (x.array(), blocks(x.slice(16 * set.tau)));
        let (key, salt) = (key(set, solution, &mut x), block(&mut x));
        mark();
        out.put(&key.presign(&roots, salt).hidden);
    });
    // With coins from the system. The second draw is the seed of the equations, or the salt.
    ops.prepared([name, "generate", COINS], fill, move |mut x, out| {
        out.put(&drawing(&mut Coins::new(&mut x), Some(1), || SecretKey::generate(set)).public_key().y);
        true
    });
    ops.varying([name, "sign_fresh", &format!("{COINS},Key:32")], fill, move |mut x, out| {
        let (mut coins, key) = (Coins::new(&mut x), key(set, x.array(), &mut Bytes(&[1; 64])));
        out.put(&drawing(&mut coins, Some(1), || key.sign(b"")));
        true
    });
    // The message is chosen so that one of the first eight counters is valid. The hidden leaves are public and vary.
    let with_quick_message = move |mut x: Bytes| {
        let (all, solution, master) = (x.0, x.array(), block(&mut x));
        let (key, salt) = (key(set, solution, &mut x), block(&mut x));
        let made = key.presign(&tree::roots(set, salt, master), salt);
        let id = |message: &[u8]| made.public.states().signature_id(&made.hidden, &hash::message(message));
        let quick = |message: &[u8; 8]| Challenge::find(set, id(message)).unwrap().nonce < 8;
        let message = (0..).map(u64::to_le_bytes).find(quick).unwrap();
        Work::default().secret(&all[..48]).public(&all[48..]).public(&message)
    };
    ops.varying([name, "sign", "Key:32,Master:16,public=80"], with_quick_message, move |mut x, out| {
        let (solution, master) = (x.array(), block(&mut x));
        let (key, salt) = (key(set, solution, &mut x), block(&mut x));
        mark();
        out.put(&key.sign_with(master, salt, x.slice(8)));
        true
    });
}

/// What is special about the state of a signer.
#[derive(Clone, Copy, PartialEq)]
enum Case {
    Plain,
    /// Only two signers may sign, this one among them.
    Allotted,
    WrongChecksum,
    WrongMac,
}

/// What a signer does with it.
#[derive(Clone, Copy, PartialEq)]
enum Step {
    Quorum,
    First,
    Second,
}

/// Party 0 of a 2-of-3 key: its share, the name of a presignature, its record, a message and a ticket.
fn state(set: Set, work: Work, mut x: Bytes, case: Case) -> Work {
    let (secrets, seed, head) = (x.slice(160), Seed(x.array()), [x.slice(96), &[3, 2, 0]].concat());
    let sum: [u8; 32] =
        tagged_hash("tmqom key file", &[set.name().as_bytes(), &[&head, secrets].concat()]).bytes();
    let key = KeyShare::from_bytes(&[&head, secrets, &sum].concat()).unwrap();
    let (mut sid, message, hidden, prefix): (Sid, _, _, _) = (x.array(), x.slice(32), x.slice(64), x.array());
    let sharing = Sharing { holders: key.parties(), threshold: 2 };
    let rule = if case == Case::Allotted { Rule::Allot } else { Rule::Overlap };
    while !rule.quorum(&sid, sharing).unwrap().contains(0) {
        sid[0] = sid[0].wrapping_add(1);
    }
    let [multipliers @ .., first, second, beta]: [_; MAC_KEY] =
        seed.expand(&key, &sid, 0..MAC_KEY)[..].try_into().unwrap();
    let digest = blocks(&Digests::new(key.public_key(), message).bound).try_into().unwrap();
    let mac = beta
        ^ Gf128::dot(&multipliers, &blocks(hidden).try_into().unwrap())
        ^ Gf128::dot(&[first, second], &digest);
    let prefix = Prefix::from_bytes(set, &prefix);
    let record = Record { sharing, rule, seed, prefix }.to_bytes(&SOURCES.map(str::as_bytes), &sid);
    let (mut checksum, mut mac) = (*record.last_chunk().unwrap(), mac.to_bytes());
    if matches!(case, Case::WrongChecksum | Case::WrongMac) {
        let tag = if case == Case::WrongMac { &mut mac } else { &mut checksum };
        match x.array() {
            [0] => *tag = x.array(),
            [case] => tag[15 * usize::from(case - 1)] ^= 1,
        }
    }
    let work = work.public(&head).secret(secrets).secret(&sum).public(&sid);
    let work = work.public(&record[..5]).secret(&record[5..37]).public(&record[37..437]).secret(&checksum);
    work.public(message).public(hidden).secret(&mac)
}

fn share(x: &mut Bytes) -> KeyShare {
    KeyShare::from_bytes(x.slice(291)).unwrap()
}

fn step(step: Step, mut x: Bytes, out: &mut Out) -> bool {
    let (key, sid) = (share(&mut x), x.array());
    let store = MemoryStore::new(&key);
    store.insert(&[(sid, x.slice(453).to_vec().into())]).unwrap();
    let (message, ticket) = (x.slice(32), Ticket::from_bytes(x.0).unwrap());
    let quorum = || mqom_threshold::default_quorum(&key, &store, sid);
    let order = Order { sid, quorum: quorum().ok().flatten().unwrap_or(key.parties()), message };
    // A refusal has no output, and the tools want to see a secret arrive.
    out.put(&key.secrets[..1]);
    mark();
    let share = match step {
        Step::Quorum => return black_box(quorum()).is_ok(),
        Step::First => mqom_threshold::round1(&key, &store, &order),
        Step::Second => mqom_threshold::round2(&key, &store, sid, message, &ticket),
    };
    share.map(|share| out.put(&share.values)).is_ok()
}

fn rounds(ops: &mut Ops, set: Set) {
    let state = move |case| move |x: Bytes| state(set, Work::default(), x, case);
    ops.prepared([set.name(), "share_from_bytes", SIGNER], state(Case::Plain), |mut x, out| {
        mark();
        out.put(&share(&mut x).secrets[..]);
        true
    });
    ops.prepared([set.name(), "share_to_bytes", SIGNER], state(Case::Plain), |mut x, out| {
        let key = share(&mut x);
        mark();
        out.put(&key.to_bytes()[99..]);
        true
    });
    let spoilt = format!("{SIGNER},Wrong:random|first|last,other:16");
    for (name, inputs, what, case) in [
        ("quorum", SIGNER, Step::Quorum, Case::Allotted),
        ("round1", SIGNER, Step::First, Case::Plain),
        ("round1_allotted", SIGNER, Step::First, Case::Allotted),
        ("round2", SIGNER, Step::Second, Case::Plain),
        ("round1_damaged", &spoilt, Step::First, Case::WrongChecksum),
        ("round2_forged", &spoilt, Step::Second, Case::WrongMac),
    ] {
        ops.prepared([set.name(), name, inputs], state(case), move |x, out| {
            step(what, x, out) == matches!(case, Case::Plain | Case::Allotted)
        });
    }
    ops.prepared([set.name(), "split", &format!("{COINS},Key:32")], fill, move |mut x, out| {
        let (mut coins, key) = (Coins::new(&mut x), key(set, x.array(), &mut Bytes(&[1; 64])));
        let shares = drawing(&mut coins, None, || mqom_threshold::split(&key, 2, 3));
        shares.map(|shares| out.put(&shares[2].secrets[..])).is_ok()
    });
}

/// Secret bits: a stream, with some of its bits cleared or set.
struct Coins {
    stream: Prg,
    keep: u64,
    set: u64,
}

fn fill(mut x: Bytes) -> Work {
    let (seed, [case]) = (x.slice(32), x.array());
    let [keep, set] = [[255, 0], [0, 0], [0, 255], [1, 0], [255, 254]][usize::from(case)];
    Work::default().secret(seed).secret(&[keep; 8]).secret(&[set; 8]).secret(x.0)
}

impl Coins {
    fn new(x: &mut Bytes) -> Self {
        Self {
            stream: Prg::new(x.array()),
            keep: u64::from_le_bytes(x.array()),
            set: u64::from_le_bytes(x.array()),
        }
    }

    fn matrix(&mut self, rows: usize, lanes: usize) -> BitMatrix {
        let mut matrix = self.stream.matrix(rows, lanes);
        matrix.words_mut().iter_mut().for_each(|word| *word = *word & self.keep | self.set);
        matrix.clear_padding();
        matrix
    }
}

/// Times a call. One of its draws from the system may be public, and the others come from the coins.
fn drawing<T>(coins: &mut Coins, public: Option<usize>, call: impl FnOnce() -> T) -> T {
    let mut source = |i, draw: &mut [u8]| {
        if Some(i) != public {
            draw.copy_from_slice(&bits::bytes(coins.matrix(1, 256).words())[..draw.len()]);
        }
    };
    mark();
    system::drawing(&mut source, call)
}

/// Stands in for the MPC of note 000006, so that only a party's own computation on its shares is left. It answers
/// each call with new secret shares on two planes, and each opening with values that are the same in all runs.
struct Local<'a, 'b> {
    net: Net,
    /// What the peers point to.
    _last: Box<[u8; 32]>,
    secret: Coins,
    public: Prg,
    /// Counts down to the opening that has to give zero.
    check: usize,
    out: &'a mut Out<'b>,
}

/// A peer that answers with the last message sent. All messages outside the MPC have 32 bytes.
struct Echo(usize);

impl Link for Echo {
    fn send(&mut self, _: u32, message: &[u8]) -> Result<()> {
        unsafe { &mut *(self.0 as *mut [u8; 32]) }.copy_from_slice(message);
        Ok(())
    }
    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        message.copy_from_slice(unsafe { &*(self.0 as *const [u8; 32]) });
        Ok(0)
    }
}

impl<'a, 'b> Local<'a, 'b> {
    fn new(x: &mut Bytes, check: usize, out: &'a mut Out<'b>) -> Self {
        let mut last = Box::new([0; 32]);
        let echo = |party| (party > 0).then(|| Box::new(Echo(last.as_mut_ptr() as usize)) as _);
        let net = Net::with_cpu_clock((0..3).map(echo).collect(), b"", || Duration::ZERO);
        Self { net, _last: last, secret: Coins::new(x), public: Prg::new([3; 32]), check, out }
    }

    fn shares(&mut self, rows: usize, lanes: usize) -> Shared {
        Shared::from_planes(vec![self.secret.matrix(rows, lanes), self.secret.matrix(rows, lanes)])
    }

    /// Takes a value in, and returns its shape.
    fn take(&mut self, value: &Shared) -> (usize, usize) {
        value.planes().iter().for_each(|plane| self.out.put(plane.words()));
        (value.rows(), value.lanes())
    }

    fn like(&mut self, value: &Shared) -> Shared {
        let (rows, lanes) = self.take(value);
        self.shares(rows, lanes)
    }
}

impl Abb for Local<'_, '_> {
    fn net(&mut self) -> &mut Net {
        &mut self.net
    }
    fn corruptions(&self) -> usize {
        1
    }
    fn one(&self) -> &[bool] {
        &[true, false]
    }
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        Ok(self.shares(rows, lanes))
    }
    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        inputs.iter().flat_map(|input| input.value).for_each(|value| self.out.put(value.words()));
        Ok(inputs.iter().map(|input| self.shares(input.shape.0, input.shape.1)).collect())
    }
    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        products.iter().for_each(|product| _ = self.take(product.scalar));
        Ok(products.iter().map(|product| self.like(product.vector)).collect())
    }
    /// The result is unverified, so it counts as secret.
    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        let [.., (rows, lanes)] = [product.scalar, product.vector, mask].map(|value| self.take(value));
        Ok(self.secret.matrix(rows, lanes))
    }
    fn gf256_inverse(&mut self, bytes: &Shared) -> Result<Shared> {
        Ok(self.like(bytes))
    }
    fn gf128_mul(&mut self, x: &Shared, y: &Shared) -> Result<Shared> {
        self.take(x);
        Ok(self.like(y))
    }
    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.check = self.check.wrapping_sub(1);
        let open = |value: &&Shared| match self.take(value) {
            (rows, lanes) if self.check == 0 => BitMatrix::zero(rows, lanes),
            (rows, lanes) => self.public.matrix(rows, lanes),
        };
        Ok(values.iter().map(open).collect())
    }
    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        let (rows, lanes) = self.take(value);
        Ok((receiver == 0).then(|| self.secret.matrix(rows, lanes)))
    }
}

fn request() -> Request {
    Request { signers: PartySet::all(3), rule: Rule::Overlap, count: 1, round_price: RoundPrice::LOW }
}

fn local(ops: &mut Ops, set: Set) {
    // Two trees of eight leaves.
    let (small, equation) = (&*Box::leak(Box::new(Params { tau: 2, depth: 3, ..*set })), equation(set));
    let mut on_shares = |name, call: Box<dyn Fn(&mut Local) -> Vec<Shared>>| {
        ops.prepared([set.name(), name, COINS], fill, move |mut x, out| {
            let mut abb = Local::new(&mut x, 0, out);
            in_mode(GUARDED, || call(&mut abb)).iter().for_each(|value| _ = abb.take(value));
            true
        });
    };
    on_shares(
        "lines",
        Box::new(|abb| {
            let streams = [(); 3].map(|()| abb.shares(16, 128));
            mark();
            lines(small, streams).into()
        }),
    );
    on_shares(
        "values",
        Box::new(move |abb| {
            let key = abb.shares(1, 256);
            mark();
            vec![quadratic::values(abb, set, equation, &key).unwrap()]
        }),
    );
    on_shares(
        "coefficients",
        Box::new(move |abb| {
            let (key, x0) = (abb.shares(1, 256), abb.shares(2 * VARIABLES, set.field.bits()));
            mark();
            quadratic::coefficients(abb, set, equation, &key, &x0).unwrap().into()
        }),
    );
    for (name, price) in [("forest", RoundPrice::ZERO), ("forest_masked", RoundPrice::LOW)] {
        on_shares(
            name,
            Box::new(move |abb| {
                let (roots, delta) = (abb.shares(2, 128), abb.shares(1, 128));
                mark();
                let forest = forest::expand(abb, small, price, &[Gf128::new(5)], &roots, &delta).unwrap();
                forest.left_sums.into_iter().chain(forest.streams).chain([forest.commitments]).collect()
            }),
        );
    }
    ops.prepared([set.name(), "local_keygen", COINS], fill, move |x, out| {
        let (mut coins, mut abb) = (Coins::new(&mut Bytes(x.0)), Local::new(&mut Bytes(x.0), 0, out));
        drawing(&mut coins, Some(0), || mqom_threshold::generate(&mut abb, set, 2)).is_ok()
    });
    let with_share = move |mut x: Bytes| state(set, fill(Bytes(x.slice(33))), x, Case::Plain);
    ops.prepared([set.name(), "local_presign", &format!("{COINS},{SIGNER}")], with_share, |mut x, out| {
        let (mut coins, mut abb) = (Coins::new(&mut Bytes(x.0)), Local::new(&mut x, 2, out));
        let key = share(&mut x);
        let store = MemoryStore::new(&key);
        drawing(&mut coins, Some(0), || mqom_threshold::presign(&mut abb, &key, &store, &request())).is_ok()
    });
}

/// Party 0 of whole protocols, on recorded messages.
fn party(ops: &mut Ops, set: Set) {
    let groups = [
        ("rep3", Backend::Rep3, 3, RoundPrice::LOW),
        ("rep3_few_rounds", Backend::Rep3, 3, RoundPrice::HIGH),
        ("shamir", Backend::Shamir(None), 5, RoundPrice::LOW),
    ];
    for (name, backend, parties, round_price) in groups.into_iter().take(if *set == FAST { 3 } else { 1 }) {
        let threshold = parties / 2 + 1;
        let request = Request { signers: PartySet::all(parties), round_price, ..request() };
        let start = move |net| backend.start(net, Security::Malicious128).map(replay::Opening);
        let split = move |x: &mut Bytes| {
            let keys =
                mqom_threshold::split(&SecretKey::new(set, x.array(), [1; 32]), threshold, parties).unwrap();
            let bytes = keys[0].to_bytes();
            (Work::default().public(&bytes[..99]).secret(&bytes[99..]), keys)
        };
        let share = move |x: &mut Bytes| KeyShare::from_bytes(x.slice(195 + 32 * parties)).unwrap();
        let presign = move |abb: &mut dyn Abb, key: &KeyShare| {
            let store = MemoryStore::new(key);
            let made = mqom_threshold::presign(abb, key, &store, &request)?.remove(0);
            store.read(made.sid()).map(|record| (record, made))
        };
        let record = move |mut x: Bytes| {
            let (work, keys) = split(&mut x);
            let party = |net: Net| {
                let key = &keys[net.me()];
                presign(&mut start(net).unwrap(), key).unwrap()
            };
            replay::record(work, parties, x.array(), party).0
        };
        ops.varying(
            [set.name(), &format!("party_presign_{name}"), "Key:32,Coins:32"],
            record,
            move |mut x, out| {
                let key = share(&mut x);
                mark();
                let made = replay::replay(&mut x, parties, |net| presign(&mut start(net)?, &key));
                made.map(|(record, _)| out.put(&record[5..])).is_ok()
            },
        );

        if round_price != RoundPrice::LOW {
            continue;
        }
        let generate = move |net| mqom_threshold::generate(&mut start(net)?, set, threshold);
        let record = move |mut x: Bytes| replay::record(Work::default(), parties, x.array(), generate).0;
        ops.varying([set.name(), &format!("party_keygen_{name}"), "Coins:32"], record, move |mut x, out| {
            mark();
            replay::replay(&mut x, parties, generate).map(|share| out.put(&share.secrets[..])).is_ok()
        });

        // Both rounds, with the signer as its own coordinator.
        let sign = move |mut net: Net,
                         key: &KeyShare,
                         record: &[u8],
                         public: &mqom_threshold::Presignature| {
            let (store, order) =
                (MemoryStore::new(key), Order { sid: public.sid(), quorum: request.signers, message: b"" });
            store.insert(&[(order.sid, record.to_vec().into())])?;
            mqom_threshold::sign(&mut net, key, &store, public, &order)
        };
        let record = move |mut x: Bytes| {
            let ((work, keys), coins) = (split(&mut x), x.array());
            let party = |net: Net| {
                let key = &keys[net.me()];
                presign(&mut Clear::new(net, coins), key).unwrap()
            };
            let made = replay::record(Work::default(), parties, coins, party).1;
            let (record, public) = (&made[0].0, made[0].1.to_bytes());
            let work = work
                .public(&record[..5])
                .secret(&record[5..37])
                .public(&record[37..437])
                .secret(&record[437..]);
            let work = work.public(&(public.len() as u64).to_le_bytes()).public(&public);
            let party = |net: Net| {
                let me = net.me();
                sign(net, &keys[me], &made[me].0, &made[me].1).unwrap()
            };
            replay::record(work, parties, coins, party).0
        };
        ops.varying(
            [set.name(), &format!("party_sign_{name}"), "Key:32,Coins:32"],
            record,
            move |mut x, out| {
                let (key, record) = (share(&mut x), x.slice(453));
                let public = mqom_threshold::Presignature::from_bytes(key.public_key(), x.section()).unwrap();
                mark();
                replay::replay(&mut x, parties, |net| sign(net, &key, record, &public))
                    .map(|bytes| out.put(&bytes))
                    .is_ok()
            },
        );
    }
}
