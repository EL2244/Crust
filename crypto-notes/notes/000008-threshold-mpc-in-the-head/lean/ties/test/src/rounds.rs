//! Cases for the crate mqom-threshold. A refusal is shown as its text.
use crate::{Bytes, Coins, array, arrays, blocks, case, of_blocks, shorts, small};
use mqom::{FAST, Params, SHORT, SecretKey, field::Field, line};
use tf_core::{BitMatrix, ct, shake::tagged_hash};
use tf_net::{Error, Result};
use threshold::record::{Record, Seed, table_pads, ticket_pads};
use threshold::sharing::Sharing;
use threshold::{KeyShare, PartySet, Presignature, Rule, SecretBytes, Share, Sid, Store, Ticket};
use threshold::{decode, encode, forest, key, members, presign, rule, sign};

const SOURCES: [&[u8]; 2] = [b"first", b"the second"];

fn shown<T>(result: Result<T>, show: impl FnOnce(T) -> Vec<Bytes>) -> Vec<Bytes> {
    match result {
        Ok(value) => show(value),
        Err(Error::Io(_)) => vec![vec![0]],
        Err(Error::Abort(text)) => vec![vec![1], text.into()],
        Err(Error::Refused(text)) => vec![vec![2], text.into()],
    }
}

/// The bits of `fails` make the calls fail. `bind` accepts if the first bytes of name and digest differ by at most `below`, as a xor.
struct Fixed<'a> {
    owner: &'a [u8],
    record: &'a [u8],
    fails: u8,
    below: u8,
}

impl Store for Fixed<'_> {
    fn owner(&self) -> Result<[u8; 32]> {
        if self.fails & 1 == 0 { Ok(array(self.owner)) } else { Err(std::io::Error::other("").into()) }
    }
    fn insert(&self, _: &[(Sid, SecretBytes)]) -> Result<()> {
        Ok(())
    }
    fn read(&self, _: Sid) -> Result<SecretBytes> {
        if self.fails & 2 == 0 { Ok(self.record.to_vec().into()) } else { Err(Error::Refused("absent")) }
    }
    fn bind(&self, sid: Sid, digest: [u8; 32]) -> Result<()> {
        if sid[0] ^ digest[0] <= self.below { Ok(()) } else { Err(Error::Refused("bound")) }
    }
}

fn set(bits: u32) -> PartySet {
    PartySet::from_bytes(bits.to_le_bytes())
}

fn share(p: &Params, body: &[u8]) -> KeyShare {
    let mut share = KeyShare::from_bytes(&[body, &key::checksum(&FAST, body)].concat()).unwrap();
    share.public_key.params = *p;
    share
}

fn deal(sharing: Sharing, secret: &[tf_core::Gf128], pads: impl Iterator<Item = Vec<tf_core::Gf128>>) -> Vec<tf_core::Gf128> {
    sharing.corrections(&sharing.weights(), &[secret.to_vec()].into_iter().chain(pads).collect::<Vec<_>>())
}

/// A presignature made in the clear, both rounds on it, and changes to their inputs.
fn session(p: &Params, coins: &mut Coins, n: u8, t: u8, signers: u32, quorum: u32, rule: u8) {
    let secret = SecretKey::new(p, array(&coins.bytes(32)), array(&coins.bytes(32)));
    let single = secret.presign(&blocks(&coins.bytes(16 * p.tau)), blocks(&coins.bytes(16))[0]);
    let (public, sid, message) = (secret.public_key().to_bytes(), array(&coins.bytes(32)), coins.bytes(5));
    let (group, pairs) = (coins.bytes(32), coins.bytes(32 * 64));
    let body = |i: u8, coins: &mut Coins| {
        let pairs: Bytes = (0..n).flat_map(|j| pairs[32 * usize::from(i + j)..][..32].to_vec()).collect();
        [&public[..], &group, &[n, t, i], &coins.bytes(64), &pairs].concat()
    };
    let sharing = Sharing { holders: set(signers), threshold: t.into() };
    let (mut bodies, mut records, mut rows) = (vec![], vec![], vec![]);
    for i in members(sharing.holders) {
        let (body, seed) = (body(i, coins), Seed(array(&coins.bytes(32))));
        rows.push(seed.expand(&share(p, &body), &sid, 0..table_pads(sharing, p).end));
        let record = Record { sharing, rule: Rule::from_byte(rule).unwrap(), seed, prefix: single.public.states().clone() };
        records.push(record.to_bytes(&SOURCES, &sid).to_vec());
        bodies.push(body);
    }
    let keys: Vec<_> = rows.iter().map(|row| array(&row[..7])).collect();
    let ticket = presign::coefficients(&single.hidden, &single.hidden, &vec![tf_core::Gf128::ZERO; 4 * keys.len()], &keys);
    let presignature = Presignature {
        sid,
        sharing,
        public: single.public.clone(),
        shared_ticket: deal(sharing, &ticket, rows.iter().map(|row| row[ticket_pads(sharing)].to_vec())),
        shared_table: deal(sharing, &single.table, rows.iter().map(|row| row[table_pads(sharing, p)].to_vec())),
    };
    let stored = presignature.to_bytes();

    let round = |label, i: usize, record: &[u8], owner: Option<&[u8]>, fails, below, input: &[u8]| {
        let key = share(p, &bodies[i]);
        let fingerprint = key.fingerprint();
        let store = Fixed { owner: owner.unwrap_or(&fingerprint), record, fails, below };
        let run = || match label {
            "consent" => sign::consent(&key, &store, &SOURCES, sid, PartySet::from_bytes(array(input)), &message),
            _ => sign::release(&key, &store, &SOURCES, sid, &message, &Ticket::from_bytes(input)?).map(|x| x.0),
        };
        let arguments = [&bodies[i][..], store.owner, record, &[fails, below], &sid, &message, input];
        case(label, p, &arguments, || shown(run(), |x| vec![vec![x.party], x.to_bytes()]));
        run().ok().map(|x| [vec![x.party], x.to_bytes()].concat())
    };
    let coordinate = |stored: &[u8], ticket: &[u8], shares: &[Bytes]| {
        let label = if ticket.is_empty() { "tickets" } else { "combine" };
        let run = || {
            let x = Presignature::from_bytes(secret.public_key(), stored)?;
            let shares: Vec<_> = shares.iter().map(|s| Share::from_bytes(s[0], &s[1..]).unwrap()).collect();
            match label {
                "tickets" => Ok(x.tickets(secret.public_key(), &message, &shares)?.iter().map(Ticket::to_bytes).collect()),
                _ => Ok(vec![x.combine(secret.public_key(), &message, &Ticket::from_bytes(ticket)?, &shares)?, x.to_bytes()]),
            }
        };
        let arguments: Vec<&[u8]> = [&public, stored, &message, ticket].into_iter().chain(shares.iter().map(|s| &s[..])).collect();
        case(label, p, &arguments, || shown(run(), |x| x));
        run().unwrap_or_default()
    };

    let quorum = if rule == 1 { rule::allotted(&sid, sharing).to_bytes() } else { quorum.to_le_bytes() };
    let mut first: Vec<_> = (0..bodies.len()).filter_map(|i| round("consent", i, &records[i], None, 0, 255, &quorum)).collect();
    first.reverse();
    let tickets = coordinate(&stored, &[], &first);
    let second: Vec<_> = tickets.iter().enumerate().filter_map(|(i, x)| round("release", i, &records[i], None, 0, 0, x)).collect();
    let Some(ticket) = tickets.first() else { return };
    // These cases run the verifier, which is slow in Lean.
    if n == 4 {
        coordinate(&stored, ticket, &second);
        coordinate(&stored, ticket, &[&[[&second[0][..1], &second[1][1..]].concat()], &second[1..]].concat());
    } else if n == 5 {
        coordinate(&stored, ticket, &second[second.len() - usize::from(t)..]);
    }

    for other in [1, signers, signers - 1, u32::MAX, 1 << 31] {
        round("consent", 0, &records[0], None, 0, 255, &other.to_le_bytes());
    }
    for (fails, below) in [(1, 255), (2, 255), (0, 0), (0, 128)] {
        round("consent", 0, &records[0], None, fails, below, &signers.to_le_bytes());
        round("release", 0, &records[0], None, fails, below, ticket);
    }
    round("consent", 0, &records[0], Some(&group), 0, 255, &quorum);
    round("release", 1, &records[1], None, 0, 0, ticket);
    let sealed = |body: &[u8]| [body, &tagged_hash("tmqom record", &[SOURCES[0], SOURCES[1], &sid, body]).bytes::<16>()].concat();
    let changed = |at: usize, to: u8| {
        let mut body = records[0][..437].to_vec();
        body[at] = to;
        sealed(&body)
    };
    round("consent", 0, &changed(4, 0), None, 0, 255, &quorum);
    let (short, long) = (sealed(&records[0][..436]), sealed(&records[0][..438]));
    let flipped = [&records[0][..452], &[!records[0][452]]].concat();
    let (good, next) = (records[0].clone(), changed(0, records[0][0] | 1 << n.min(7)));
    for record in [good, next, changed(0, 1), changed(3, 128), changed(4, 3), changed(4, 2), changed(40, 7), short, long, flipped, vec![0; 15]] {
        case("record", p, &[&bodies[0], &sid, &record], || {
            let read = Record::from_bytes(&share(p, &bodies[0]), &SOURCES, &sid, &record);
            shown(read, |x| vec![x.to_bytes(&SOURCES, &sid).to_vec()])
        });
    }
    let (stranger, cut) = ([&[40], &first[0][1..]].concat(), first[0][..first[0].len() - 16].to_vec());
    for changed in [stranger, cut, first[1].clone()] {
        coordinate(&stored, &[], &[&[changed], &first[1..]].concat());
    }
    coordinate(&stored, &[], &first[1..]);
    coordinate(&stored, ticket, &second[..usize::from(t) - 1]);
    for (at, to) in [(36, 1), (36, t + 1), (36, 33), (32, 0)] {
        coordinate(&[&stored[..at], &[to], &stored[at + 1..]].concat(), &[], &first);
    }
    for length in [0, 40, stored.len() - 16] {
        coordinate(&stored[..length], &[], &first);
    }
    for contributors in [signers, 6] {
        case("summands", p, &[&bodies[1], &contributors.to_le_bytes()], || {
            vec![of_blocks(&share(p, &bodies[1]).summands(set(contributors)))]
        });
    }
}

fn planes(p: &Params, coins: &mut Coins) {
    for trees in [0, 1, 3] {
        let streams = coins.bytes(48 * trees * p.leaves());
        case("of_trees", p, &[&streams], || {
            let (sums, x0, u) = line::of_trees(p, &arrays(&blocks(&streams)));
            vec![of_blocks(&sums), x0, of_blocks(&u)]
        });
    }
    for (count, rows) in [(0, 0), (2, 2), (2, 1)] {
        let (matrices, z0, z1) = (coins.elements(p, count * p.eta() * p.equations()), coins.bytes(32 * rows), coins.bytes(64));
        case("batched", p, &[&matrices, &z0, &z1], || {
            let matrices: Vec<_> = shorts(&matrices).chunks(p.eta() * p.equations()).map(<[_]>::to_vec).collect();
            let [z0, z1] = [&z0, &z1].map(|z| BitMatrix::from_bytes(z.len() / 32, 256, z));
            vec![of_blocks(&presign::batched(p, p.field, &matrices, &z0, &z1))]
        });
    }
}

pub fn all(coins: &mut Coins) {
    let (fast, short) = (small(3, 2, Field::Gf256, 3), small(2, 3, Field::Gf65536, 2));
    session(&fast, coins, 4, 2, 0b1011, 0b1001, 2);
    session(&short, coins, 5, 3, 0b11111, 0b11110, 0);
    session(&fast, coins, 32, 3, 0x8000_0113, 0, 1);
    session(&fast, coins, 3, 3, 0b111, 0b111, 0);
    for p in [fast, short] {
        planes(&p, coins);
    }
    for p in [FAST, SHORT] {
        let public = coins.bytes(64);
        case("label", &p, &[&public], || vec![key::label(&mqom::PublicKey::from_bytes(&p, &array(&public))).to_vec()]);
    }
    for lengths in [&[][..], &[0], &[1, 0, 300], &[114, 5], &[115, 5]] {
        let fields: Vec<_> = lengths.iter().map(|&length| coins.bytes(length)).collect();
        let fields: Vec<_> = fields.iter().map(|field| &field[..]).collect();
        case("tagged", &FAST, &fields, || {
            let (mut xof, mut rest) = (tagged_hash("é", &fields), vec![0; 200]);
            let first = xof.bytes::<130>();
            xof.fill(&mut rest);
            vec![first.to_vec(), rest]
        });
    }
    for (a, b) in [(&b""[..], &b""[..]), (b"ab", b"ab"), (b"ab", b"a"), (b"ab", b"ac"), (b"ab", b"ba")] {
        case("equal", &FAST, &[a, b], || vec![vec![ct::eq(a, b).into()]]);
    }
    for (bits, t) in [(0u32, 0), (1, 1), (u32::MAX, 5), (1 << 31, 2), (0x0100_8421, 3), (0x0100_8421, 6)] {
        let sid = coins.bytes(32);
        case("set", &FAST, &[&bits.to_le_bytes(), &[t], &sid], || {
            let has = [0, 5, 31, 32, 37, 255].map(|i| set(bits).contains(i).into());
            let allotted = rule::allotted(&array(&sid), Sharing { holders: set(bits), threshold: t.into() });
            vec![members(set(bits)), vec![set(bits).len() as u8], has.to_vec(), allotted.to_bytes().to_vec()]
        });
    }
    for (bits, t, rows) in [(0b111u32, 1, 2), (0x8000_0006, 2, 3), (0b11, 3, 1), (0b11, 4, 1), (0b11, 0, 1), (0b101, 2, 0)] {
        let values = coins.bytes(16 * rows * (bits.count_ones() as usize + 1));
        case("deal", &FAST, &[&bits.to_le_bytes(), &[t, rows as u8], &values], || {
            let (sharing, values) = (Sharing { holders: set(bits), threshold: t.into() }, blocks(&values));
            let values: Vec<_> = (0..=sharing.holders.len()).map(|i| values[rows * i..][..rows].to_vec()).collect();
            vec![of_blocks(&sharing.weights()), of_blocks(&sharing.corrections(&sharing.weights(), &values))]
        });
    }
    for (a, b, c) in [(0, 0, 1), (4, 8, 2), (4, 7, 0), (3, 4, 1), (12, 12, 3), (5, 4, 255)] {
        let (x, y) = (coins.bytes(16 * a), coins.bytes(16 * b + usize::from(c == 2)));
        let run = |label, f: &dyn Fn(Vec<_>, Vec<_>) -> Vec<_>| {
            case(label, &FAST, &[&x, &y, &[c]], || vec![of_blocks(&f(blocks(&x), blocks(&y)))]);
        };
        run("shares", &|x, y| key::shares(&x, &y, c).to_vec());
        run("children", &|x, y| forest::children(&x, &y));
        run("psi", &|x, _| forest::psi(&BitMatrix::from_elements(&x)).to_elements());
        run("left_sums", &|x, _| forest::left_sums(&BitMatrix::from_elements(&x), c.into()).to_elements());
        case("decode", &FAST, &[&y], || shown(decode(&y), |y| vec![encode(&y)]));
    }
    for (side, products) in [(0, 8), (1, 9), (2, 7)] {
        let (rows, a, masked, products, keys) =
            (coins.bytes(48), coins.bytes(64), coins.bytes(64), coins.bytes(16 * products), coins.bytes(224));
        case("factors", &FAST, &[&rows, &[side]], || vec![of_blocks(&key::factors(&array(&blocks(&rows)), side.into()))]);
        case("coefficients", &FAST, &[&a, &masked, &products, &keys], || {
            let keys = arrays(&blocks(&keys));
            vec![of_blocks(&presign::coefficients(&blocks(&a), &array(&blocks(&masked)), &blocks(&products), &keys))]
        });
    }
}
