//! What the plays on records and on seeds share: keys that open dealings, gifts, and objects under keys in hand.
#![allow(dead_code)]
use attacks_gyre::algebra::key_from_nonce;
use attacks_gyre::check::CHECK_VALUES;
use attacks_gyre::circuit::{KEY_VALUES, Keygen, layout};
use attacks_gyre::deal::{extract, receive};
use attacks_gyre::desk::{Batch, Side, at, in_clear, list};
use attacks_gyre::ext::{KEM_BYTES, decapsulate, encapsulate, kem_key};
use attacks_gyre::field::{Shares, roots};
use attacks_gyre::finish::{Key, RESPONSE_VALUES, public_vector, seed_of};
use attacks_gyre::hash::{self, Seed, digest};
use attacks_gyre::member::hello_statement;
use attacks_gyre::message::*;
use attacks_gyre::newcomer::{parcel_len, receipt_statement};
use attacks_gyre::online::give_statement;
use attacks_gyre::task::ID_SIG_BYTES;
use attacks_gyre::transport::{SEAL_BYTES, link_record, put_objection, unseal, unseal_link};
use attacks_gyre::wire::{digest_at, numbers, packed, put_parties, seed_at, unpack};
use attacks_gyre::world::{Process, Record, World};
use attacks_gyre::{Committee, Form, Identity, Kind, Share, Sharing, Task};
use mldsa::ring::{add, from_signed, mul, sub};

/// Secrets in the adversary's hand, by party.
#[derive(Default)]
pub struct Held {
    /// Link seeds and seeds of spare keys, which open the keys that reach a party.
    pub links: Vec<(u32, [u8; 64])>,
    pub spares: Vec<(u32, [u8; 64])>,
    /// Secrets of links, by dealer and receiver.
    pub secrets: Vec<(u32, u32, Seed)>,
    /// Seeds of dealings.
    pub seeds: Vec<(u32, Seed)>,
}

impl Held {
    /// The link seed and the seed of the dealing of a corrupt member that has dealt.
    pub fn corrupt(world: &World, p: &mut Process) -> Held {
        let (party, member) = (p.party, world.inside(p));
        Held { links: vec![(party, *member.link)], seeds: vec![(party, *member.seed)], ..Held::default() }
    }

    /// Adds a link seed with the links that it makes to the other parties.
    pub fn link(&mut self, who: &Committee, party: u32, seed: [u8; 64]) {
        let made = |to| (party, to, *attacks_gyre::transport::link_to(&seed, who.link_key(to)).unwrap().1);
        self.secrets.extend(who.parties().into_iter().map(made));
        self.links.push((party, seed));
    }

    fn points(&self, batch: &Batch, dealer: u32, to: u32) -> Option<Vec<u32>> {
        let (shape, parcel) = (&batch.shape, batch.parcel(dealer, to));
        let (seal, name) = (&parcel[..SEAL_BYTES], digest_at(parcel, SEAL_BYTES));
        let linked = self
            .links
            .iter()
            .filter(|x| x.0 == to)
            .map(|x| unseal_link(shape, dealer, to, &x.1, seal, &name));
        let spare =
            self.spares.iter().filter(|x| x.0 == to).map(|x| unseal(shape, dealer, to, &x.1, seal, &name));
        let made = self.secrets.iter().filter(|x| (x.0, x.1) == (dealer, to)).map(|x| {
            let mask = hash::key_mask(&x.2, &seal[..KEM_BYTES], &shape.session, dealer, to, &name);
            Some(std::array::from_fn(|i| mask[i] ^ seed_at(seal, KEM_BYTES)[i]))
        });
        let header = &batch.header(dealer)[..shape.header_len()];
        let opens = |key: Seed| receive(shape, dealer, to, header, parcel, &key);
        linked.chain(spare).chain(made).flatten().find_map(opens).map(|points| points.0.clone())
    }

    /// The values at 0 that a dealer dealt, from its seed or from f + 1 points.
    pub fn dealt(&self, batch: &Batch, dealer: u32) -> Option<Vec<u32>> {
        if let Some(seed) = self.seeds.iter().find(|seed| seed.0 == dealer) {
            return Some(batch.dealt(dealer, &seed.1, 0));
        }
        let others = batch.shape.listed.iter().filter(|&&to| to != dealer);
        let points: Vec<_> = others.filter_map(|&to| Some((to, self.points(batch, dealer, to)?))).collect();
        Some(at(0, points.get(..batch.shape.f + 1)?))
    }

    /// The tape after the values of the check, if all dealings of the side open.
    pub fn tape(&self, side: &Side) -> Option<Vec<u32>> {
        let dealt = side
            .members
            .iter()
            .map(|&i| self.dealt(&side.batch, i).map(Shares))
            .collect::<Option<Vec<_>>>()?;
        Some(
            extract(&side.members, &dealt, side.batch.shape.f, side.batch.shape.len).0[CHECK_VALUES..]
                .to_vec(),
        )
    }

    /// The values behind the bits, if one of three dealings stays shut. A row has two values, which differ from the
    /// known part by a and by i a, and both squares are open.
    pub fn tape_but_one(&self, side: &Side) -> Option<Vec<u32>> {
        let dealt: Vec<_> = side.members.iter().map(|&i| self.dealt(&side.batch, i)).collect();
        let [shut] = (0..3).filter(|&k| dealt[k].is_none()).collect::<Vec<_>>()[..] else { return None };
        let (len, bits) = (side.batch.shape.len, layout(Form::Short).trit_at);
        let known: Vec<_> = dealt.into_iter().map(|v| Shares(v.unwrap_or(vec![0; len]))).collect();
        let mut tape = extract(&side.members, &known, 1, len).0[CHECK_VALUES..].to_vec();
        let root = roots(&side.sums[0], bits);
        for v in (0..bits - 1).step_by(2) {
            let second = |first| add(tape[v + 1], mul(side.members[shut], sub(first, tape[v])));
            let fits = |&first: &u32| mul(second(first), second(first)) == side.sums[0][v + 1];
            let first = [root[v], sub(0, root[v])].into_iter().find(fits)?;
            (tape[v], tape[v + 1]) = (first, second(first));
        }
        Some(tape)
    }
}

/// One approved message on a locked side, and the key from a tape of its one attempt.
pub fn key_from_tape(world: &mut World, side: &mut Side, tape: Option<Vec<u32>>) -> String {
    let shown = side.sign(world, b"", b"approved").unwrap();
    let Some(tape) = tape else { return world.outcome("the dealings stay shut") };
    let xi = in_clear(&side.batch.task, &tape, &side.sums).xi;
    let s1 = key_from_nonce(&shown.responses, &xi.0, &shown.challenges[0].c);
    world.judge(&side.batch.task.sharing.as_ref().unwrap().key, &s1)
}

/// s1 from the tape of a key generation.
pub fn key_of_tape(side: &Side, tape: &[u32]) -> Vec<u32> {
    let mut run = Keygen::new(Shares(tape[..KEY_VALUES].to_vec()));
    assert!(run.take(&side.sums[0]) && run.take(&side.sums[1]));
    run.ready().s1.0.clone()
}

/// One approved message on a locked side, up to the shares of psi. It gives the transform of c and these shares.
pub fn responses(world: &mut World, side: &mut Side) -> (mldsa::Poly, Vec<(u32, Vec<u32>)>) {
    side.ask_to_sign(world, b"", b"approved");
    side.echo(world);
    let c = side.challenges(world).unwrap()[0].c;
    (c, side.shares(SHARES, RESPONSE_VALUES).into_iter().map(|(i, v)| (i, v[..1280].to_vec())).collect())
}

/// A hello for a party, under an identity and with a spare key in hand.
pub fn hello(task: &Task, party: u32, me: &Identity, spare: &[u8; 64]) -> Vec<u8> {
    let head = [&[party as u8; 64][..], &kem_key(spare)].concat();
    let sig = me.sign_any(HELLO, &hello_statement(&task.name(), party, &head), &[1; 64]);
    [head, sig].concat()
}

/// Lists the processes and one more party with this hello and these objections, and takes the processes as dealers.
pub fn beside(
    world: &mut World,
    task: &Task,
    mut processes: Vec<Process>,
    more: (u32, &[u8]),
    objections: &[u8],
) -> Option<Side> {
    let mut hellos: Vec<_> = processes.iter().map(|p| (p.party, &p.hello[..])).chain([more]).collect();
    hellos.sort();
    let start = [&list(&hellos), objections].concat();
    let batch = Batch::start_on(world, task, start, &mut processes)?;
    let dealers: Vec<_> = processes.iter().map(|p| p.party).collect();
    Some(Side::test(world, &batch, &dealers, &dealers[..2 * batch.shape.f + 1], processes))
}

/// With an identity key alone: greet for the party, object to the honest dealers, and take a point of each dealing.
/// The last process is corrupt.
pub fn greet(world: &mut World, task: &Task, processes: Vec<Process>, party: u32, me: &Identity) -> String {
    let (spare, last, mut objections) = (world.coins(), processes.last().unwrap().party, Vec::new());
    for p in processes.iter().filter(|p| p.party != last) {
        put_objection(&mut objections, me, &task.committee, party, p.party, &[2; 64]);
    }
    let hello = hello(task, party, me, &spare);
    let Some(mut side) = beside(world, task, processes, (party, &hello), &objections) else {
        return world.outcome("the list is refused");
    };
    let mut held = Held::corrupt(world, side.process(last));
    held.spares.push((party, spare));
    side.lock(world);
    let tape = held.tape(&side);
    key_from_tape(world, &mut side, tape)
}

/// A key generation up to the shares of t. It gives rho.
pub fn up_to_t(world: &mut World, side: &mut Side) -> [u8; 32] {
    side.lock(world);
    side.echo(world);
    seed_of(&side.relay(world, 16).unwrap())
}

/// The last message of a key generation, to these parties alone. It gives the sharing and the certificates.
pub fn certify(
    world: &mut World,
    side: &mut Side,
    rho: &[u8; 32],
    to: &[u32],
) -> (Sharing, Vec<(u32, Vec<u8>)>) {
    side.processes.retain(|p| to.contains(&p.party));
    let t = side.relay(world, 1536).unwrap();
    let made = Sharing::made(&side.batch.shape.session, &side.view, Key::new(rho, &t).unwrap());
    (made, side.replies.iter().filter(|reply| reply.1.len() > 1).cloned().collect())
}

/// A move up to the gifts.
pub fn give(world: &mut World, task: &Task, processes: Vec<Process>) -> Option<Side> {
    let mut side = Side::open(world, task, processes)?;
    side.lock(world);
    side.echo(world);
    Some(side)
}

fn head(side: &Side, givers: &[(u32, Vec<u8>)]) -> Vec<u8> {
    let mut out = [side.batch.shape.session, side.view].concat();
    put_parties(&mut out, &givers.iter().map(|giver| giver.0).collect::<Vec<_>>());
    out
}

fn signed_len(side: &Side) -> usize {
    64 * side.batch.task.target.as_ref().unwrap().keys.len() + ID_SIG_BYTES
}

fn parcel(side: &Side, gift: &[u8], to: u32) -> Vec<u8> {
    gift[1 + signed_len(side) + (to as usize - 1) * parcel_len()..][..parcel_len()].to_vec()
}

/// The gifts for a newcomer.
pub fn gifts(side: &Side, to: u32) -> Vec<u8> {
    let givers = side.replies_of(GIVE);
    let each = givers
        .iter()
        .flat_map(|(_, gift)| [&gift[1..1 + signed_len(side)], &parcel(side, gift, to)].concat());
    head(side, &givers).into_iter().chain(each).collect()
}

/// The proof of the move, on these acknowledgements.
pub fn proof(side: &Side, receipts: &[Vec<u8>]) -> Vec<u8> {
    let givers = &side.replies_of(GIVE)[..side.batch.shape.f + 1];
    let each = givers.iter().flat_map(|(_, gift)| gift[1..1 + signed_len(side)].to_vec());
    head(side, givers).into_iter().chain(each).chain(receipts.concat()).collect()
}

/// The sharing that the move makes.
pub fn made(side: &Side) -> Sharing {
    Sharing::made(
        &side.batch.shape.session,
        &side.view,
        side.batch.task.sharing.as_ref().unwrap().key.clone(),
    )
}

/// The points that the givers sent to a newcomer, read with a link seed.
pub fn unwrapped(side: &Side, to: u32, link: &[u8; 64]) -> Vec<(u32, Vec<u32>)> {
    let open = |(giver, gift): &(u32, Vec<u8>)| {
        let parcel = parcel(side, gift, to);
        let secret = decapsulate(&hash::link_kem_seed(link), &parcel[..KEM_BYTES]).unwrap();
        let pad =
            hash::give_pad(&secret, &parcel[..KEM_BYTES], &side.batch.shape.session, &side.view, *giver, to);
        (*giver, attacks_gyre::algebra::minus(&unpack(&parcel, KEM_BYTES, 1280).unwrap(), &pad.0))
    };
    side.replies_of(GIVE).iter().map(open).collect()
}

/// The share of a newcomer, read with a link seed.
pub fn share_of(side: &Side, to: u32, link: &[u8; 64]) -> (u32, Vec<u32>) {
    (to, at(0, &unwrapped(side, to, link)[..side.batch.shape.f + 1]))
}

/// All newcomers take their gifts. It gives the proof.
pub fn taken(world: &mut World, side: &Side, next: &Record) -> Vec<u8> {
    let take = |j| world.take(next, &side.batch.task, j, &gifts(side, j)).unwrap();
    proof(side, &next.committee().parties().into_iter().map(take).collect::<Vec<_>>())
}

/// Gifts of the share zero for a newcomer, under the batch and the view of a true move.
pub fn planted(task: &Task, side: &Side, to: u32, givers: &[Identity]) -> Vec<u8> {
    let (session, view, next) = (side.batch.shape.session, side.view, task.target.as_ref().unwrap());
    let mut out = [session, view].concat();
    put_parties(&mut out, &numbers(givers.len()));
    for (giver, me) in (1..).zip(givers) {
        let (ciphertext, secret) = encapsulate(next.link_key(to), &[giver as u8; 32]).unwrap();
        let pad = hash::give_pad(&secret, &ciphertext, &session, &view, giver, to);
        let parcel = [ciphertext, packed(&pad.0)].concat();
        let digests = digest(OF_GIFT, &parcel).repeat(next.keys.len());
        let sig = me.sign_any(GIVEN, &give_statement(&task.name(), &session, &view, &digests), &[3; 64]);
        out.extend([digests, sig, parcel].concat());
    }
    out
}

/// An acknowledgement under an identity in hand.
pub fn receipt(me: &Identity, name: &[u8; 64], record: &Committee) -> Vec<u8> {
    me.sign_any(STORED, &receipt_statement(name, &record.name()), &[4; 64])
}

/// A record of three parties at f = 1 under a high label, with this source and these identities in hand.
pub fn record_of(world: &mut World, ids: [&Identity; 3], origin: [u8; 64], parent: [u8; 64]) -> Committee {
    let keys = ids.iter().map(|id| id.public.clone()).collect();
    let mut who = Committee { f: 1, t: 3, label: [7; 32], origin, parent, keys, links: Vec::new() };
    who.links =
        ids.iter().map(|id| link_record(id, &world.coins(), &who.purpose().unwrap(), &[5; 64])).collect();
    who
}

/// The same with keys that the adversary draws.
pub fn strangers(world: &mut World, origin: [u8; 64], parent: [u8; 64]) -> (Committee, [Identity; 3]) {
    let ids = [(); 3].map(|_| world.stranger());
    (record_of(world, ids.each_ref(), origin, parent), ids)
}

/// A key whose secret the adversary draws.
pub fn own_key(world: &mut World) -> Sharing {
    let rho = world.coins();
    let mut short = |n: usize| {
        (0..n / 64)
            .flat_map(|_| world.coins::<64>())
            .map(|b| from_signed(b as i32 % 9 - 4))
            .collect::<Vec<_>>()
    };
    let (s1, s2) = (short(1280), short(1536));
    let t = public_vector(&mldsa::sample::expand_a(mldsa::Set::MlDsa65, &rho), &s1, &s2);
    Sharing { key: Key::new(&rho, &t.0).unwrap(), name: [6; 64] }
}

/// The verdict of a verifier on such a key.
pub fn trust(trusted: bool) -> &'static str {
    if trusted { "trusted, a key of the adversary" } else { "the verifier refuses the key" }
}

/// Certificates on a sharing under identities in hand.
pub fn certificates(task: &Task, key: &Sharing, by: &[(u32, Identity)]) -> Vec<(u32, Vec<u8>)> {
    by.iter()
        .map(|(i, me)| (*i, me.sign_any(CERTIFICATE, &key.certificate(&task.name()), &[8; 64])))
        .collect()
}

/// A corrupt host stores a share of its choice under its seed for a record.
pub fn put_share(world: &mut World, record: &Record, party: u32, sharing: &Sharing, s1: Vec<u32>) {
    let committee = record.committee().name();
    let (host, link) = world.own(record, party);
    let link = Box::new(link.into());
    host.store(Share { sharing: sharing.clone(), committee, party, form: Form::Short, s1: Shares(s1), link });
}

/// The share that a corrupt host stores for a record.
pub fn own_share(world: &mut World, record: &Record, party: u32) -> (u32, Vec<u32>) {
    (party, world.read_share(record, party, "read").unwrap())
}

/// One attempt of a batch in which party j holds the share zero, and party k is corrupt. The share of psi of j is its
/// point of xi, and the true holders give psi.
pub fn beside_zero(
    world: &mut World,
    record: &Record,
    sharing: &Sharing,
    j: u32,
    k: u32,
    listed: &[u32],
) -> String {
    let task = record.task(Kind::Sign, Some(sharing), 1, 1);
    let processes: Vec<_> = listed.iter().filter_map(|&i| world.join(record, &task, i)).collect();
    if processes.len() < listed.len() {
        return world.outcome("a party refuses the task");
    }
    let mut side = Side::open(world, &task, processes).unwrap();
    side.lock(world);
    let own = (k, world.inside(side.process(k)).ready[0].xi.0.clone());
    let (c, psi) = responses(world, &mut side);
    let (known, rest): (Vec<_>, Vec<_>) = psi.into_iter().partition(|share| share.0 == j);
    let s1 = key_from_nonce(&at(0, &rest[..2]), &at(0, &[known[0].clone(), own]), &c);
    world.judge(&sharing.key, &s1)
}
