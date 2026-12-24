//! Hosts of Freshet with a store and a record of votes, and a thief beside them. A play that includes this file also
//! includes the drivers of the crate's tests, as common and support, and shared/freshet.rs as shared.
//!
//! Hosts, records and nullify votes are written here, and no consensus engine runs. Seeds are fixed, and sessions have
//! 2 and 1 spares in place of 48 and 15. The thief interpolates, and makes no use of the short values in the slots.
#![allow(dead_code)]
use crate::common::lie::{bent, element, encoded, row_of};
use crate::common::{Committee, DOMAIN};
use crate::shared::{Found, Keys};
use attacks_varve_freshet::key::{divided, signs};
use freshet::holding::carry;
use freshet::lock::value_at;
use freshet::members::head;
use freshet::notarization::statement;
use freshet::prepare::coordinator::{Checking, card, lives, relay};
use freshet::prepare::party::hello;
use freshet::prepare::{Group, Shape};
use freshet::{Abort, Carded, Claim, Holding, Members, Rows, Setting, Shares, Table, label, stored};
use mldsa::Poly;
use mldsa::ring::{multiply, sub};
use quorum_lock::field::{Elem, decode};
use range_keys::share::{add_values, blend, lagrange, sub_values};
use range_keys::wire::get_values;
use std::collections::BTreeMap;

/// The places in the record of a view. A nullify vote takes the place of the finalize vote.
const SECOND_BLOCK: u8 = 0;
const FIRST_VOTE: u8 = 1;
pub const SECOND_VOTE: u8 = 2;

/// The body of a nullify vote, in place of the form of lists.
pub fn nullify(view: u64) -> Vec<u8> {
    [&[3][..], &view.to_be_bytes()].concat()
}

fn view_of(m: &[u8]) -> u64 {
    u64::from_be_bytes(m[..8].try_into().unwrap())
}

/// An honest host. It casts one vote of each kind in a view, no notarize vote after a nullify vote, and no finalize
/// vote on another block or after a request to notarize one. It calls the crate for the rest.
pub struct Host {
    pub me: usize,
    /// The stored holding.
    pub store: Vec<u8>,
    pub record: BTreeMap<(u64, u8), Vec<u8>>,
    pub holding: Option<Holding>,
}

/// A notarize vote: the voter, the rows with the check, and the signature.
pub type First = (usize, Vec<u8>, Vec<u8>);

impl Host {
    /// A start of the process, which loads the store. The marks in memory are gone.
    pub fn start(&mut self, table: &Table) -> Result<(), Abort> {
        self.holding = None;
        self.holding = Some(stored::load(table, self.me, &self.store)?);
        Ok(())
    }

    /// Tests and writes the record.
    pub fn note(&mut self, view: u64, place: u8, value: &[u8]) -> Result<(), Abort> {
        let old = self.record.entry((view, place)).or_insert(value.to_vec());
        if old == value { Ok(()) } else { Err(Abort::Voted) }
    }

    pub fn notarize(&mut self, c: &Committee, table: &Table, m: &[u8]) -> Result<First, Abort> {
        self.holding.as_ref().ok_or(Abort::Table)?;
        let view = view_of(m);
        if self.record.range((view, 0)..=(view, u8::MAX)).any(|(_, value)| value == b"nullify") {
            return Err(Abort::Voted);
        }
        self.note(view, FIRST_VOTE, m)
            .inspect_err(|_| drop(self.record.insert((view, SECOND_BLOCK), Vec::new())))?;
        let vote = self.holding.as_mut().unwrap().notarize(table, m)?;
        let signature = c.sign(self.me, &statement(&table.tab, &vote[..32], m));
        Ok((self.me, vote, signature))
    }

    /// The finalize vote on a notarization that passes under this setting and this list.
    pub fn finalize_under(
        &mut self,
        (s, members): (&Setting, &Members),
        table: &Table,
        m: &[u8],
        shown: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let opened = Claim::check(s, members, m, shown)?;
        self.holding.as_ref().ok_or(Abort::Table)?;
        let voted = self.record.get(&(view_of(m), FIRST_VOTE));
        if self.record.contains_key(&(view_of(m), SECOND_BLOCK)) || voted.is_some_and(|block| block != m) {
            return Err(Abort::Voted);
        }
        self.note(view_of(m), SECOND_VOTE, &opened.challenge(table)?.mu)?;
        self.holding.as_mut().unwrap().finalize(table, m, &opened)
    }

    pub fn finalize(
        &mut self,
        c: &Committee,
        table: &Table,
        m: &[u8],
        shown: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        self.finalize_under((&c.setting, &c.members), table, m, shown)
    }

    pub fn nullify(&mut self, c: &Committee, view: u64, place: u8) -> Result<Vec<u8>, Abort> {
        self.note(view, place, b"nullify")?;
        Ok(c.sign(self.me, &nullify(view)))
    }
}

/// A session with its hosts.
pub struct Net {
    pub table: Table,
    pub card: Vec<u8>,
    pub carded: Carded,
    pub hosts: Vec<Host>,
}

/// The group of a committee, under the frame of its list.
pub fn group(c: &Committee) -> Group {
    let keys: Vec<u8> = c.identities.iter().flat_map(|i| i.public_key().to_vec()).collect();
    let frame = c.members.message(1, &[])[..61].try_into().unwrap();
    Group::new(&c.setting, Members::new(&c.setting, &frame, &keys).unwrap(), &DOMAIN)
}

/// The nine rounds among all parties. The coordinator follows the crate, and then edits its last request. It gives
/// the first refusal of a party, if there is one.
pub fn prepare(c: &Committee, shape: &Shape, edit: impl FnOnce(&mut Vec<u8>)) -> Result<Net, Abort> {
    let (g, n) = (&group(c), c.setting.n);
    let seed = |round, i| c.seeds.get::<64>("prepare", i, round);
    let public = |round| c.seeds.get::<64>("coordinator", 0, round);
    let lasting = |i| c.seeds.get::<32>("lasting", i, 0);
    let (p, hellos): (Vec<_>, Vec<_>) =
        (1..=n).map(|i| hello(g, i, &seed(1, i), &lasting(i)).unwrap()).unzip();
    let listed = lives(g, &hellos);
    let join = |(i, p): (usize, freshet::prepare::party::Greeted)| {
        let (next, keys, body) = p.join(g, shape, &listed, &seed(2, i), &lasting(i)).unwrap();
        (next, [keys, c.sign(i, &body)].concat())
    };
    let (p, joins): (Vec<_>, Vec<_>) = (1..).zip(p).map(join).unzip();
    let (mut checking, requests) = Checking::new(g, shape, &listed, &joins).unwrap();
    let (mut p, deals): (Vec<_>, Vec<_>) =
        (1..).zip(p).map(|(i, p)| p.deal(g, &requests[i - 1], &seed(3, i), &lasting(i)).unwrap()).unzip();
    (1..).zip(&deals).for_each(|(i, d)| assert!(checking.take(g, i, &d.front, &d.back)));
    for (l, p) in (1..).zip(&mut p) {
        (1..).zip(&deals).for_each(|(i, d)| assert!(p.take(g, i, &d.front, &d.parcels[l - 1]).is_ok()));
    }
    let (p, verdicts): (Vec<_>, Vec<_>) = p.into_iter().map(|p| p.check()).unzip();
    (1..).zip(&verdicts).for_each(|(l, v)| checking.judge(g, l, v));
    let (counted, request) = checking.count(g, public(4)[..32].try_into().unwrap()).unwrap();
    let (p, echoes): (Vec<_>, Vec<_>) = p.into_iter().map(|p| p.echo(g, &request).unwrap()).unzip();
    let (mut next, mut replies, mut columns) = (Vec::new(), Vec::new(), Vec::new());
    for (p, tags) in p.into_iter().zip(relay(g, &echoes)) {
        let (p, reply, sent) = p.spares(g, &tags).unwrap();
        next.push(p);
        replies.push(reply);
        columns.push(sent);
    }
    let judging = counted.spares(g, &replies, &public(6)).unwrap();
    let examined = (0..judging.dealers()).map(|j| judging.examine(g, j)).collect();
    let (planned, request) = judging.plan(g, examined, &public(7)).unwrap();
    let (p, echoes): (Vec<_>, Vec<_>) = next.into_iter().map(|p| p.echo(g, &request).unwrap()).unzip();
    let (p, shares): (Vec<_>, Vec<_>) =
        p.into_iter().zip(relay(g, &echoes)).map(|(p, tags)| p.open(g, &tags).unwrap()).unzip();
    let tabling = planned.open(g, &shares, &public(8)).map_err(|fault| fault.0).unwrap();
    let entries: Vec<_> = (0..tabling.nonces(g)).map(|v| tabling.entry(g, v, 16)).collect();
    let mut request = tabling.close(g, &entries).unwrap().1;
    edit(&mut request);
    let (mut hosts, mut vouches, mut tables) = (Vec::new(), Vec::new(), Vec::new());
    for (i, p) in (1..).zip(p) {
        let sent: Vec<_> = columns.iter().map(|to| to[i - 1].clone()).collect();
        let done = p.vouch(g, &request, &sent, &seed(9, i), &lasting(i))?;
        let store = stored::seal(&done).to_vec();
        hosts.push(Host { me: i, store, record: BTreeMap::new(), holding: None });
        vouches.push(c.sign(i, &done.body));
        tables.push(done.table);
    }
    let table = tables.swap_remove(0);
    let card = card(g, &table, &vouches, c.setting.t).unwrap();
    let carded = Carded::check(&c.setting, &c.members, c.setting.t, &card).unwrap();
    hosts.iter_mut().for_each(|host| host.start(&table).unwrap());
    Ok(Net { table, card, carded, hosts })
}

/// The share of the first key in the bytes of a holding.
pub fn key_share(s: &Setting, bytes: &[u8]) -> Vec<u32> {
    get_values(&bytes[97..97 + s.share_len()], 256 * s.groups).unwrap()
}

impl Net {
    pub fn notarize(&mut self, c: &Committee, m: &[u8], parties: &[usize]) -> Vec<First> {
        parties.iter().filter_map(|&i| self.hosts[i - 1].notarize(c, &self.table, m).ok()).collect()
    }

    /// The finalize votes of the parties that do not refuse.
    pub fn finalize(
        &mut self,
        c: &Committee,
        m: &[u8],
        shown: &[u8],
        parties: &[usize],
    ) -> Vec<(usize, Vec<u8>)> {
        let vote = |&i: &usize| Some((i, self.hosts[i - 1].finalize(c, &self.table, m, shown).ok()?));
        parties.iter().filter_map(vote).collect()
    }

    /// The judge on shares: how many of the found ones are the true shares of parties other than these.
    pub fn true_shares(&self, found: &Found, stores: &[Vec<u8>], but: &[usize]) -> usize {
        let s = &self.table.setting;
        found.0.iter().filter(|(i, v)| !but.contains(i) && **v == key_share(s, &stores[**i - 1])).count()
    }

    pub fn stores(&self) -> Vec<Vec<u8>> {
        self.hosts.iter().map(|host| host.store.clone()).collect()
    }
}

/// A notarization from votes, as any receiver forms it.
pub fn notarization(s: &Setting, table: &Table, m: &[u8], votes: &[First]) -> Option<Vec<u8>> {
    let mut rows = Rows::new(s, &table.tab, m);
    votes.iter().for_each(|(i, vote, _)| rows.add(s, *i, vote).unwrap());
    let (front, who) = rows.open(s, &Vec::from_iter(1..=s.n))?;
    let signature = |i: &usize| votes.iter().find(|v| v.0 == *i).unwrap().2.clone();
    Some([front, head(s, &who), who.iter().flat_map(signature).collect()].concat())
}

/// A finalization from votes, as any receiver forms it.
pub fn finalization(
    c: &Committee,
    t: &Table,
    m: &[u8],
    shown: &[u8],
    votes: &[(usize, Vec<u8>)],
) -> Option<Vec<u8>> {
    let opened = Claim::check(&c.setting, &c.members, m, shown).ok()?;
    let mut shares = Shares::new(&c.setting, &t.tab, m);
    votes.iter().for_each(|(i, vote)| shares.add(&c.setting, *i, vote).unwrap());
    Some(shares.assemble(t, &opened, &[1; 32], &c.all())?.0)
}

/// The polynomial that a notarization shows.
pub fn shown_poly(s: &Setting, shown: &[u8]) -> Vec<Elem> {
    decode(shown, 64, s.f + 1).unwrap()
}

/// The challenge that a party derives from the head of a notarization, read under this setting.
pub fn challenge(table: &Table, m: &[u8], shown: &[u8]) -> Poly {
    let s = &table.setting;
    Claim::read(s, m, &shown[..s.claim_len()]).unwrap().accept().challenge(table).unwrap().c
}

/// s1 from two signatures on one nonce under one shift.
pub fn from_signatures(a: &[u8], b: &[u8]) -> Option<[Poly; 5]> {
    let set = mldsa::Set::MlDsa65;
    let parts = |sig: &[u8]| {
        let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
        assert!(mldsa::encode::sig_decode(set, sig, &mut z, &mut h));
        (z.as_flattened().to_vec(), mldsa::sample::challenge(set, sig))
    };
    let ((mut z, c), (z2, c2)) = (parts(&a[48..]), parts(&b[48..]));
    sub_values(&mut z, &z2);
    let s1 = divided(&z, &std::array::from_fn(|j| sub(c[j], c2[j])))?;
    Some(std::array::from_fn(|r| s1[256 * r..256 * (r + 1)].try_into().unwrap()))
}

/// A finalize vote as the thief files it.
pub struct Second {
    /// The party under whose number the pad was formed.
    pub by: usize,
    /// The party whose row and share it holds.
    pub of: usize,
    pub m: Vec<u8>,
    pub c: Poly,
    pub vote: Vec<u8>,
}

pub fn filed(m: &[u8], c: &Poly, votes: Vec<(usize, Vec<u8>)>) -> Vec<Second> {
    let one = |(i, vote)| Second { by: i, of: i, m: m.to_vec(), c: *c, vote };
    votes.into_iter().map(one).collect()
}

/// The adversary: the vote keys and the stored holdings of the parties that it holds.
pub struct Thief<'a> {
    pub keys: Keys<'a>,
    pub states: BTreeMap<usize, Vec<u8>>,
    pub found: Found,
}

impl<'a> Thief<'a> {
    /// It corrupts these parties.
    pub fn new(c: &'a Committee, net: &Net, corrupt: &[usize]) -> Thief<'a> {
        let states: BTreeMap<_, _> = corrupt.iter().map(|&i| (i, net.hosts[i - 1].store.clone())).collect();
        let found = Found(states.iter().map(|(i, bytes)| (*i, key_share(&c.setting, bytes))).collect());
        Thief { keys: Keys { c, held: corrupt.to_vec() }, states, found }
    }

    fn holdings<'b>(&'b self, table: &'b Table) -> impl Iterator<Item = (usize, Holding)> + 'b {
        self.states.iter().map(|(i, bytes)| (*i, stored::load(table, *i, bytes).unwrap()))
    }

    /// True notarize votes of its parties, on any message.
    pub fn notarize(&self, table: &Table, m: &[u8]) -> Vec<First> {
        let vote = |(i, mut holding): (usize, Holding)| {
            let vote = holding.notarize(table, m).unwrap();
            let signature = self.keys.sign(i, &statement(&table.tab, &vote[..32], m));
            (i, vote, signature)
        };
        self.holdings(table).map(vote).collect()
    }

    /// True finalize votes of its parties, on any head.
    pub fn finalize(&self, table: &Table, m: &[u8], shown: &[u8]) -> Vec<(usize, Vec<u8>)> {
        let s = &table.setting;
        let opened = Claim::read(s, m, &shown[..s.claim_len()]).unwrap().accept();
        self.holdings(table)
            .map(|(i, mut holding)| (i, holding.finalize(table, m, &opened).unwrap()))
            .collect()
    }

    /// A notarization on this polynomial. It signs the checks of its own parties, and fills the list up to T with the
    /// first of these votes.
    pub fn forge(&self, table: &Table, m: &[u8], poly: &[Elem], votes: &[First]) -> Vec<u8> {
        let (s, dig) = (&table.setting, label::digest(&table.tab, m));
        let body = |i: usize| statement(&table.tab, &label::check(&dig, 0, i as u8, &value_at(poly, i)), m);
        let mut list: BTreeMap<_, _> =
            self.keys.held.iter().map(|&i| (i, self.keys.sign(i, &body(i)))).collect();
        for (i, _, signature) in votes {
            if list.len() < s.t {
                list.entry(*i).or_insert(signature.clone());
            }
        }
        let who: Vec<usize> = list.keys().copied().take(s.t).collect();
        let signatures = list.into_values().take(s.t).flatten().collect();
        [table.tab.to_vec(), encoded(poly), head(s, &who), signatures].concat()
    }

    /// The polynomial that meets the shown one at these f points and nowhere else.
    pub fn bend(&self, s: &Setting, shown: &[u8], at: &[usize]) -> Vec<Elem> {
        bent(&shown_poly(s, shown), at, &element(1))
    }

    /// Splits parties for two challenges. The first part holds those whose shares are found, and as many others as
    /// make e + 1 points beside the thief's own.
    pub fn split(&self, s: &Setting, parties: &[usize]) -> (Vec<usize>, Vec<usize>) {
        let (mut first, mut others): (Vec<_>, Vec<_>) =
            parties.iter().partition(|i| self.found.0.contains_key(i));
        let need = (s.degree + 1).saturating_sub(first.len() + self.states.len()).min(others.len());
        first.extend(others.drain(..need));
        (first, others)
    }

    /// Reads the finalize votes on one nonce. T rows give all pads. A found share carries its party's answer to each
    /// other challenge, e + 1 answers to one challenge fix its polynomials, and an answer to another then shows a share.
    pub fn read(&mut self, table: &Table, votes: &[Second]) {
        let s = &table.setting;
        let rows: BTreeMap<_, _> = votes.iter().map(|v| (v.of as u32, row_of(s, 1, &v.vote))).collect();
        if rows.len() < s.t {
            return;
        }
        let (at, rows): (Vec<u32>, Vec<_>) = rows.into_iter().take(s.t).unzip();
        let weights = s.weights(&at, 0);
        let psi: Vec<Elem> =
            (0..=s.f).map(|e| carry(&rows.iter().map(|row| row[e]).collect::<Vec<_>>(), &weights)).collect();
        let clear = |v: &Second| {
            let mut values = get_values(&v.vote[v.vote.len() - s.share_len()..], 256 * s.groups).unwrap();
            let dig = label::digest(&table.tab, &v.m);
            sub_values(&mut values, &label::pad(&dig, v.by as u8, &value_at(&psi, v.of), 256 * s.groups));
            (v.of, v.c, values)
        };
        let answers: Vec<_> = votes.iter().map(clear).collect();
        self.answers(s, &answers);
    }

    /// The same on answers in clear: party, challenge and share of the response.
    pub fn answers(&mut self, s: &Setting, answers: &[(usize, Poly, Vec<u32>)]) {
        let gap = |a: &Poly, b: &Poly| -> Poly { std::array::from_fn(|j| sub(a[j], b[j])) };
        loop {
            let before = self.found.0.len();
            for (_, c, _) in answers {
                let mut points = BTreeMap::new();
                for (i, other, z) in answers {
                    let mut z = z.clone();
                    if let (true, Some(share)) = (other != c, self.found.0.get(i)) {
                        let times = |part: &[u32]| multiply(&gap(c, other), part.try_into().unwrap());
                        add_values(&mut z, &share.chunks(256).flat_map(times).collect::<Vec<_>>());
                    } else if other != c {
                        continue;
                    }
                    points.insert(*i as u32, z);
                }
                let direct = |i: usize| answers.iter().find(|a| a.0 == i && a.1 == *c).map(|a| a.2.clone());
                let (at, rows): (Vec<u32>, Vec<_>) = points.into_iter().take(s.degree + 1).unzip();
                for (i, other, z) in answers.iter().filter(|a| a.1 != *c) {
                    let through = || blend(&rows, &lagrange(&at, *i as u32), 0, z.len());
                    let known = direct(*i).or_else(|| (at.len() > s.degree).then(through));
                    if let (Some(known), false) = (known, self.found.0.contains_key(i)) {
                        let mut moved = z.clone();
                        sub_values(&mut moved, &known);
                        self.found.0.extend(divided(&moved, &gap(other, c)).map(|share| (*i, share)));
                    }
                }
            }
            if self.found.0.len() == before {
                return;
            }
        }
    }

    /// Whether the shares found so far sign this message.
    pub fn signs(&self, net: &Net, m: &[u8]) -> bool {
        self.found.key(&net.table.setting).is_some_and(|s1| signs(&net.carded, &s1, m))
    }
}
