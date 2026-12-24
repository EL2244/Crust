//! One driver for the demo, the tests and the benchmark.
#![allow(dead_code)]
pub mod lie;
pub mod run;

use freshet::dealer::{Dealer, View};
use freshet::members::head;
use freshet::notarization::statement;
use freshet::{Carded, Claim, Holding, Members, Opened, Rows, Setting, Shares, Table, card};
use harness::seed::Seeds;
use mldsa::Set;
use nilas::certificate::Identity;

pub const DOMAIN: [u8; 32] = [7; 32];
pub const FIRST: u64 = 100;
pub const FRAME: [u8; 61] = [b'f'; 61];

pub struct Committee {
    pub setting: Setting,
    pub members: Members,
    pub identities: Vec<Identity>,
    pub seeds: Seeds,
}

pub fn committee(n: usize, seeds: Seeds) -> Committee {
    let setting = Setting::new(n).unwrap();
    let identity = |i| Identity::from_seed(Set::MlDsa65, &seeds.get("identity", i, 0)).unwrap();
    let identities: Vec<_> = (0..n).map(identity).collect();
    let keys: Vec<u8> = identities.iter().flat_map(|i| i.public_key().to_vec()).collect();
    ct::open_slice(&keys);
    Committee { members: Members::new(&setting, &FRAME, &keys).unwrap(), setting, identities, seeds }
}

impl Committee {
    pub fn sign(&self, i: usize, body: &[u8]) -> Vec<u8> {
        let signature = self.identities[i - 1].sign(b"", &self.members.message(i, body), &[0; 32]).unwrap();
        ct::open_slice(&signature);
        signature
    }

    pub fn list(&self, who: &[usize], body: impl Fn(usize) -> Vec<u8>) -> Vec<u8> {
        let mut out = head(&self.setting, who);
        who.iter().for_each(|&i| out.extend(self.sign(i, &body(i))));
        out
    }

    pub fn all(&self) -> Vec<usize> {
        (1..=self.setting.n).collect()
    }

    pub fn card(&self, table: &Table) -> Vec<u8> {
        let body = card::statement(&self.members, &table.tab, &table.terms);
        [&body[65..], &self.list(&self.all()[..self.setting.f + 1], |_| body.clone())].concat()
    }
}

pub struct Session {
    pub table: Table,
    pub holdings: Vec<Holding>,
    pub carded: Carded,
}

/// The views of the ideal dealer, made side by side.
pub fn views(dealer: &Dealer, count: usize, shifts: u16) -> Vec<View> {
    let places: Vec<usize> = (0..count).collect();
    std::thread::scope(|scope| {
        let part = |places: &[usize]| places.iter().map(|&v| dealer.view(v, shifts)).collect::<Vec<_>>();
        let jobs: Vec<_> = places.chunks(count.div_ceil(8)).map(|p| scope.spawn(move || part(p))).collect();
        jobs.into_iter().flat_map(|job| job.join().unwrap()).collect()
    })
}

/// Seals the bytes of a holding and loads them for party me.
pub fn fresh(table: &Table, me: usize, bytes: &[u8]) -> Result<Holding, freshet::Abort> {
    freshet::stored::load(table, me, &freshet::stored::seal_bytes(bytes))
}

pub fn close(c: &Committee, dealer: Dealer, views: &[View]) -> Session {
    let (table, holdings) = dealer.close(views).unwrap();
    ct::open_slice(&table);
    let table = Table::decode(&c.setting, &table).unwrap();
    let holdings = holdings.iter().enumerate().map(|(i, h)| fresh(&table, i + 1, h).unwrap()).collect();
    let carded = Carded::check(&c.setting, &c.members, c.setting.f + 1, &c.card(&table)).unwrap();
    Session { table, holdings, carded }
}

pub fn dealer(c: &Committee, span: usize) -> Dealer {
    Dealer::new(&c.setting, &DOMAIN, &c.seeds.get("dealer", 0, 0), b"note", FIRST, span)
}

pub fn session(c: &Committee, count: usize, span: usize) -> Session {
    let dealer = dealer(c, span);
    let made = views(&dealer, count, 16);
    close(c, dealer, &made)
}

pub fn message(view: u64, block: &[u8]) -> Vec<u8> {
    [&view.to_be_bytes()[..], b"\x04note", block].concat()
}

/// The notarize votes of these parties, one by one, until a notarization forms. It gives the votes read.
pub fn notarize(
    c: &Committee,
    s: &mut Session,
    m: &[u8],
    voters: &[usize],
    mut change: impl FnMut(usize, &mut Vec<u8>),
) -> Option<(Vec<u8>, usize)> {
    let mut rows = Rows::new(&c.setting, &s.table.tab, m);
    let mut signatures = vec![Vec::new(); c.setting.n];
    for (read, &i) in voters.iter().enumerate() {
        let mut vote = s.holdings[i - 1].notarize(&s.table, m).unwrap();
        change(i, &mut vote);
        let body = statement(&s.table.tab, &vote[..32], m);
        signatures[i - 1] = c.sign(i, &body);
        assert!(c.members.verify(i, &body, &signatures[i - 1]));
        rows.add(&c.setting, i, &vote).unwrap();
        if let Some((mut out, who)) = rows.open(&c.setting, voters) {
            out.extend(head(&c.setting, &who));
            who.iter().for_each(|&i| out.extend(&signatures[i - 1]));
            return Some((out, read + 1));
        }
    }
    None
}

pub struct Final {
    pub bytes: Vec<u8>,
    pub read: usize,
    pub missed: Vec<usize>,
    pub decodings: usize,
}

/// The finalize votes of these parties, one by one, until the signature forms.
pub fn finalize(
    c: &Committee,
    s: &mut Session,
    m: &[u8],
    opened: &Opened,
    voters: &[usize],
    mut change: impl FnMut(usize, &mut Vec<u8>),
) -> Option<Final> {
    let mut shares = Shares::new(&c.setting, &s.table.tab, m);
    let coins = c.seeds.get("coins", 0, 0);
    for (read, &i) in voters.iter().enumerate() {
        let mut vote = s.holdings[i - 1].finalize(&s.table, m, opened).unwrap();
        change(i, &mut vote);
        shares.add(&c.setting, i, &vote).unwrap();
        if let Some((bytes, missed)) = shares.assemble(&s.table, opened, &coins, voters) {
            return Some(Final { bytes, read: read + 1, missed, decodings: shares.decodings });
        }
    }
    None
}

pub fn open(c: &Committee, m: &[u8], notarization: &[u8]) -> Opened {
    Claim::check(&c.setting, &c.members, m, notarization).unwrap()
}

/// Passes the finalization to the crate's verifier and to the stock verifiers.
pub fn assert_final(s: &Session, m: &[u8], bytes: &[u8]) {
    assert!(s.carded.verify(m, bytes));
    let place = s.table.terms.place(u64::from_be_bytes(m[..8].try_into().unwrap())).unwrap();
    let at = freshet::PK_LEN * (place / s.table.terms.span);
    let pk = &s.table.terms.keys[at..at + freshet::PK_LEN];
    harness::stock::assert_verifies(pk, b"", &card::salted(&bytes[..48], m), &bytes[48..]);
}
