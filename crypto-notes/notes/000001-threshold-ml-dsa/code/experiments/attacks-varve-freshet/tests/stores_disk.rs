//! Freshet beside stores that are torn, swapped or written, and beside builds that differ. All parties prepare a
//! session by the calls of the crate. The thief runs the links and holds what each play names.
#[path = "../../../freshet/tests/common/mod.rs"]
mod common;
#[path = "shared/freshet.rs"]
mod shared;
#[path = "shared/stores.rs"]
mod stores;
#[path = "../../../freshet/tests/support/mod.rs"]
mod support;

use attacks_varve_freshet::key::divided;
use attacks_varve_freshet::outcome;
use common::lie::through;
use common::{Committee, FIRST, committee, message};
use freshet::card::salted;
use freshet::lock::value_at;
use freshet::stored::CHECK;
use freshet::{Abort, Claim, Holding, label};
use harness::seed::Seeds;
use mldsa::{Set, hash, sample};
use quorum_lock::field::{Elem, ZERO};
use range_keys::share::sub_values;
use range_keys::wire::get_values;
use stores::*;
use support::shape;

fn session(n: usize, views: usize) -> (Committee, Net) {
    let c = committee(n, Seeds::Fixed("disk"));
    let net = prepare(&c, &shape(views, views, 2, 1), |_| ()).unwrap();
    (c, net)
}

fn block(place: usize) -> Vec<u8> {
    message(FIRST + place as u64, b"block")
}

fn no_vote(place: usize) -> Vec<u8> {
    message(FIRST + place as u64, b"a block with no vote")
}

/// The first f parties are corrupt. The stores of some others hold zeros in the record of one view each. The thief
/// takes the pad of a zero key off their finalize votes and divides by the challenge.
#[test]
fn torn_holdings() {
    let play = |n: usize, many: bool| {
        let (c, mut net) = session(n, 6);
        let (s, all, stores) = (&c.setting, c.all(), net.stores());
        let mut thief = Thief::new(&c, &net, &all[..s.f]);
        let torn = if many { s.slots } else { 1 };
        let text = format!("N = {n}, torn stores {torn}");
        for place in 0..torn {
            let (i, m, at) = (s.f + 1 + place, block(place), 97 + s.share_len() + s.record_len() * place);
            net.hosts[i - 1].store[at..at + s.record_len()].fill(0);
            if let Err(why) = net.hosts[i - 1].start(&net.table) {
                return format!("{text}: the load is refused ({why:?})");
            }
            let others: Vec<_> = all[s.f..].iter().copied().filter(|&j| j != i).collect();
            let votes = [thief.notarize(&net.table, &m), net.notarize(&c, &m, &others)].concat();
            let shown = notarization(s, &net.table, &m, &votes).unwrap();
            let vote = net.finalize(&c, &m, &shown, &[i]).remove(0).1;
            let mut values = get_values(&vote[vote.len() - s.share_len()..], 256 * s.groups).unwrap();
            sub_values(
                &mut values,
                &label::pad(&label::digest(&net.table.tab, &m), i as u8, &ZERO, 256 * s.groups),
            );
            thief.found.0.insert(i, divided(&values, &challenge(&net.table, &m, &shown)).unwrap());
        }
        let shares = net.true_shares(&thief.found, &stores, &all[..s.f]);
        format!("{text}: honest shares {shares}, a forgery passes: {}", thief.signs(&net, &no_vote(5)))
    };
    let both = |n| [play(n, false), play(n, true)];
    outcome("freshet-torn", &[4, 7, 10, 16].into_iter().flat_map(both).collect::<Vec<_>>());
}

/// Host i signs a check on a value that is not its own. The thief draws a second polynomial through this value and the
/// true values of as many honest parties as its degree allows, and shows two notarizations in each view.
struct Bent<'a> {
    c: &'a Committee,
    net: Net,
    thief: Thief<'a>,
    i: usize,
}

impl Bent<'_> {
    /// "value" gives the value under the check of i, from the true polynomial. "between" runs after the notarize
    /// votes. "shows" names the party whose share the finalize vote of i holds, if it holds one.
    fn views(
        mut self,
        value: impl Fn(&[Elem]) -> Elem,
        mut before: impl FnMut(&mut Net),
        mut between: impl FnMut(&mut Net),
        shows: Option<usize>,
    ) -> String {
        let (c, s, i, stores) = (self.c, &self.c.setting, self.i, self.net.stores());
        let corrupt = self.thief.keys.held.clone();
        let others: Vec<_> = c.all().into_iter().filter(|j| *j != i && !corrupt.contains(j)).collect();
        let (net, thief) = (&mut self.net, &mut self.thief);
        for place in 0..3 {
            let m = block(place);
            before(net);
            let (own, votes) = (net.notarize(c, &m, &[i]), net.notarize(c, &m, &others));
            between(net);
            let one = [thief.notarize(&net.table, &m), votes.clone()].concat();
            let one = notarization(s, &net.table, &m, &one).unwrap();
            let phi = shown_poly(s, &one);
            let points = [&[i], &others[..s.f]].concat();
            let values: Vec<_> =
                points.iter().map(|&j| if j == i { value(&phi) } else { value_at(&phi, j) }).collect();
            let two = thief.forge(&net.table, &m, &through(s, &points, &values), &[own, votes].concat());
            if let Err(why) = Claim::check(s, &c.members, &m, &two) {
                return format!("the second notarization is refused ({why:?})");
            }
            let parties = if shows == Some(i) { [&others[..], &[i]].concat() } else { others.clone() };
            let (early, late) = thief.split(s, &parties);
            let (c1, c2) = (challenge(&net.table, &m, &one), challenge(&net.table, &m, &two));
            let first = [thief.finalize(&net.table, &m, &one), net.finalize(c, &m, &one, &early)].concat();
            let mut votes = filed(&m, &c1, first);
            votes.extend(filed(&m, &c2, net.finalize(c, &m, &two, &late)));
            if let Some(of) = shows.filter(|&of| of != i) {
                let vote = net.finalize(c, &m, &two, &[i]).remove(0).1;
                votes.push(Second { by: i, of, m: m.clone(), c: c2, vote });
            }
            thief.read(&net.table, &votes);
            if thief.signs(net, &no_vote(3)) {
                return format!("two salts pass, and a forgery passes after view {}", place + 1);
            }
        }
        let shares = net.true_shares(&thief.found, &stores, &corrupt);
        format!("two salts pass, honest shares after three views {shares}, {} needed to interpolate", s.slots)
    }
}

/// The first f parties are corrupt. The last host finds the whole holding of honest party f + 1 in its store. It loads
/// it under its own place, or under the number that the string names. The crate votes under the number in the string,
/// so a load with no test gives the second row. The variant votes under the place of the host, as the steps do.
#[test]
fn the_holding_of_another_party() {
    let play = |n: usize, own_place: bool| {
        let (c, mut net) = session(n, 4);
        let (f, j) = (c.setting.f, c.setting.f + 1);
        let thief = Thief::new(&c, &net, &c.all()[..f]);
        let string = net.hosts[j - 1].store.clone();
        let text = format!("N = {n}, place from the {}", if own_place { "host" } else { "string" });
        match freshet::stored::load(&net.table, if own_place { n } else { string[0] as usize }, &string) {
            Ok(holding) => net.hosts[n - 1].holding = Some(holding),
            Err(why) => return format!("{text}: the load is refused ({why:?})"),
        }
        let gain = Bent { c: &c, net, thief, i: n }.views(|phi| value_at(phi, j), |_| (), |_| (), Some(j));
        format!("{text}: {gain}")
    };
    let both = |n| [play(n, true), play(n, false)];
    outcome("freshet-other-holding", &[4, 7, 10, 13, 16].into_iter().flat_map(both).collect::<Vec<_>>());
}

/// What the writer does to the store of the last host, which it cannot read.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Write {
    Nothing,
    /// It writes a whole holding of zeros with its check, and the host starts again.
    Over,
    /// It does so before each notarize vote, and then moves the true file back. The host starts again each time.
    AndBack,
}

/// The first f parties are corrupt, or one fewer.
#[test]
fn a_writer_of_the_store() {
    let play = |n: usize, fewer: usize, write: Write| {
        let (c, net) = session(n, 4);
        let s = &c.setting;
        let thief = Thief::new(&c, &net, &c.all()[..s.f - fewer]);
        let mut known = Holding::head(n, &net.table.tab, &[0; 32], &vec![0; 256 * s.groups]).to_vec();
        known.extend(vec![0; 4 * s.record_len()]);
        known.extend(nilas::hash::g(b"freshet/stored", &known, CHECK));
        let aside = net.hosts[n - 1].store.clone();
        let put = |net: &mut Net, bytes: &[u8]| {
            net.hosts[n - 1].store = bytes.to_vec();
            net.hosts[n - 1].start(&net.table).unwrap();
        };
        let before = |net: &mut Net| put(net, if write == Write::Nothing { &aside } else { &known });
        let between = |net: &mut Net| put(net, if write == Write::Over { &known } else { &aside });
        let shows = (write != Write::Over).then_some(n);
        let gain = Bent { c: &c, net, thief, i: n }.views(|_| ZERO, before, between, shows);
        format!("N = {n}, corrupt {}, writes {write:?}: {gain}", s.f - fewer)
    };
    let mut got = Vec::new();
    for n in [4, 7, 10, 13, 16, 25] {
        got.extend([Write::Over, Write::AndBack, Write::Nothing].map(|write| play(n, 0, write)));
    }
    got.extend([play(10, 1, Write::AndBack), play(16, 1, Write::AndBack)]);
    got.extend([play(5, 0, Write::AndBack), play(11, 0, Write::AndBack)]);
    outcome("freshet-writer", &got);
}

/// The writer changes one byte of the share at a time, and sees whether the host comes up again.
#[test]
fn blind_writes_read_the_store() {
    let play = |n: usize, stops: bool| {
        let (c, mut net) = session(n, 1);
        let (len, truth) = (c.setting.share_len(), net.hosts[0].store.clone());
        let (mut read, mut loads) = (vec![0; 97], 0);
        'bytes: for at in 97..97 + len {
            for guess in 0..=255 {
                net.hosts[0].store[at] = guess;
                loads += 1;
                match net.hosts[0].start(&net.table) {
                    Ok(()) => break,
                    Err(Abort::Malformed) if stops => break 'bytes,
                    Err(_) => (),
                }
            }
            read.push(net.hosts[0].store[at]);
        }
        let right = (97..read.len()).filter(|&at| read[at] == truth[at]).count();
        let host = if stops { "stops at a refused load" } else { "loads again" };
        format!("N = {n}, the host {host}: {right} of {len} bytes of the share, loads {loads}")
    };
    outcome("freshet-blind-writes", &[play(10, false), play(10, true), play(16, false), play(16, true)]);
}

/// Nobody is corrupt. Party i moves to a new build before the view at place i. An outsider takes the finalize votes of
/// the moved parties as answers under a salt of 32 bytes, which is what the changed build of the variant signs.
#[test]
fn a_change_of_build() {
    let play = |n: usize, erases: bool| {
        let (c, mut net) = session(n, n + 1);
        let (s, all, stores) = (&c.setting, c.all(), net.stores());
        let mut outsider = Thief::new(&c, &net, &[]);
        let text = format!("N = {n}, holdings {}", if erases { "erased at the change" } else { "kept" });
        let mut counts = Vec::new();
        for place in 1..n {
            let m = block(place);
            net.hosts[place - 1].store.retain(|_| !erases);
            assert_eq!(net.hosts[place - 1].start(&net.table).is_err(), erases);
            let votes = net.notarize(&c, &m, &all);
            let Some(shown) = notarization(s, &net.table, &m, &votes) else {
                return format!("{text}: shares by view {counts:?}, then no locked notarization");
            };
            let front = &shown[..s.claim_len()];
            let old = Claim::read(s, &m, front).unwrap().accept().challenge(&net.table).unwrap();
            let salt = label::salt(&label::digest(&net.table.tab, &m), &front[64..]);
            let mu = hash::mu(&net.table.keys[0].tr, b"", &salted(&salt[..32], &m)).unwrap();
            let new =
                sample::challenge(Set::MlDsa65, &hash::commitment_hash(Set::MlDsa65, &mu, &old.entry.w1));
            let mut votes = filed(&m, &new, net.finalize(&c, &m, &shown, &all[..place]));
            votes.extend(filed(&m, &old.c, net.finalize(&c, &m, &shown, &all[place..])));
            outsider.read(&net.table, &votes);
            counts.push(net.true_shares(&outsider.found, &stores, &[]));
            if outsider.signs(&net, &no_vote(n)) {
                return format!("{text}: shares by view {counts:?}, a forgery passes");
            }
        }
        format!("{text}: shares by view {counts:?}, no forgery")
    };
    let both = |n| [play(n, false), play(n, true)];
    outcome("freshet-builds", &[4, 7, 10, 16].into_iter().flat_map(both).collect::<Vec<_>>());
}
