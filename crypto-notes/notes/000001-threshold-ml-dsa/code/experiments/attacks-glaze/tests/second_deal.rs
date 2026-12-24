//! A second dealer copies the public key (specs/glaze.md, section 11). The key lies at 8 of 8, and all holders but party
//! 0 are corrupt. The crate leaves names, approvals and drops to its caller, so the host of party 0 is a short model
//! here. The application approves one message, for the second deal alone, and the cheaters ask the pool of the first
//! deal for it. Sessions are those of the crate, on dealt coins that are moved so that each attempt can be called.
use attacks_glaze::plain::{Scored, start};
use attacks_glaze::plain::{World, combine, each, head, load, release, reveal};
use attacks_glaze::{honest, report};
use glaze::session::{Key, Signer, group_digest};
use harness::seed::Seeds;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Rule {
    /// No key is taken under a name g that the host holds from another deal, at the party of this key.
    OneDeal,
    /// The same over all parties of the host.
    AllParties,
    /// An approval serves the party of its deal alone.
    OneParty,
    /// Reveal compares the deal of the approval with that of the pool.
    Compare,
    /// A drop ends the pools of its key.
    DropPools,
    /// A taking ends what a dropped name has left under g.
    Clear,
}
use Rule::*;

/// A deal as the host files it: the dealer, the name g, the party and the signer set.
#[derive(Clone, PartialEq)]
struct Entry(&'static str, [u8; 64], usize, Vec<usize>);

struct Host {
    dropped: &'static [Rule],
    held: Vec<Entry>,
    pools: Vec<Entry>,
    approvals: Vec<(Entry, Vec<u8>)>,
}

impl Host {
    fn keeps(&self, rule: Rule) -> bool {
        !self.dropped.contains(&rule)
    }

    fn take(&mut self, dealer: &'static str, key: &Key) -> Option<Entry> {
        let entry = Entry(dealer, key.group, key.id, key.set.clone());
        let bars = |e: &Entry| e.1 == entry.1 && (e.2 == entry.2 || self.keeps(AllParties));
        if self.keeps(OneDeal) && self.held.iter().any(bars) {
            return None;
        }
        if self.keeps(Clear) {
            self.pools.retain(|pool| pool.1 != entry.1 || self.held.contains(pool));
        }
        self.held.push(entry.clone());
        Some(entry)
    }

    fn drop_key(&mut self, entry: &Entry) {
        self.held.retain(|e| e != entry);
        self.approvals.retain(|a| a.0.1 != entry.1);
        if self.keeps(DropPools) {
            self.pools.retain(|pool| pool != entry);
        }
    }

    /// The approval that the host passes to Reveal on this pool.
    fn approved(&self, pool: &Entry, message: &[u8]) -> Option<&[u8]> {
        let fits = |(e, m): &&(Entry, Vec<u8>)| {
            (&e.1, &e.3, &m[..]) == (&pool.1, &pool.3, message)
                && (e.2 == pool.2 || !self.keeps(OneParty))
                && (e.0 == pool.0 || !self.keeps(Compare))
        };
        self.approvals.iter().find(fits).filter(|_| self.pools.contains(pool)).map(|a| &a.1[..])
    }
}

const MESSAGE: &[u8] = b"approved for the second deal";

/// The second deal goes to the party of the first, or to another party of the host, which has number 1 on the second
/// list. It comes after a drop of the first key or beside it.
fn second_deal(dropped: &'static [Rule], copied: bool, party: usize, drop_first: bool) -> &'static str {
    let [w, other] = ["first", "second"].map(|name| World::dealt(8, Seeds::Fixed(name)));
    let mut host = Host { dropped, held: Vec::new(), pools: Vec::new(), approvals: Vec::new() };
    let first = host.take("first", &w.stores[0]).unwrap();
    let (id, mut coins) = w.coins(0, 4);
    honest::into_window(&mut coins);
    let mut s = w.processes(&id, &coins);
    w.pool(&mut s, &id, 4, |_| 0).unwrap();
    host.pools.push(first.clone());
    if drop_first {
        host.drop_key(&first);
    }
    // The second dealer hands a share of a key of its own, under the first public key if it copies this.
    let (group, pool) = (if copied { &w.group } else { &other.group }, [1; 32]);
    let spare = honest::deal_coins(&other.seeds.get("coins", 0, 0), group, 4 * group.per_block());
    let mut key = load(group, &other.stores[party]);
    key.group = group_digest(group);
    let Some(second) = host.take("second", &key) else { return "the second deal is refused" };
    let mut loaded = Signer::new(group.clone(), key);
    loaded.take_coins(spare.coins(pool, &w.set, party));
    loaded.pool_start(&start(&pool, &w.set, 4), &[2; 32]).expect("the crate takes the second key");
    host.approvals.push((second, MESSAGE.to_vec()));
    let Some(approved) = host.approved(&first, MESSAGE) else { return "no approval for the first pool" };
    for b in 0..4 {
        let commits = each(&mut s, |i, x| x.commit(&head(&id, b), &w.bytes("commit", i, b as u64))).unwrap();
        let (reveal, sums) = reveal(&w.group, &id, b, MESSAGE, &commits);
        let pads = each(&mut s, |i, x| x.reveal(&reveal, if i == 0 { approved } else { MESSAGE })).unwrap();
        let request = [head(&id, b), pads.concat()].concat();
        let scores = each(&mut s, |i, x| x.score(&request, &w.bytes("score", i, b as u64))).unwrap();
        let block = Scored { id, b, message: MESSAGE.to_vec(), commits, reveal, sums, pads, request, scores };
        let Some((_, pick, request)) = w.first_call(&block) else { continue };
        let sig = combine(&w.group, &pick, &release(&mut s, &request).unwrap().1);
        if sig.is_some_and(|sig| harness::stock::verifies(&w.group.public().pk, b"", MESSAGE, &sig)) {
            return "a signature under the first key";
        }
    }
    "no signature"
}

const SIGNED: &str = "a signature under the first key";
const REFUSED: &str = "the second deal is refused";
const NONE: &str = "no approval for the first pool";

#[test]
fn an_approval_for_a_second_deal() {
    for (dropped, copied, party, drop_first, expected) in [
        (&[OneDeal, Compare][..], true, 0, false, SIGNED),
        (&[OneDeal, Compare], false, 0, false, NONE),
        (&[OneDeal], true, 0, false, NONE),
        (&[Compare], true, 0, false, REFUSED),
        (&[], true, 0, false, REFUSED),
        (&[AllParties, OneParty, Compare], true, 1, false, SIGNED),
        (&[AllParties, OneParty], true, 1, false, NONE),
        (&[AllParties, Compare], true, 1, false, NONE),
        (&[OneParty, Compare], true, 1, false, REFUSED),
        (&[DropPools, Clear, Compare], true, 0, true, SIGNED),
        (&[DropPools, Clear], true, 0, true, NONE),
        (&[DropPools, Compare], true, 0, true, NONE),
        (&[Clear, Compare], true, 0, true, NONE),
        (&[], true, 0, true, NONE),
    ] {
        let play = format!(
            "dropped {dropped:?}, {} key, to party {party}{}",
            if copied { "a copied" } else { "another" },
            if drop_first { ", after a drop" } else { "" }
        );
        report(&play, second_deal(dropped, copied, party, drop_first), expected);
    }
}

/// Coins name the public key, the set and the party. So a process of the first deal takes those of the second dealer.
#[test]
fn coins_of_a_second_deal() {
    let [w, other] = ["first", "second"].map(|name| World::dealt(8, Seeds::Fixed(name)));
    for (key, group, expected) in [("a copied", &w.group, "Ok(())"), ("another", &other.group, "Err(Key)")] {
        let coins = honest::deal_coins(&other.seeds.get("coins", 0, 0), group, group.per_block());
        let first = w.process(0, &[1; 32], &coins).pool_start(&start(&[1; 32], &w.set, 1), &[2; 32]);
        report(&format!("Pool1 on coins dealt under {key} key"), &format!("{:?}", first.map(drop)), expected);
    }
}
