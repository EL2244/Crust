//! A synthetic chain, with payments that can be mined in its next block.
use tower::archive::Archive;
use tower::bundle::Block;
use tower::net::{Net, Params};
use tower::signer::Signature;
use tower::synthetic::{filler, one_time_avk, Coins, Owner};
use tower::wallet::{plan, FromArchive, Payment, Version};
use tower::word::W;

/// The tower's parameters, with the history proof of 16,384 rows and r signature checks in S.
pub fn ledger(r: usize) -> Net {
    Net::new(Params { k: 16384, r, ..Params::standard() })
}

/// A payment of two notes: its number of groups, the threshold and size of its account, the block in which its notes
/// are born, and the length of the chain at its anchor.
#[derive(Clone, Copy)]
pub struct Kind {
    pub groups: usize,
    pub t: usize,
    pub members: usize,
    pub born: u64,
    pub anchor: u64,
}
pub struct Paid {
    pub version: Version,
    /// One for each row of the quorum.
    pub signatures: Vec<Signature>,
}

/// A chain of `tip` blocks with `other` words of other payments in each epoch. `see` is shown each block with the chain that ends
/// in it.
pub fn run(net: &Net, tip: u64, other: u64, kinds: &[Kind], mut see: impl FnMut(&Block, &Archive)) -> (Archive, Vec<Paid>) {
    let mut payers = vec![];
    for (i, k) in kinds.iter().enumerate() {
        let mut coins = Coins::new(1, 1 + i as u64);
        let seeds: Vec<W> = (0..k.members).map(|_| coins.word()).collect();
        let owner =
            if k.members == 1 { Owner::single(net, seeds[0]) } else { Owner::shared(net, &seeds, k.t as u64, coins.word()) };
        let notes = [0, 1].map(|j| owner.mint(net, j, coins.word(), coins.word(), 1_000_000));
        payers.push((owner, notes, coins));
    }
    let (mut chain, mut coins) = (Archive::new(net), Coins::new(1, 0));
    for h in 0..tip {
        let mut block = Block::default();
        if h % net.epoch_len() == net.epoch_len() / 2 {
            block.stamps = filler(net, &mut coins, &chain, other);
        }
        block.mints = kinds.iter().zip(&payers).filter(|y| y.0.born == h).flat_map(|y| y.1 .1.map(|n| n.0)).collect();
        chain.push(net, &block).expect("a valid block");
        see(&block, &chain);
    }
    let mut paid = vec![];
    for (k, (owner, notes, mut coins)) in kinds.iter().zip(payers) {
        let (own, feemax, payees) = (owner.account.address(net, 2).pk(net), 20_000, (net.p.c * k.groups - 3) as u64);
        let mut outputs: Vec<_> = (0..payees).map(|_| (coins.word(), 1000, coins.word())).collect();
        outputs.push((own, 2_000_000 - feemax - 1000 * payees, coins.word()));
        let q = Payment { inputs: vec![(0, notes[0].1), (1, notes[1].1)], outputs, feemax, change_pk: own, ..Payment::default() };
        let unspent = |mk| chain.unspent(net, mk);
        let plan = plan(net, &owner.account, &unspent, net.ep(k.anchor), &q, coins.word(), &one_time_avk(net)).unwrap();
        // the last t seats sign
        let seats: Vec<usize> = (k.members - k.t..k.members).collect();
        let mut signatures = owner.sign(net, &plan.request, &seats).unwrap();
        signatures.resize(net.p.r, signatures.last().unwrap().clone());
        let (rows, advice) = (owner.quorum.rows(net, &seats), FromArchive(net, &chain, k.anchor));
        let version = plan.version(net, &owner.account, chain.anchor(k.anchor).unwrap(), &advice, &rows, 10_000).unwrap();
        paid.push(Paid { version, signatures });
    }
    (chain, paid)
}
