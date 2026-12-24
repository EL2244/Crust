//! A light client walks a small chain: it skips two epochs, passes a turn to a new committee, and takes a
//! header of the new term. A server that nobody trusts gathers the signatures and serves the lists.

use chain_core::{
    NONE,
    bytes::get_u64,
    client::Client,
    committee::{Committee, Member, quorum},
    ext, hash,
    header::{HEADER, Header, domain_after, epoch},
    list,
    vote::{self, Proposal, Subject},
};
use harness::{
    Meter, Phase, To,
    meter::present,
    seed::Seeds,
    stock::{self, Set, Signer},
};

const LENGTH: u64 = 10;
const N: usize = 4;
/// The number of the client on the meter, after the validators.
const CLIENT: usize = N;

fn committee(term: u64, seeds: Seeds) -> (Committee, Vec<Signer>) {
    let signers: Vec<_> =
        (0..N).map(|i| Signer::from_seed(Set::MlDsa65, &seeds.get("vote", i, term))).collect();
    let member = |(i, signer): (usize, &Signer)| Member {
        id: hash::identity(&[term as u8, i as u8]),
        key: signer.public_key().try_into().expect("the length of a key"),
    };
    (Committee::new(signers.iter().enumerate().map(member).collect()).expect("identities differ"), signers)
}

/// What a validator signs for a final header: its finalize vote in view 7, or its attestation.
fn body(header: &Header, attest: bool) -> Vec<u8> {
    let digest = header.digest();
    if attest {
        return vote::attestation(header.height, &digest);
    }
    let proposal =
        Proposal { epoch: epoch(LENGTH, header.height), view: 7, parent: 6, payload: digest.to_vec() };
    vote::body(&Subject::Finalize(proposal))
}

/// The server asks the members for their signatures, and lists a quorum of the valid ones.
fn gather(
    meter: &mut Meter,
    (members, signers): &mut (Committee, Vec<Signer>),
    header: &Header,
    attest: bool,
) -> Result<Vec<u8>, &'static str> {
    let (ids, ask) = ([0, 1, 2, 3], header.encode());
    let message = |i| vote::message(&header.domain, i, &body(header, attest));
    let replies = meter.round(&ids, signers, To::All(&ask), |i, signer, asked| {
        // A validator signs for headers of its own chain alone.
        if asked == ask { Ok(signer.sign(b"", &message(i))) } else { Err(()) }
    });
    let valid = |(i, reply): (usize, Option<Vec<u8>>)| {
        reply.filter(|s| ext::verify(&members.members()[i].key, &message(i), s)).map(|s| (i, s))
    };
    let votes: Vec<_> = present(replies).into_iter().enumerate().filter_map(valid).take(quorum(N)).collect();
    let who: Vec<usize> = votes.iter().map(|vote| vote.0).collect();
    let mut out = list::encode_head(N, &who).ok_or("the signers are out of order")?;
    for (i, signature) in &votes {
        stock::assert_verifies(&members.members()[*i].key, b"", &message(*i), signature);
        out.extend(signature);
    }
    Ok(out)
}

/// The client reads a header, then a view and a parent view with a finalization, or attestations with a
/// committee. It gives the header that it took.
fn read(client: &mut Client, input: &[u8]) -> Option<Header> {
    let header = Header::decode(input.get(..HEADER)?)?;
    let rest = &input[HEADER..];
    let taken = if header.is_turn() {
        let n = client.committee().size();
        let (attestations, next) = rest.split_at_checked(list::size(n, quorum(n)))?;
        client.turn(&header, attestations, next)
    } else {
        let (views, finalization) = rest.split_at_checked(16)?;
        client.step(&header, get_u64(views, 0), get_u64(views, 8), finalization)
    };
    taken.then_some(header)
}

/// One walk. It gives the bytes that the client read.
pub fn run(meter: &mut Meter, seeds: Seeds) -> Result<usize, &'static str> {
    let (mut first, mut second) = (committee(0, seeds), committee(1, seeds));
    let launch = hash::data(&seeds.get::<32>("launch", 0, 0));
    let mut chain =
        vec![Header { height: 0, parent: NONE, domain: NONE, next: first.0.digest(), body: launch }];
    for height in 1..=35 {
        let parent = &chain[height as usize - 1];
        let next = if height == 29 { second.0.digest() } else { NONE };
        let (domain, body) = (domain_after(parent), hash::data(&[height as u8]));
        chain.push(Header { height, parent: parent.digest(), domain, next, body });
    }
    let mut client =
        Client::start(LENGTH, &chain[0], &first.0.encode()).ok_or("genesis names no committee")?;
    let mut bytes = HEADER + first.0.encode().len();
    meter.begin(Phase::Online);
    for height in [23, 29, 35] {
        let header = &chain[height];
        let signers = if height <= 29 { &mut first } else { &mut second };
        let list = gather(meter, signers, header, header.is_turn())?;
        let served = if header.is_turn() {
            [header.encode(), list, second.0.encode()].concat()
        } else {
            [&header.encode()[..], &7u64.to_be_bytes(), &6u64.to_be_bytes(), &list].concat()
        };
        let step = |_, client: &mut Client, input: &[u8]| read(client, input).ok_or(());
        let taken = meter.deliver_by_value(&[CLIENT], vec![&mut client], To::All(&served), step);
        let taken = present(taken).pop().flatten().ok_or("the client refused")?;
        assert!(taken.digest() == chain[taken.height as usize].digest(), "the client took a false header");
        bytes += served.len();
    }
    if client.height() == 35 { Ok(bytes) } else { Err("the client did not reach the top") }
}

fn main() {
    let bytes = run(&mut Meter::new(N + 1), Seeds::Fresh).unwrap();
    println!("The client reached height 35 across a turn. It read {bytes} bytes and three of 35 headers.");
}
