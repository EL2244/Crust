//! The byte forms of key generation: the coordinator's requests, the parties' replies and the last delivery.
//!
//! A request starts with a byte that names its kind, a reply with the digest of its request and then its kind, and
//! the delivery has no kind. A stamp may stand in front of a request or a delivery. Values mod q take 3 bytes each,
//! little endian, after their count as 4 bytes; signatures, MACs and hashes are fixed fields.
use super::seeds::{
    Certificate, Complaint, Dealing, Forward, Header, Hello, Item, Listed, put_list, read_list, read_party,
    read_sig,
};
use crate::Abort;
use crate::bytes::Code;
use crate::bytes::Reader;
use crate::engine::{Proof, Window, put_windows, read_windows};
use crate::link::put_string;
use crate::oracle::{View, view};
use crate::params::{PARTIES, Q};

/// Bytes of a MAC.
pub const TAG: usize = 32;
/// Bytes of a stamp.
pub const STAMP: usize = 32;
/// The byte before a stamp, which is the kind of no request and the first count of no delivery.
const STAMPED: u8 = 17;
/// The most values in one vector of a message.
pub const VALUES_CAP: usize = 1 << 14;
/// The most windows of one message.
pub const WINDOWS_CAP: usize = 64;
/// The most levels of a proof.
pub const LEVELS_CAP: usize = 24;
/// The longest body of given key tags.
pub const GIVEN_CAP: usize = 1 << 17;
/// The most items from dealers in one request: from each peer, one under the listed table and one other.
pub const DEALS_CAP: usize = 2 * (PARTIES - 1);

/// The most steps of a request with the whole transcript: the list, then the six steps up to the final signature.
pub const STEPS_CAP: usize = 7;
/// The longest step inside such a request. A step of an honest coordinator takes under 80 kB.
const STEP_CAP: usize = 1 << 18;

/// MACs for the other parties, one at each party's place; the sender's own place is zeros.
pub type Tags = [[u8; 32]; 4];

/// Signatures of some parties, each with its signer.
pub type Signatures = Vec<(usize, Vec<u8>)>;

/// A final state as a party's disk shows it: the list, the four public replies and the final signatures held.
pub type Ending = (Listed, Vec<Vec<u32>>, Signatures);

/// A prover's proof as the coordinator shows it to a party: the prover, the proof, the prover's MAC for the party,
/// and the prover's signature on the proof if it gave one.
pub type Shown = (usize, Proof, [u8; 32], Option<Vec<u8>>);

/// What the coordinator asks of a party.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Request {
    /// Step 1: send a hello.
    Start,
    /// Step 2: deal to these hellos.
    Hellos(Vec<Hello>),
    /// Steps 3 and 4, and the first products: the list, this party's items from dealers with their headers, the
    /// forwards to it, and the windows of the first round of products.
    List {
        /// The listed dealers' headers.
        list: Listed,
        /// Items for this party, each with its dealer's header.
        deals: Vec<(Header, Item)>,
        /// Forwards for this party.
        forwards: Vec<Forward>,
        /// Windows of the squares.
        windows: Vec<Window>,
    },
    /// Step 5: forward this party's contributions of the list to the sender of a hello.
    Forward {
        /// The list.
        list: Listed,
        /// The receiver's hello.
        hello: Hello,
    },
    /// Step 8 and the second products: a certificate, the opened squares and the windows of the cubes. A coordinator
    /// that holds Q commits needs no more of them, and shows no certificate.
    Commit {
        /// The certificate of the list, if one is shown.
        certificate: Option<Box<Certificate>>,
        /// The values of the squares less their masks.
        opened: Vec<u32>,
        /// Windows of the cubes.
        windows: Vec<Window>,
    },
    /// The first round of the check: the opened cubes and the windows of both rounds.
    Prove {
        /// The values of the cubes less their masks.
        opened: Vec<u32>,
        /// Windows of both rounds, in order.
        windows: Vec<Window>,
    },
    /// The second round of the check: each prover's proof, with its MAC for this party or its signature.
    Ends {
        /// Prover, proof, MAC, signature.
        proofs: Vec<Shown>,
    },
    /// Sign this party's proof with its identity key, after a complaint on its MAC.
    SignProof,
    /// Step 9: the commits, and the other parties' ends with their MACs for this party.
    Cubes {
        /// Commits of Lambda.
        commits: Signatures,
        /// Party, ends, MAC.
        ends: Vec<(usize, Vec<u32>, [u8; 32])>,
    },
    /// Step 10: one other party's vector of the cubes and the values v, and every other party's MAC for this party.
    Key {
        /// The party and its vector.
        vector: (usize, Vec<u32>),
        /// MACs at each sender's place.
        tags: Tags,
    },
    /// The end of step 10: one other party's vector of t, and the MACs.
    Final {
        /// The party and its vector.
        vector: (usize, Vec<u32>),
        /// MACs at each sender's place.
        tags: Tags,
    },
    /// Give the key tags for W to P in full, for a prover that lacks this giver's set.
    Tags {
        /// The prover P.
        to: usize,
        /// The verifier W.
        about: usize,
    },
    /// Repair: a party that missed the run takes its contributions of the list and the public replies, and tests
    /// them against final signatures.
    Repair {
        /// The listed dealers' headers.
        list: Listed,
        /// Items for this party, each with its dealer's header.
        deals: Vec<(Header, Item)>,
        /// Forwards for this party.
        forwards: Vec<Forward>,
        /// The opened values: squares, cubes, the cubes and v, and t.
        replies: Vec<Vec<u32>>,
        /// Final signatures on the key that these replies give.
        finals: Signatures,
        /// The Q commits of the list, which the repaired party writes with its final state.
        commits: Signatures,
    },
    /// Take the part of a repaired party from its item, and give it key tags in full.
    PairWith {
        /// The repaired party's header.
        header: Box<Header>,
        /// Its item for this party.
        item: Box<Item>,
    },
    /// Show the mark and the commits on disk, which a coordinator that takes over or restarts asks first.
    Marks,
    /// A request of part B that names the view it is for: the first view for Commit, the view after o1 for Prove, the
    /// check's context for Ends, SignProof and Cubes, the view after o2 for Key, and the view after the cubes for
    /// Final. A party whose own view differs refuses it, so that it gives no values that belong to another view.
    At {
        /// The view.
        at: View,
        /// The request.
        request: Box<Request>,
    },
    /// A request with all that it rests on: List, and then Forward, or the steps Commit, Prove, Ends, Cubes, Key and
    /// Final in order up to the one asked for, with SignProof in the place of a last Ends. The party takes them in one
    /// call, so it answers with no memory, whatever it was sent before.
    Whole(Vec<Request>),
}

/// Key tags that a giver sends to a prover about a verifier: in full, or as a hash, each under a pad and a MAC.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Given {
    /// The giver.
    pub from: usize,
    /// The prover.
    pub to: usize,
    /// The verifier.
    pub about: usize,
    /// True for the tags in full, false for their hash.
    pub full: bool,
    /// The padded bytes with the MAC.
    pub body: Vec<u8>,
}

/// What a party replies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reply {
    /// Its hello.
    Hello(Hello),
    /// Its dealing.
    Deal(Dealing),
    /// It accepts the list, with its points of the squares for each of its windows, in order.
    Accept {
        /// The signature on Lambda.
        sig: Vec<u8>,
        /// Points for each window that holds the party.
        points: Vec<Vec<u32>>,
    },
    /// A complaint.
    Complaint(Box<Complaint>),
    /// It lacks these contributions, as (dealer, set).
    Missing(Vec<(usize, usize)>),
    /// A forward.
    Forward(Forward),
    /// Its commit, with its points of the cubes.
    Commit {
        /// The signature on Lambda, or none from a party that holds no mark on this list.
        sig: Option<Vec<u8>>,
        /// Points for each window that holds the party.
        points: Vec<Vec<u32>>,
    },
    /// Its proof, with a MAC for each other party.
    Proof {
        /// The proof.
        proof: Proof,
        /// MACs.
        tags: Tags,
    },
    /// It complains of these provers' MACs.
    Complain(Vec<usize>),
    /// Its signature on its proof.
    ProofSig(Vec<u8>),
    /// Its ends for all provers, with a MAC for each other party.
    Ends {
        /// 48 values for each prover, in order.
        ends: Vec<u32>,
        /// MACs.
        tags: Tags,
    },
    /// Its vector of an opening, with a MAC for each other party.
    Vector {
        /// The vector.
        values: Vec<u32>,
        /// MACs.
        tags: Tags,
    },
    /// Its final signature, and the key tags that it gives.
    Final {
        /// The signature on kd and G(rho, t).
        sig: Vec<u8>,
        /// Key tags given.
        given: Vec<Given>,
    },
    /// Key tags given in full.
    Given(Given),
    /// What the party's disk shows of the purpose.
    Marks {
        /// The list of its mark, with the certificate that it was shown.
        mark: Option<(Listed, Box<Certificate>)>,
        /// The list whose Q commits it wrote before it opened the cubes, with these commits.
        commits: Option<(Listed, Signatures)>,
        /// The list of its final state, the four public replies and the final signatures that it holds, from which a
        /// coordinator that takes over repairs a party with no part B run.
        last: Option<Ending>,
    },
}

/// The last delivery: the final signatures, and the key tags given to this party.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Delivery {
    /// Final signatures.
    pub finals: Signatures,
    /// Key tags given to this party.
    pub given: Vec<Given>,
    /// Whether the coordinator asks for nothing more: the party then ends with what it holds.
    pub last: bool,
}

/// Appends a vector of values below q.
pub fn put_values(v: &[u32], out: &mut Vec<u8>) {
    out.extend_from_slice(&(v.len() as u32).to_le_bytes());
    for i in 0..v.len() {
        out.extend_from_slice(&v[i].to_le_bytes()[..3]);
    }
}

/// Reads a vector of at most cap values, each below q.
pub fn read_values(r: &mut Reader, cap: usize) -> Result<Vec<u32>, Abort> {
    let n = r.number()? as usize;
    if n > cap {
        return Err(Abort::Malformed);
    }
    let b = r.take(3 * n)?;
    let mut out = Vec::with_capacity(n);
    let mut fits = true;
    for i in 0..n {
        let x = b[3 * i] as u32 | (b[3 * i + 1] as u32) << 8 | (b[3 * i + 2] as u32) << 16;
        fits = fits && x < Q;
        out.push(x);
    }
    if fits { Ok(out) } else { Err(Abort::Malformed) }
}

/// Reads the four vectors of replies.
pub(super) fn read_replies(r: &mut Reader) -> Result<Vec<Vec<u32>>, Abort> {
    let mut replies = Vec::with_capacity(4);
    for _ in 0..4 {
        replies.push(read_values(r, VALUES_CAP)?);
    }
    Ok(replies)
}

/// Appends MACs for four places.
fn put_tags(t: &Tags, out: &mut Vec<u8>) {
    for i in 0..PARTIES {
        out.extend_from_slice(&t[i]);
    }
}

/// Reads MACs for four places.
fn read_tags(r: &mut Reader) -> Result<Tags, Abort> {
    let mut t = [[0u8; 32]; 4];
    for i in 0..PARTIES {
        t[i] = r.key()?;
    }
    Ok(t)
}

/// Appends signatures with their signers.
pub fn put_sigs(s: &Signatures, out: &mut Vec<u8>) {
    out.push(s.len() as u8);
    for k in 0..s.len() {
        out.push(s[k].0 as u8);
        out.extend_from_slice(&s[k].1);
    }
}

/// Reads at most four signatures with their signers.
pub fn read_sigs(r: &mut Reader) -> Result<Signatures, Abort> {
    let n = r.byte()? as usize;
    if n > PARTIES {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(read_signed(r)?);
    }
    Ok(out)
}

/// Reads a signer and its signature.
fn read_signed(r: &mut Reader) -> Result<(usize, Vec<u8>), Abort> {
    let p = read_party(r)?;
    Ok((p, read_sig(r)?))
}

/// Appends lists of points, one for each window.
fn put_points(p: &[Vec<u32>], out: &mut Vec<u8>) {
    out.push(p.len() as u8);
    for k in 0..p.len() {
        put_values(&p[k], out);
    }
}

/// Reads lists of points.
fn read_points(r: &mut Reader) -> Result<Vec<Vec<u32>>, Abort> {
    let n = r.byte()? as usize;
    if n > WINDOWS_CAP {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(read_values(r, VALUES_CAP)?);
    }
    Ok(out)
}

impl Given {
    /// The given tags as bytes.
    pub fn put(&self, out: &mut Vec<u8>) {
        out.push(self.from as u8);
        out.push(self.to as u8);
        out.push(self.about as u8);
        out.push(self.full as u8);
        put_string(out, &self.body);
    }

    /// Reads given tags.
    pub fn read(r: &mut Reader) -> Result<Given, Abort> {
        let from = read_party(r)?;
        let to = read_party(r)?;
        let about = read_party(r)?;
        let full = match r.byte()? {
            0 => false,
            1 => true,
            _ => return Err(Abort::Malformed),
        };
        let body = r.string(GIVEN_CAP)?.to_vec();
        Ok(Given { from, to, about, full, body })
    }
}

/// Appends a list of given tags.
fn put_given(g: &[Given], out: &mut Vec<u8>) {
    out.push(g.len() as u8);
    for k in 0..g.len() {
        g[k].put(out);
    }
}

/// Reads a list of at most twelve given tags.
fn read_given(r: &mut Reader) -> Result<Vec<Given>, Abort> {
    let n = r.byte()? as usize;
    if n > 3 * PARTIES {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(Given::read(r)?);
    }
    Ok(out)
}

impl Request {
    /// The request as bytes.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            Request::Start => out.push(0),
            Request::Hellos(h) => {
                out.push(1);
                out.push(h.len() as u8);
                for k in 0..h.len() {
                    h[k].put(&mut out);
                }
            }
            Request::List { list, deals, forwards, windows } => {
                encode_list(2, list, deals, forwards, windows, &mut out)
            }
            Request::Forward { list, hello } => {
                out.push(3);
                put_list(list, &mut out);
                hello.put(&mut out);
            }
            Request::Commit { certificate, opened, windows } => {
                out.push(4);
                put_certificate(certificate, &mut out);
                put_values(opened, &mut out);
                put_windows(windows, &mut out);
            }
            Request::Prove { opened, windows } => {
                out.push(5);
                put_values(opened, &mut out);
                put_windows(windows, &mut out);
            }
            Request::Ends { proofs } => encode_ends(proofs, &mut out),
            Request::SignProof => out.push(7),
            Request::Cubes { commits, ends } => encode_cubes(commits, ends, &mut out),
            Request::Key { vector, tags } => encode_opening(9, vector, tags, &mut out),
            Request::Final { vector, tags } => encode_opening(10, vector, tags, &mut out),
            Request::Tags { to, about } => {
                out.push(11);
                out.push(*to as u8);
                out.push(*about as u8);
            }
            Request::Repair { list, deals, forwards, replies, finals, commits } => {
                encode_list(12, list, deals, forwards, &[], &mut out);
                out.push(replies.len() as u8);
                for k in 0..replies.len() {
                    put_values(&replies[k], &mut out);
                }
                put_sigs(finals, &mut out);
                put_sigs(commits, &mut out);
            }
            Request::PairWith { header, item } => {
                out.push(13);
                header.put(&mut out);
                item.put(&mut out);
            }
            Request::Marks => out.push(14),
            Request::At { at, request } => {
                out.push(15);
                out.extend_from_slice(at);
                out.extend_from_slice(&request.encode());
            }
            Request::Whole(steps) => {
                out.push(16);
                out.push(steps.len() as u8);
                put_steps(steps, 0, &mut out);
            }
        }
        out
    }

    /// Reads a request, which must fill the bytes behind its stamp, if it has one.
    pub fn decode(bytes: &[u8]) -> Result<Request, Abort> {
        Request::bare(unstamped(bytes))
    }

    /// Reads a request with no stamp. At and Whole hold single steps alone, so no reading recurs.
    fn bare(bytes: &[u8]) -> Result<Request, Abort> {
        let mut r = Reader::new(bytes);
        match r.byte()? {
            15 => {
                let at = r.view()?;
                Ok(Request::At { at, request: Box::new(Request::step(&bytes[1 + at.len()..])?) })
            }
            16 => read_whole(&mut r),
            _ => Request::step(bytes),
        }
    }

    /// Reads a single step, which must fill the bytes.
    fn step(bytes: &[u8]) -> Result<Request, Abort> {
        let mut r = Reader::new(bytes);
        let req = match r.byte()? {
            0 => Request::Start,
            1 => Request::Hellos(read_hellos(&mut r)?),
            2 => read_list_request(&mut r)?,
            3 => Request::Forward { list: read_list(&mut r)?, hello: Hello::read(&mut r)? },
            4 => Request::Commit {
                certificate: read_certificate(&mut r)?,
                opened: read_values(&mut r, VALUES_CAP)?,
                windows: read_windows(&mut r, WINDOWS_CAP)?,
            },
            5 => Request::Prove {
                opened: read_values(&mut r, VALUES_CAP)?,
                windows: read_windows(&mut r, WINDOWS_CAP)?,
            },
            6 => decode_ends(&mut r)?,
            7 => Request::SignProof,
            8 => read_cubes(&mut r)?,
            9 => {
                let (vector, tags) = decode_opening(&mut r)?;
                Request::Key { vector, tags }
            }
            10 => {
                let (vector, tags) = decode_opening(&mut r)?;
                Request::Final { vector, tags }
            }
            11 => Request::Tags { to: read_party(&mut r)?, about: read_party(&mut r)? },
            12 => read_repair(&mut r)?,
            13 => Request::PairWith {
                header: Box::new(Header::read(&mut r)?),
                item: Box::new(Item::read(&mut r)?),
            },
            14 => Request::Marks,
            _ => return Err(Abort::Malformed),
        };
        if !r.done() {
            return Err(Abort::Malformed);
        }
        Ok(req)
    }
}

/// Appends the steps of a whole request from place k on.
fn put_steps(steps: &[Request], k: usize, out: &mut Vec<u8>) {
    if k < steps.len() {
        put_string(out, &steps[k].encode());
        put_steps(steps, k + 1, out);
    }
}

/// Whether a step of this kind may stand at place k of n steps of a whole request.
fn in_order(kind: u8, k: usize, n: usize) -> bool {
    const KINDS: [u8; STEPS_CAP] = [2, 4, 5, 6, 8, 9, 10];
    let last = k + 1 == n;
    kind == KINDS[k] || (last && k == 1 && kind == 3) || (last && k == 3 && kind == 7)
}

/// Reads the steps of a whole request: two to seven, each of the kind that its place allows.
fn read_whole(r: &mut Reader) -> Result<Request, Abort> {
    let n = r.byte()? as usize;
    if !(2..=STEPS_CAP).contains(&n) {
        return Err(Abort::Malformed);
    }
    let steps = read_steps(r, n)?;
    if !r.done() {
        return Err(Abort::Malformed);
    }
    Ok(Request::Whole(steps))
}

/// Reads n steps.
fn read_steps(r: &mut Reader, n: usize) -> Result<Vec<Request>, Abort> {
    let mut steps = Vec::with_capacity(n);
    for k in 0..n {
        steps.push(read_step(r, k, n)?);
    }
    Ok(steps)
}

/// Reads the step at place k of n.
fn read_step(r: &mut Reader, k: usize, n: usize) -> Result<Request, Abort> {
    let bytes = r.string(STEP_CAP)?;
    if bytes.is_empty() || !in_order(bytes[0], k, n) {
        return Err(Abort::Malformed);
    }
    Request::step(bytes)
}

/// Appends a flag, and a certificate if the flag is 1.
pub fn put_certificate(c: &Option<Box<Certificate>>, out: &mut Vec<u8>) {
    match c {
        Some(c) => {
            out.push(1);
            c.put(out);
        }
        None => out.push(0),
    }
}

/// Reads a flag, and a certificate if the flag is 1.
pub fn read_certificate(r: &mut Reader) -> Result<Option<Box<Certificate>>, Abort> {
    match r.byte()? {
        0 => Ok(None),
        1 => Ok(Some(Box::new(Certificate::read(r)?))),
        _ => Err(Abort::Malformed),
    }
}

/// Appends a list request, or the first fields of a request of repair, under its kind.
fn encode_list(
    kind: u8,
    list: &Listed,
    deals: &[(Header, Item)],
    forwards: &[Forward],
    windows: &[Window],
    out: &mut Vec<u8>,
) {
    out.push(kind);
    put_list(list, out);
    out.push(deals.len() as u8);
    for k in 0..deals.len() {
        deals[k].0.put(out);
        deals[k].1.put(out);
    }
    out.push(forwards.len() as u8);
    for k in 0..forwards.len() {
        forwards[k].put(out);
    }
    put_windows(windows, out);
}

/// Appends a request of the cubes.
fn encode_cubes(commits: &Signatures, ends: &[(usize, Vec<u32>, [u8; 32])], out: &mut Vec<u8>) {
    out.push(8);
    put_sigs(commits, out);
    out.push(ends.len() as u8);
    for k in 0..ends.len() {
        out.push(ends[k].0 as u8);
        put_values(&ends[k].1, out);
        out.extend_from_slice(&ends[k].2);
    }
}

/// Reads at most four hellos.
fn read_hellos(r: &mut Reader) -> Result<Vec<Hello>, Abort> {
    let n = r.byte()? as usize;
    if n > PARTIES {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(Hello::read(r)?);
    }
    Ok(out)
}

/// Reads the fields of a list request.
fn read_list_request(r: &mut Reader) -> Result<Request, Abort> {
    let list = read_list(r)?;
    let deals = read_deals(r)?;
    let forwards = read_forwards(r)?;
    Ok(Request::List { list, deals, forwards, windows: read_windows(r, WINDOWS_CAP)? })
}

/// Reads at most six items with their headers.
fn read_deals(r: &mut Reader) -> Result<Vec<(Header, Item)>, Abort> {
    let n = r.byte()? as usize;
    if n > DEALS_CAP {
        return Err(Abort::Malformed);
    }
    let mut deals = Vec::with_capacity(n);
    for _ in 0..n {
        deals.push(read_deal(r)?);
    }
    Ok(deals)
}

/// Reads a header and an item.
pub(super) fn read_deal(r: &mut Reader) -> Result<(Header, Item), Abort> {
    let h = Header::read(r)?;
    Ok((h, Item::read(r)?))
}

/// Reads at most four forwards.
fn read_forwards(r: &mut Reader) -> Result<Vec<Forward>, Abort> {
    let m = r.byte()? as usize;
    if m > PARTIES {
        return Err(Abort::Malformed);
    }
    let mut forwards = Vec::with_capacity(m);
    for _ in 0..m {
        forwards.push(Forward::read(r)?);
    }
    Ok(forwards)
}

/// Reads a request of repair: the fields of a list request with no windows, four vectors of replies and the final
/// signatures.
fn read_repair(r: &mut Reader) -> Result<Request, Abort> {
    let (list, deals, forwards, windows) = match read_list_request(r)? {
        Request::List { list, deals, forwards, windows } => (list, deals, forwards, windows),
        _ => return Err(Abort::Malformed),
    };
    let n = r.byte()? as usize;
    if !windows.is_empty() || n != 4 {
        return Err(Abort::Malformed);
    }
    let replies = read_replies(r)?;
    let finals = read_sigs(r)?;
    Ok(Request::Repair { list, deals, forwards, replies, finals, commits: read_sigs(r)? })
}

/// Appends an ends request.
fn encode_ends(proofs: &[Shown], out: &mut Vec<u8>) {
    out.push(6);
    out.push(proofs.len() as u8);
    for k in 0..proofs.len() {
        out.push(proofs[k].0 as u8);
        proofs[k].1.put(out);
        out.extend_from_slice(&proofs[k].2);
        match &proofs[k].3 {
            Some(sig) => {
                out.push(1);
                out.extend_from_slice(sig);
            }
            None => out.push(0),
        }
    }
}

/// Reads an ends request.
fn decode_ends(r: &mut Reader) -> Result<Request, Abort> {
    let n = r.byte()? as usize;
    if n > PARTIES {
        return Err(Abort::Malformed);
    }
    let mut proofs = Vec::with_capacity(n);
    for _ in 0..n {
        proofs.push(read_shown(r)?);
    }
    Ok(Request::Ends { proofs })
}

/// Reads a prover, its proof, its MAC and its signature if any.
fn read_shown(r: &mut Reader) -> Result<Shown, Abort> {
    let p = read_party(r)?;
    let proof = Proof::read(r, LEVELS_CAP)?;
    let tag = r.key()?;
    Ok((p, proof, tag, read_optional_sig(r)?))
}

/// Reads a request of the cubes.
fn read_cubes(r: &mut Reader) -> Result<Request, Abort> {
    let commits = read_sigs(r)?;
    let n = r.byte()? as usize;
    if n > PARTIES {
        return Err(Abort::Malformed);
    }
    let mut ends = Vec::with_capacity(n);
    for _ in 0..n {
        ends.push(read_ends(r)?);
    }
    Ok(Request::Cubes { commits, ends })
}

/// Reads a party, its ends and its MAC.
fn read_ends(r: &mut Reader) -> Result<(usize, Vec<u32>, [u8; 32]), Abort> {
    let p = read_party(r)?;
    let v = read_values(r, VALUES_CAP)?;
    Ok((p, v, r.key()?))
}

/// Appends a request of an opening.
fn encode_opening(kind: u8, vector: &(usize, Vec<u32>), tags: &Tags, out: &mut Vec<u8>) {
    out.push(kind);
    out.push(vector.0 as u8);
    put_values(&vector.1, out);
    put_tags(tags, out);
}

/// Reads a request of an opening.
fn decode_opening(r: &mut Reader) -> Result<((usize, Vec<u32>), Tags), Abort> {
    let p = read_party(r)?;
    let v = read_values(r, VALUES_CAP)?;
    Ok(((p, v), read_tags(r)?))
}

/// A request or a delivery under a stamp. A party reads nothing in the stamp, but the digest that it names covers it.
pub fn stamped(stamp: &[u8; STAMP], message: &[u8]) -> Vec<u8> {
    let mut out = vec![STAMPED];
    out.extend_from_slice(stamp);
    out.extend_from_slice(message);
    out
}

/// The bytes behind a stamp, or all bytes if no stamp leads them.
pub fn unstamped(bytes: &[u8]) -> &[u8] {
    if bytes.len() > STAMP && bytes[0] == STAMPED { &bytes[1 + STAMP..] } else { bytes }
}

/// The digest of a request or a delivery to a party under pi, with its stamp, which the answer names: the coordinator
/// drops an answer of another party, or to another message, such as an old one, and keeps its own message open.
pub fn answers(purpose: &View, party: usize, request: &[u8]) -> View {
    view(b"keygen-answers", &Code::new().fixed(purpose).number(party as u32).string(request).bytes)
}

impl Reply {
    /// The reply as a party sends it: the digest of its number and the request that it answers, then the reply.
    pub fn named(&self, answers: &View) -> Vec<u8> {
        let mut out = answers.to_vec();
        out.extend_from_slice(&self.encode());
        out
    }

    /// Reads a reply as a party sends it: the digest of the party and request that it names, and the reply.
    pub fn decode_named(bytes: &[u8]) -> Result<(View, Reply), Abort> {
        if bytes.len() < 64 {
            return Err(Abort::Malformed);
        }
        let mut answers = [0u8; 64];
        answers.copy_from_slice(&bytes[..64]);
        Ok((answers, Reply::decode(&bytes[64..])?))
    }

    /// The reply as bytes.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            Reply::Hello(h) => {
                out.push(0);
                h.put(&mut out);
            }
            Reply::Deal(d) => {
                out.push(1);
                d.put(&mut out);
            }
            Reply::Accept { sig, points } => {
                out.push(2);
                out.extend_from_slice(sig);
                put_points(points, &mut out);
            }
            Reply::Complaint(c) => {
                out.push(3);
                c.put(&mut out);
            }
            Reply::Missing(m) => put_pairs(4, m, &mut out),
            Reply::Forward(f) => {
                out.push(5);
                f.put(&mut out);
            }
            Reply::Commit { sig, points } => {
                out.push(6);
                match sig {
                    Some(s) => {
                        out.push(1);
                        out.extend_from_slice(s);
                    }
                    None => out.push(0),
                }
                put_points(points, &mut out);
            }
            Reply::Proof { proof, tags } => {
                out.push(7);
                proof.put(&mut out);
                put_tags(tags, &mut out);
            }
            Reply::Complain(p) => put_provers(p, &mut out),
            Reply::ProofSig(s) => {
                out.push(9);
                out.extend_from_slice(s);
            }
            Reply::Ends { ends, tags } => put_vector(10, ends, tags, &mut out),
            Reply::Vector { values, tags } => put_vector(11, values, tags, &mut out),
            Reply::Final { sig, given } => {
                out.push(12);
                out.extend_from_slice(sig);
                put_given(given, &mut out);
            }
            Reply::Given(g) => {
                out.push(13);
                g.put(&mut out);
            }
            Reply::Marks { mark, commits, last } => {
                out.push(14);
                put_mark(mark, &mut out);
                put_shown_list(commits, &mut out);
                put_last(last, &mut out);
            }
        }
        out
    }

    /// Reads a reply, which must fill the bytes.
    pub fn decode(bytes: &[u8]) -> Result<Reply, Abort> {
        let mut r = Reader::new(bytes);
        let reply = match r.byte()? {
            0 => Reply::Hello(Hello::read(&mut r)?),
            1 => Reply::Deal(Dealing::read(&mut r)?),
            2 => Reply::Accept { sig: read_sig(&mut r)?, points: read_points(&mut r)? },
            3 => Reply::Complaint(Box::new(Complaint::read(&mut r)?)),
            4 => Reply::Missing(read_missing(&mut r)?),
            5 => Reply::Forward(Forward::read(&mut r)?),
            6 => Reply::Commit { sig: read_optional_sig(&mut r)?, points: read_points(&mut r)? },
            7 => Reply::Proof { proof: Proof::read(&mut r, LEVELS_CAP)?, tags: read_tags(&mut r)? },
            8 => Reply::Complain(read_provers(&mut r)?),
            9 => Reply::ProofSig(read_sig(&mut r)?),
            10 => Reply::Ends { ends: read_values(&mut r, VALUES_CAP)?, tags: read_tags(&mut r)? },
            11 => Reply::Vector { values: read_values(&mut r, VALUES_CAP)?, tags: read_tags(&mut r)? },
            12 => Reply::Final { sig: read_sig(&mut r)?, given: read_given(&mut r)? },
            13 => Reply::Given(Given::read(&mut r)?),
            14 => {
                let mark = read_mark(&mut r)?;
                let commits = read_shown_list(&mut r)?;
                Reply::Marks { mark, commits, last: read_last(&mut r)? }
            }
            _ => return Err(Abort::Malformed),
        };
        if !r.done() {
            return Err(Abort::Malformed);
        }
        Ok(reply)
    }
}

/// Reads a flag, and a signature if the flag is 1.
fn read_optional_sig(r: &mut Reader) -> Result<Option<Vec<u8>>, Abort> {
    match r.byte()? {
        0 => Ok(None),
        1 => Ok(Some(read_sig(r)?)),
        _ => Err(Abort::Malformed),
    }
}

/// Appends a flag, and a list with its certificate if the flag is 1.
fn put_mark(x: &Option<(Listed, Box<Certificate>)>, out: &mut Vec<u8>) {
    match x {
        Some((list, certificate)) => {
            out.push(1);
            put_list(list, out);
            certificate.put(out);
        }
        None => out.push(0),
    }
}

/// Reads a flag, and a list with its certificate if the flag is 1.
fn read_mark(r: &mut Reader) -> Result<Option<(Listed, Box<Certificate>)>, Abort> {
    match r.byte()? {
        0 => Ok(None),
        1 => {
            let list = read_list(r)?;
            Ok(Some((list, Box::new(Certificate::read(r)?))))
        }
        _ => Err(Abort::Malformed),
    }
}

/// Appends a flag, and a list with its signatures if the flag is 1.
fn put_shown_list(x: &Option<(Listed, Signatures)>, out: &mut Vec<u8>) {
    match x {
        Some((list, sigs)) => {
            out.push(1);
            put_list(list, out);
            put_sigs(sigs, out);
        }
        None => out.push(0),
    }
}

/// Reads a flag, and a list with its signatures if the flag is 1.
fn read_shown_list(r: &mut Reader) -> Result<Option<(Listed, Signatures)>, Abort> {
    match r.byte()? {
        0 => Ok(None),
        1 => {
            let list = read_list(r)?;
            Ok(Some((list, read_sigs(r)?)))
        }
        _ => Err(Abort::Malformed),
    }
}

/// Appends a flag, and a final state's list, replies and final signatures if the flag is 1.
fn put_last(x: &Option<Ending>, out: &mut Vec<u8>) {
    match x {
        Some((list, replies, finals)) => {
            out.push(1);
            put_list(list, out);
            out.push(replies.len() as u8);
            for k in 0..replies.len() {
                put_values(&replies[k], out);
            }
            put_sigs(finals, out);
        }
        None => out.push(0),
    }
}

/// Reads a flag, and a final state's list, four replies and final signatures if the flag is 1.
fn read_last(r: &mut Reader) -> Result<Option<Ending>, Abort> {
    match r.byte()? {
        0 => Ok(None),
        1 => {
            let list = read_list(r)?;
            let n = r.byte()? as usize;
            if n != 4 {
                return Err(Abort::Malformed);
            }
            let replies = read_replies(r)?;
            Ok(Some((list, replies, read_sigs(r)?)))
        }
        _ => Err(Abort::Malformed),
    }
}

/// Appends a kind and pairs of party numbers.
fn put_pairs(kind: u8, m: &[(usize, usize)], out: &mut Vec<u8>) {
    out.push(kind);
    out.push(m.len() as u8);
    for k in 0..m.len() {
        out.push(m[k].0 as u8);
        out.push(m[k].1 as u8);
    }
}

/// Appends a complaint on provers' MACs.
fn put_provers(p: &[usize], out: &mut Vec<u8>) {
    out.push(8);
    out.push(p.len() as u8);
    for k in 0..p.len() {
        out.push(p[k] as u8);
    }
}

/// Appends a kind, a vector of values and MACs.
fn put_vector(kind: u8, values: &[u32], tags: &Tags, out: &mut Vec<u8>) {
    out.push(kind);
    put_values(values, out);
    put_tags(tags, out);
}

/// Reads at most twelve missing contributions.
fn read_missing(r: &mut Reader) -> Result<Vec<(usize, usize)>, Abort> {
    let n = r.byte()? as usize;
    if n > 3 * PARTIES {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(read_pair(r)?);
    }
    Ok(out)
}

/// Reads two party numbers.
fn read_pair(r: &mut Reader) -> Result<(usize, usize), Abort> {
    let i = read_party(r)?;
    Ok((i, read_party(r)?))
}

/// Reads at most four provers.
fn read_provers(r: &mut Reader) -> Result<Vec<usize>, Abort> {
    let n = r.byte()? as usize;
    if n > PARTIES {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(read_party(r)?);
    }
    Ok(out)
}

impl Delivery {
    /// The delivery as bytes.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_sigs(&self.finals, &mut out);
        put_given(&self.given, &mut out);
        out.push(self.last as u8);
        out
    }

    /// Reads a delivery, which must fill the bytes behind its stamp, if it has one.
    pub fn decode(bytes: &[u8]) -> Result<Delivery, Abort> {
        let mut r = Reader::new(unstamped(bytes));
        let finals = read_sigs(&mut r)?;
        let given = read_given(&mut r)?;
        let last = match r.byte()? {
            0 => false,
            1 => true,
            _ => return Err(Abort::Malformed),
        };
        if !r.done() {
            return Err(Abort::Malformed);
        }
        Ok(Delivery { finals, given, last })
    }
}

/// Whether a signature list names distinct parties.
pub fn distinct(s: &Signatures) -> bool {
    let mut seen = [false; 4];
    let mut ok = true;
    for k in 0..s.len() {
        ok = ok && s[k].0 < PARTIES && !seen[s[k].0];
        if ok {
            seen[s[k].0] = true;
        }
    }
    ok
}
