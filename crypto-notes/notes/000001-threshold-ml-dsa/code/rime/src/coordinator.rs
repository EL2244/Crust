//! The coordinator of a signing session, in the masked form and with accept bits first. It holds no secret and is not
//! trusted; a signature that it outputs passes the stock verifier.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::arith::add_mod;
use crate::arith::zeros;
use crate::fips::Poly;
use crate::fips::freeze;
use crate::gate::clear_values;
use crate::gate::misfit;
use crate::group::Group;
use crate::pack;
use crate::pack::Reader;
use crate::pack::add_wrapped;
use crate::pack::heard;
use crate::pack::join;
use crate::pack::sender;
use crate::params::Form;
use crate::params::Row;
use crate::session::opened;
use crate::session::some;
use crate::session::steer_all;
use crate::sets;
use crate::steer;
use crate::steer::Pick;
use crate::wanted::Picks;
use crate::wanted::keep;
use crate::wanted::read_want;
use crate::wipe::Wiped;
use crate::wipe::same;
use mldsa::MAX_K;
use mldsa::MAX_L;

/// A session of one signer set, from its Commit requests to a signature.
pub struct Session {
    /// The key under which the session began. Each call refuses the group of another.
    gid: Digest,
    /// The last step taken: 0 after begin, then 1 committed, 2 reveal, 3 revealed, 4 flagged, 5 ended, and 6 while the
    /// local signer answers first.
    stage: u8,
    /// Whether the session is bound: its Commit requests list the signer set and all handles.
    bound: bool,
    s: Parties,
    members: Vec<Party>,
    handles: Vec<Digest>,
    cms: Vec<u8>,
    sws: Vec<Vec<Poly>>,
    sum: Vec<u8>,
    ctx: Vec<u8>,
    msg: Vec<u8>,
    picks: Vec<Option<Pick>>,
    wanted: Vec<u8>,
    /// The place of the signer that answers first, and the Sign requests that wait for its accept bits.
    local: usize,
    waiting: Vec<Vec<u8>>,
    /// Attempts with a challenge, and those that every member accepted.
    made: u64,
    passed: u64,
}

/// The responses of one member: for each attempt, a response mod q or none.
type Answers = Vec<Option<Vec<Poly>>>;
/// The streams that the members' seeds give.
type Pads = Vec<Wiped<Vec<u8>>>;
/// What the members give at Commit: their digests, their padded commitments and their next handles.
struct Commits {
    cms: Vec<u8>,
    sws: Vec<Vec<Poly>>,
    next: Vec<Vec<u8>>,
}

/// Whether s is a signer set of the row.
fn is_quorum(row: &Row, s: Parties, members: &[Party]) -> bool {
    !members.is_empty() && sets::quorum(row.t, row.n, s, members[0])
}
/// A handle of 64 bytes from party j.
fn handle_of(b: &[u8], j: Party) -> Result<Digest, Abort> {
    let mut r = Reader::new(Abort::Party(j));
    let hd: Digest = r.array(b)?;
    r.done(b)?;
    Ok(hd)
}
fn handles_of(values: &[Vec<u8>], members: &[Party]) -> Result<Vec<Digest>, Abort> {
    let (mut out, mut ok, mut why) = (Vec::new(), true, Abort::Refused);
    for m in 0..members.len() {
        if ok {
            match handle_of(&values[m], members[m]) {
                Ok(hd) => out.push(hd),
                Err(e) => {
                    ok = false;
                    why = e;
                }
            }
        }
    }
    if ok { Ok(out) } else { Err(why) }
}
fn put_handles(out: &mut Vec<u8>, handles: &[Digest]) {
    for m in 0..handles.len() {
        out.extend_from_slice(&handles[m]);
    }
}
/// In a bound session each Commit request also lists the signer set and all members' handles.
fn binding(bound: bool, s: Parties, handles: &[Digest]) -> Vec<u8> {
    let mut out = Vec::new();
    if bound {
        out.extend_from_slice(&s.to_le_bytes());
        put_handles(&mut out, handles);
    }
    out
}
fn commit_requests(handles: &[Digest], salts: &[Key], tail: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for m in 0..handles.len() {
        out.push(join(&join(&handles[m], &salts[m]), tail));
    }
    out
}
/// Each handle, followed by one string.
fn addressed(handles: &[Digest], tail: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for m in 0..handles.len() {
        out.push(join(&handles[m], tail));
    }
    out
}

/// Reads the Commit value of party j into all.
fn read_commit(row: &Row, j: Party, b: &[u8], all: &mut Commits) -> Result<(), Abort> {
    let mut r = Reader::new(Abort::Party(j));
    let cm = r.take(b, 64)?;
    let sw = r.take(b, row.part_len() * row.attempts)?;
    let next = r.take(b, 64)?;
    r.done(b)?;
    all.cms.extend_from_slice(&cm);
    all.sws.push(pack::take(&sw, row.bits(), row.level.k * row.attempts));
    all.next.push(next);
    Ok(())
}
fn read_commits(row: &Row, members: &[Party], values: &[Vec<u8>], all: &mut Commits) -> Result<(), Abort> {
    let (mut ok, mut why) = (true, Abort::Refused);
    for m in 0..members.len() {
        if ok {
            let read = read_commit(row, members[m], &values[m], all);
            if let Err(e) = read {
                ok = false;
                why = e;
            }
        }
    }
    if ok { Ok(()) } else { Err(why) }
}
/// The sum of the padded commitments mod 2^bits, each of count polynomials.
fn sum_of(sws: &[Vec<Poly>], bits: u32, count: usize) -> Vec<Poly> {
    let mut sum = zeros(count);
    for m in 0..sws.len() {
        add_wrapped(1, &sws[m], bits, &mut sum);
    }
    sum
}

/// The seeds of the pads, with which the Reveal values begin.
fn seeds_of(values: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for m in 0..values.len() {
        out.extend_from_slice(&values[m][..48]);
    }
    out
}
/// The tag of member l for member m. Member l lists its tags in the order of its co-signers, among which m stands at
/// m, or at m - 1 past l.
fn put_tag(out: &mut Vec<u8>, value: &[u8], l: usize, m: usize) {
    if l != m {
        let at = 48 + 32 * (m - usize::from(m > l));
        out.extend_from_slice(&value[at..at + 32]);
    }
}
fn put_tags(out: &mut Vec<u8>, values: &[Vec<u8>], m: usize) {
    for l in 0..values.len() {
        put_tag(out, &values[l], l, m);
    }
}
/// Appends to each Sign request of a bound session the tags of the co-signers.
fn tag_requests(requests: &mut [Vec<u8>], values: &[Vec<u8>]) {
    for m in 0..requests.len() {
        put_tags(&mut requests[m], values, m);
    }
}
fn put_other(out: &mut Vec<Vec<u8>>, request: &[u8], other: bool, tail: &[u8]) {
    if other {
        out.push(join(request, tail));
    }
}
/// Each request but that at the place local, followed by one string.
fn others(requests: &[Vec<u8>], local: usize, tail: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for m in 0..requests.len() {
        put_other(&mut out, &requests[m], m != local, tail);
    }
    out
}
/// The number of attempts with a challenge.
fn count_picks(picks: &[Option<Pick>]) -> u64 {
    let mut count = 0;
    for k in 0..picks.len() {
        count += u64::from(picks[k].is_some());
    }
    count
}

/// The response of party j to one attempt, if its bit is set; such an attempt must have a pick.
fn response(
    r: &mut Reader,
    b: &[u8],
    j: Party,
    bit: u8,
    picked: bool,
    l: usize,
) -> Result<Option<Vec<Poly>>, Abort> {
    if bit != 1 {
        Ok(None)
    } else if picked {
        Ok(Some(r.mod_q(b, l)?))
    } else {
        Err(Abort::Party(j))
    }
}
fn responses(
    r: &mut Reader,
    b: &[u8],
    j: Party,
    bits: &[u8],
    picks: &[Option<Pick>],
    l: usize,
) -> Result<Answers, Abort> {
    let (mut out, mut ok, mut why) = (Vec::new(), true, Abort::Refused);
    for k in 0..bits.len() {
        if ok {
            match response(r, b, j, bits[k], picks[k].is_some(), l) {
                Ok(z) => out.push(z),
                Err(e) => {
                    ok = false;
                    why = e;
                }
            }
        }
    }
    if ok { Ok(out) } else { Err(why) }
}
/// Whether every member answered attempt k.
fn answered(all: &[Answers], k: usize) -> bool {
    let mut every = true;
    for m in 0..all.len() {
        every &= all[m][k].is_some();
    }
    every
}
/// The number of attempts that every member answered.
fn count_answered(all: &[Answers], attempts: usize) -> u64 {
    let mut count = 0;
    for k in 0..attempts {
        count += u64::from(answered(all, k));
    }
    count
}
fn add_answer(z: &Option<Vec<Poly>>, sum: &mut [Poly]) {
    if let Some(z) = z {
        add_mod(1, z, sum);
    }
}
/// Adds the responses to attempt k to sum, mod q.
fn add_answers(all: &[Answers], k: usize, sum: &mut [Poly]) {
    for m in 0..all.len() {
        add_answer(&all[m][k], sum);
    }
}

/// Whether each bit that is set has a pick.
fn all_picked(bits: &[u8], picks: &[Option<Pick>]) -> bool {
    let mut fine = true;
    for k in 0..bits.len() {
        fine &= bits[k] == 0 || picks[k].is_some();
    }
    fine
}
fn and_bits(bits: &[u8], wanted: &mut [u8]) {
    for k in 0..bits.len() {
        wanted[k] &= bits[k];
    }
}
/// Clears in wanted the attempts that party j does not accept, if each bit that it sets has a pick.
fn read_bits(b: &[u8], j: Party, picks: &[Option<Pick>], wanted: &mut [u8]) -> Result<(), Abort> {
    let mut r = Reader::new(Abort::Party(j));
    let bits = r.codes(b, 1, wanted.len())?;
    r.done(b)?;
    if !all_picked(&bits, picks) {
        return Err(Abort::Party(j));
    }
    and_bits(&bits, wanted);
    Ok(())
}
fn read_all_bits(
    values: &[Vec<u8>],
    members: &[Party],
    picks: &[Option<Pick>],
    wanted: &mut [u8],
) -> Result<(), Abort> {
    let (mut ok, mut why) = (true, Abort::Refused);
    for m in 0..members.len() {
        if ok {
            let read = read_bits(&values[m], members[m], picks, wanted);
            if let Err(e) = read {
                ok = false;
                why = e;
            }
        }
    }
    if ok { Ok(()) } else { Err(why) }
}
fn count_ones(bits: &[u8]) -> u64 {
    let mut count = 0;
    for k in 0..bits.len() {
        count += u64::from(bits[k]);
    }
    count
}
/// Keeps the first four ones, and gives their number.
fn first_four(bits: &mut [u8]) -> usize {
    let mut count = 0;
    for k in 0..bits.len() {
        bits[k] &= u8::from(count < 4);
        count += usize::from(bits[k]);
    }
    count
}

impl Session {
    /// A session of the signer set s, on the handles that its members offered, in order, with a fresh salt for each.
    /// It gives the Commit request of each member.
    pub fn begin(
        g: &Group,
        s: Parties,
        handles: &[Vec<u8>],
        salts: &[Key],
    ) -> Result<(Self, Vec<Vec<u8>>), Abort> {
        let members = sets::members(s);
        if !is_quorum(&g.row, s, &members) || handles.len() != members.len() || salts.len() != members.len() {
            return Err(Abort::Refused);
        }
        let handles = heard(handles_of(handles, &members), handles)?;
        let requests = commit_requests(&handles, salts, &binding(g.row.bound, s, &handles));
        let session = Self {
            gid: g.gid,
            stage: 0,
            bound: g.row.bound,
            s,
            members,
            handles,
            cms: Vec::new(),
            sws: Vec::new(),
            sum: Vec::new(),
            ctx: Vec::new(),
            msg: Vec::new(),
            picks: Vec::new(),
            wanted: Vec::new(),
            local: 0,
            waiting: Vec::new(),
            made: 0,
            passed: 0,
        };
        Ok((session, requests))
    }
    /// Whether the session is bound.
    pub fn is_bound(&self) -> bool {
        self.bound
    }
    /// The members of the session.
    pub fn members(&self) -> &[Party] {
        &self.members
    }
    /// The attempts that had a challenge, and those that every member accepted, once the accept bits are in.
    pub fn attempts(&self) -> (u64, u64) {
        (self.made, self.passed)
    }
    /// Refuses a call out of order, or with a value for each member missing. A call changes the session only once all
    /// its tests have passed.
    fn ready(&self, stage: u8, values: usize) -> Result<(), Abort> {
        if self.stage != stage || values != self.members.len() { Err(Abort::Refused) } else { Ok(()) }
    }

    /// The same, for a call that takes the group of the session.
    fn ready_for(&self, g: &Group, stage: u8, values: usize) -> Result<(), Abort> {
        if same(&self.gid, &g.gid) { self.ready(stage, values) } else { Err(Abort::Refused) }
    }

    /// Takes the Commit values, and gives each member's next handle.
    pub fn committed(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        self.ready_for(g, 0, values.len())?;
        let mut all = Commits { cms: Vec::new(), sws: Vec::new(), next: Vec::new() };
        heard(read_commits(&g.row, &self.members, values, &mut all), values)?;
        let (bits, mut sum) = (g.row.bits(), Vec::new());
        pack::put(&mut sum, &sum_of(&all.sws, bits, g.row.level.k * g.row.attempts), bits);
        self.cms = all.cms;
        self.sws = all.sws;
        self.sum = sum;
        self.stage = 1;
        Ok(all.next)
    }

    /// The Reveal request of each member, for a context of at most 255 bytes.
    pub fn reveal(&mut self, ctx: &[u8], msg: &[u8]) -> Result<Vec<Vec<u8>>, Abort> {
        if ctx.len() > 255 {
            return Err(Abort::Refused);
        }
        self.ready(1, self.members.len())?;
        self.ctx = ctx.to_vec();
        self.msg = msg.to_vec();
        self.stage = 2;
        let mut tail = join(&self.s.to_le_bytes(), &self.cms);
        tail.extend_from_slice(&self.sum);
        tail.push(ctx.len() as u8);
        tail.extend_from_slice(ctx);
        tail.extend_from_slice(msg);
        Ok(addressed(&self.handles, &tail))
    }

    /// Bytes of a Reveal value less its gates: the seed of the pad, and a tag for each co-signer in a bound session.
    fn reveal_len(&self) -> usize {
        48 + 32 * (self.members.len() - 1) * usize::from(self.bound)
    }
    /// The pad of member m, if its seed opens its digest and its commitments lie below 1,024.
    fn opens(&self, g: &Group, m: usize, value: &[u8]) -> Result<Wiped<Vec<u8>>, Abort> {
        let refusal = Abort::Party(self.members[m]);
        if value.len() != self.reveal_len() {
            return Err(refusal);
        }
        let stream = opened(g, self.members[m], &value[..48]);
        if !same(&stream.0[..64], &self.cms[64 * m..64 * m + 64]) {
            return Err(refusal);
        }
        let (bits, mut high) = (g.row.bits(), self.sws[m].clone());
        add_wrapped(-1, &pack::take(&stream.0[64..], bits, high.len()), bits, &mut high);
        if pack::below(&high, 1024) { Ok(stream) } else { Err(refusal) }
    }
    fn pads(&self, g: &Group, values: &[Vec<u8>]) -> Result<Vec<Wiped<Vec<u8>>>, Abort> {
        let (mut out, mut ok, mut why) = (Vec::new(), true, Abort::Refused);
        for m in 0..values.len() {
            if ok {
                match self.opens(g, m, &values[m]) {
                    Ok(pad) => out.push(pad),
                    Err(e) => {
                        ok = false;
                        why = e;
                    }
                }
            }
        }
        if ok { Ok(out) } else { Err(why) }
    }
    /// The pads of the members and their Sign requests, from values with no gates, if each seed opens.
    fn open_clear(&self, g: &Group, values: &[Vec<u8>]) -> Result<(Pads, Vec<Vec<u8>>), Abort> {
        let pads = self.pads(g, values)?;
        let mut requests = addressed(&self.handles, &seeds_of(values));
        if self.bound {
            tag_requests(&mut requests, values);
        }
        Ok((pads, requests))
    }
    /// The same from the Reveal values. In a bound session it first removes the gates. A seed that stays closed then
    /// names nobody, since the false gate can be a co-signer's.
    fn open_all(&self, g: &Group, values: &[Vec<u8>]) -> Result<(Pads, Vec<Vec<u8>>), Abort> {
        if !self.bound {
            return self.open_clear(g, values);
        }
        let bad = misfit(&self.members, values);
        if bad != 0 {
            return Err(Abort::Party(bad));
        }
        match self.open_clear(g, &clear_values(values)) {
            Ok(both) => Ok(both),
            Err(_) => Err(Abort::Nobody),
        }
    }
    /// The tests of Reveal on the value of the member own alone, which has len bytes. In a bound session its seed lies
    /// under a gate, and only the length is tested.
    pub(crate) fn test_early(&self, g: &Group, own: Party, value: &[u8], len: usize) -> Result<(), Abort> {
        self.ready_for(g, 2, self.members.len())?;
        if !sets::has(self.s, own) {
            return Err(Abort::Refused);
        }
        if value.len() != len {
            return Err(sender(own, value));
        }
        if !self.bound {
            self.opens(g, sets::place(self.s, own), value)?;
        }
        Ok(())
    }
    /// Takes the Reveal values, tests each seed, steers each attempt, and gives the Sign requests.
    pub fn revealed(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        self.ready_for(g, 2, values.len())?;
        if g.row.wanted {
            return Err(Abort::Refused);
        }
        let (pads, requests) = heard(self.open_all(g, values), values)?;
        let picks = steer_all(g, &g.mu(&self.ctx, &self.msg), &self.sum, &pads);
        if !some(&picks) {
            return Err(Abort::Nobody);
        }
        self.made += count_picks(&picks);
        self.picks = picks;
        self.stage = 3;
        Ok(requests)
    }

    /// Under the option of wanted attempts, takes the Reveal values, tests each seed, and gives the Sign request of the
    /// local signer, which wants all attempts.
    pub fn revealed_first(&mut self, g: &Group, values: &[Vec<u8>], local: Party) -> Result<Vec<u8>, Abort> {
        self.ready_for(g, 2, values.len())?;
        if !(g.row.wanted & sets::has(self.s, local)) {
            return Err(Abort::Refused);
        }
        let (_, requests) = heard(self.open_all(g, values), values)?;
        self.local = sets::place(self.s, local);
        self.waiting = requests;
        self.stage = 6;
        Ok(join(&self.waiting[self.local], &pack::put_codes(&vec![1; g.row.attempts], 1)))
    }
    /// Whether picks come from this session.
    fn steered(&self, g: &Group, picks: &Picks) -> bool {
        same(&picks.mu, &g.mu(&self.ctx, &self.msg))
            & same(&picks.cms, &self.cms)
            & same(&picks.sum, &self.sum)
    }
    /// Takes the local signer's Sign value and picks, and gives the others' Sign requests in order, for the
    /// attempts that it accepted, or None if none. It refuses picks of another key and names the local signer
    /// for picks of another session or a bit with no pick. signed then names a member that sets another bit,
    /// unless a value is empty.
    pub fn follow(&mut self, g: &Group, value: &[u8], picks: Picks) -> Result<Option<Vec<Vec<u8>>>, Abort> {
        self.ready_for(g, 6, self.members.len())?;
        if !same(&picks.gid, &g.gid) {
            return Err(Abort::Refused);
        }
        let refusal = sender(self.members[self.local], value);
        let want = read_want(value, 0, g.row.attempts, refusal)?;
        if !self.steered(g, &picks) || !all_picked(&want, &picks.all) {
            return Err(refusal);
        }
        let mut all = picks.all;
        self.made += count_picks(&all);
        keep(&want, &mut all);
        self.picks = all;
        if count_ones(&want) == 0 {
            self.stage = 5;
            return Ok(None);
        }
        self.stage = 3;
        Ok(Some(others(&self.waiting, self.local, &pack::put_codes(&want, 1))))
    }

    /// The attempts that a value answers: it lists them in the masked form, and else they are the wanted ones.
    fn listed(&self, g: &Group, r: &mut Reader, b: &[u8]) -> Result<Vec<u8>, Abort> {
        if self.stage == 3 { r.codes(b, 1, g.row.attempts) } else { Ok(self.wanted.clone()) }
    }
    /// The responses of member m.
    fn answers(&self, g: &Group, m: usize, b: &[u8]) -> Result<Answers, Abort> {
        let mut r = Reader::new(Abort::Party(self.members[m]));
        let bits = self.listed(g, &mut r, b)?;
        let out = responses(&mut r, b, self.members[m], &bits, &self.picks, g.row.level.l)?;
        r.done(b)?;
        Ok(out)
    }
    fn all_answers(&self, g: &Group, values: &[Vec<u8>]) -> Result<Vec<Answers>, Abort> {
        let (mut out, mut ok, mut why) = (Vec::new(), true, Abort::Refused);
        for m in 0..values.len() {
            if ok {
                match self.answers(g, m, &values[m]) {
                    Ok(x) => out.push(x),
                    Err(e) => {
                        ok = false;
                        why = e;
                    }
                }
            }
        }
        if ok { Ok(out) } else { Err(why) }
    }
    /// The signature of attempt k, if all members answered it and it combines.
    fn combine_at(&self, g: &Group, all: &[Answers], k: usize) -> Option<Vec<u8>> {
        if !answered(all, k) {
            return None;
        }
        match &self.picks[k] {
            Some(p) => {
                let mut z = zeros(g.row.level.l);
                add_answers(all, k, &mut z);
                add_mod(1, &steer::offset(&g.row.level, p.shift), &mut z);
                signature(g, p, &z, &self.ctx, &self.msg)
            }
            None => None,
        }
    }
    /// The signature of the first attempt that combines.
    fn combine(&self, g: &Group, all: &[Answers], attempts: usize) -> Option<Vec<u8>> {
        let mut found = None;
        for k in 0..attempts {
            if found.is_none() {
                found = self.combine_at(g, all, k);
            }
        }
        found
    }

    /// Takes the Sign values of the masked form, and gives the signature, or None if no attempt combines.
    pub fn signed(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        if g.row.form() != Form::Masked {
            return Err(Abort::Refused);
        }
        self.ready_for(g, 3, values.len())?;
        let all = heard(self.all_answers(g, values), values)?;
        self.passed += count_answered(&all, g.row.attempts);
        self.stage = 5;
        Ok(self.combine(g, &all, g.row.attempts))
    }

    /// Takes the accept bits, and gives the Respond requests for the first four attempts that all members accept, or
    /// None if there is none.
    pub fn flagged(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<Vec<u8>>>, Abort> {
        if g.row.form() != Form::Flags {
            return Err(Abort::Refused);
        }
        self.ready_for(g, 3, values.len())?;
        let mut wanted = vec![1; g.row.attempts];
        heard(read_all_bits(values, &self.members, &self.picks, &mut wanted), values)?;
        self.passed += count_ones(&wanted);
        let count = first_four(&mut wanted);
        let list = pack::put_codes(&wanted, 1);
        self.wanted = wanted;
        self.stage = 4;
        if count == 0 { Ok(None) } else { Ok(Some(addressed(&self.handles, &list))) }
    }

    /// Takes the responses, where accept bits go first, and gives the signature, or None if no wanted attempt
    /// combines.
    pub fn responded(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        self.ready_for(g, 4, values.len())?;
        let all = heard(self.all_answers(g, values), values)?;
        self.stage = 5;
        Ok(self.combine(g, &all, g.row.attempts))
    }
}

fn unsigned_poly(p: &Poly) -> [u32; 256] {
    let mut out = [0; 256];
    for i in 0..256 {
        out[i] = freeze(p[i]) as u32;
    }
    out
}
/// The first count polynomials of v mod q, as mldsa holds them.
fn unsigned<const N: usize>(v: &[Poly], count: usize) -> [[u32; 256]; N] {
    let mut out = [[0; 256]; N];
    for l in 0..count {
        out[l] = unsigned_poly(&v[l]);
    }
    out
}

/// The signature of a pick with the summed response z mod q, if a hint of at most omega ones leads from z to the
/// pick's buckets and ML-DSA.Verify then accepts it.
pub(crate) fn signature(g: &Group, p: &Pick, z: &[Poly], ctx: &[u8], msg: &[u8]) -> Option<Vec<u8>> {
    let zq = unsigned::<MAX_L>(z, g.row.level.l);
    let w1 = unsigned::<MAX_K>(&p.w1, g.row.level.k);
    let mut sig = vec![0; g.set.sig_len()];
    let made = match &g.public {
        Some(key) => key.assemble_for(&unsigned_poly(&p.c), &p.ctilde, &zq, &w1, &mut sig),
        None => false,
    };
    if made && crate::ext::verify_stock(g.set, &g.pk, ctx, msg, &sig) { Some(sig) } else { None }
}
