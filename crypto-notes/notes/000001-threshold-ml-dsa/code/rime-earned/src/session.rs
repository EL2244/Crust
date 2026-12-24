//! A party's steps in a signing session. Each step takes the state that the step before it left. A refusal erases the
//! state, but for a request of another account and for a wait, which give it back.
use crate::Abort;
use crate::Account;
use crate::Digest;
use crate::Parties;
use crate::file::File;
use crate::frame::COIN;
use crate::frame::TOKEN;
use crate::frame::bytes;
use crate::frame::h;
use crate::group::Group;
use crate::hash;
use crate::nonce;
use crate::nonce::Nonce;
use crate::pack;
use crate::params::Places;
use crate::params::RESPONSES;
use crate::params::Row;
use crate::pick;
use crate::process::Process;
use crate::process::SEAT;
use crate::respond;
use crate::signer::Formed;
use crate::signer::Signer;
use crate::test;
use crate::view;
use crate::view::Highs;
use crate::view::PAIR;
use crate::view::SEED;
use crate::wipe::DEEP;
use crate::wipe::STEP;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wire;
use crate::wire::HEAD;
use crate::wire::NAMED;
use mldsa::Poly;
use mldsa::SignedPoly;

/// Why a step gives no next state.
pub enum Stop<S> {
    /// (E0): the caller is not the account of the state, which stays.
    Stranger(S),
    /// (E1): the credit is short. The state stays, and the reply leaves but is never stored.
    Wait(S, Vec<u8>),
    /// The state is erased.
    Ended(Abort),
}
fn ended<T, S>(result: Result<T, Abort>) -> Result<T, Stop<S>> {
    match result {
        Ok(x) => Ok(x),
        Err(e) => Err(Stop::Ended(e)),
    }
}

/// What names a state: its seat in a process, its key, its account and its digest cm.
struct Name {
    home: [u8; SEAT],
    gid: Digest,
    account: Account,
    cm: Digest,
}
/// What a state holds from Commit on.
struct Drawn {
    name: Name,
    second: Digest,
    tk: Wiped<Digest>,
    /// sd, then sd'.
    seeds: Wiped<[u8; 96]>,
    /// The pads of refinements.
    fine: Wiped<Vec<u8>>,
    nonces: Vec<Nonce>,
}
/// A kept attempt: the image of its offset, its set and, once it is live, the sum of refinements. Lists hold it, and
/// Ready, in a box, since an empty place of its size would take unwritten bytes from the stack to the heap.
struct Kept {
    o: Vec<u32>,
    places: Places,
    sum: Vec<u16>,
}
/// An attempt whose flag is set, with c' and the value of its pick.
pub(crate) struct Ready {
    pub y: Wiped<Vec<SignedPoly>>,
    pub c: Poly,
    pub ctilde: Vec<u8>,
}

/// A state after Commit.
pub struct Committed(Drawn);
/// A state after Open.
pub struct Opened {
    d: Drawn,
    set: Parties,
    /// The complement of the set, against which the later steps test it.
    mirror: Parties,
    formed: Formed,
    fd: Digest,
    list: Vec<u8>,
    sums: Vec<u16>,
    vw: Digest,
}
/// A state after Refine.
pub struct Refined {
    d: Drawn,
    set: Parties,
    mirror: Parties,
    formed: Formed,
    list: Vec<u8>,
    base: Vec<u16>,
    kept: Vec<Option<Box<Kept>>>,
    /// The view that the last step left.
    vw: Digest,
}
/// A state after Reveal, in which only live attempts are kept.
pub struct Revealed {
    r: Refined,
    mu: Digest,
}
/// A state after Sign or Respond.
pub struct Flagged {
    name: Name,
    set: Parties,
    mirror: Parties,
    answer: Wiped<Vec<SignedPoly>>,
    vw: Digest,
    ready: Vec<Option<Box<Ready>>>,
    /// The responses that were paid.
    given: usize,
}

impl Name {
    /// (C0): the key of the state, if the state was made at this seat and the request names the step and the state.
    fn fits<'a>(&self, p: &'a Process, step: u8, request: &[u8]) -> Result<&'a Signer, Abort> {
        let s = p.home(&self.home, &self.gid, &self.account)?;
        if request.len() < HEAD {
            return Err(Abort::Malformed);
        }
        if request[0] == step && request[1..NAMED] == self.cm { Ok(s) } else { Err(Abort::Refused) }
    }
}

/// A seed that fails its digest names the coordinator, which tests each seed before it relays it.
pub(crate) fn relayed<T>(result: Result<T, Abort>) -> Result<T, Abort> {
    match result {
        Ok(x) => Ok(x),
        Err(Abort::Party(_)) => Err(Abort::Coordinator),
        Err(e) => Err(e),
    }
}

/// x mod m for a secret x below 2^16, with inverse = 2^32 / m + 1.
#[inline(always)]
fn residue(x: u32, m: u32, inverse: u64) -> u16 {
    let whole = (u64::from(x).wrapping_mul(inverse) >> 32) as u32;
    x.wrapping_sub(whole.wrapping_mul(m)) as u16
}
fn inverse(m: u32) -> u64 {
    (1 << 32) / u64::from(m) + 1
}
/// Appends the padded numbers of the coarse points of one attempt.
fn put_padded(row: &Row, x: &Nonce, low: &[u8], top: &[u8], out: &mut Vec<u8>) {
    let (wide, other, mut v) = (inverse(16 * row.l0), inverse(16 * row.l), vec![0u16; row.places()]);
    for p in 0..v.len() {
        let (l, inv) = (row.steps(p), if p < 256 { wide } else { other });
        let (turn, pad) =
            (16 * l, u32::from(low[p]).wrapping_add(l.wrapping_mul(u32::from(view::nibble(top, p)))));
        let k = i32::from(x.k.0[p / 256][p % 256]) as u32;
        v[p] = residue(k.wrapping_add(turn).wrapping_add(pad), turn, inv);
    }
    ct::open_slice(&v);
    pack::put_coarse(out, row, &v);
}
/// Appends the padded refinements of one attempt.
fn put_refined(row: &Row, r: &[i32], pads: &[u8], out: &mut Vec<u8>) {
    let (inv, mut v) = (inverse(row.fine), vec![0u16; r.len()]);
    for i in 0..r.len() {
        let x = (r[i] as u32).wrapping_add(2 * row.fine).wrapping_add(u32::from(pads[i]));
        v[i] = residue(x, row.fine, inv);
    }
    ct::open_slice(&v);
    pack::put_fine(out, row, &v);
}
/// The K nonces of a token, or fewer if a draw fails.
fn draw_all(g: &Group, tk: &Digest) -> Vec<Nonce> {
    let (mut out, mut good) = (Vec::with_capacity(g.row.k), true);
    for j in 0..g.row.k {
        if good {
            match nonce::draw(g, tk, j as u16) {
                Some(x) => out.push(x),
                None => good = false,
            }
        }
    }
    out
}
fn token(s: &Signer, fresh: &[u8; 48], stamp: &[u8]) -> Wiped<Digest> {
    let label: Wiped<Digest> = h(b"token").part(&s.g.gid).word(s.i).part(fresh).part(stamp).secret();
    let mut block = Wiped::new([[0u8; 136]; 1]);
    hash::f(s.own(), TOKEN, 0, &label.0, &mut block.0[..]);
    cut(&block.0[0], 0)
}
/// Appends the values of one vector of sums, and says whether it decodes.
fn take_sum(row: &Row, b: &[u8], out: &mut Vec<u16>) -> bool {
    match pack::take_coarse(row, b) {
        Ok(v) => {
            out.extend_from_slice(&v);
            true
        }
        Err(_) => false,
    }
}
/// The values of K vectors of lenA bytes.
pub(crate) fn take_sums(row: &Row, b: &[u8]) -> Result<Vec<u16>, Abort> {
    let (len, mut out, mut fine) = (pack::coarse_len(row), Vec::with_capacity(row.places() * row.k), true);
    for j in 0..row.k {
        fine &= take_sum(row, &b[len * j..len * (j + 1)], &mut out);
    }
    if fine { Ok(out) } else { Err(Abort::Malformed) }
}

/// The draws, the digests and the padded vectors of Commit.
fn commit_step(
    s: &Signer,
    home: &[u8; SEAT],
    account: &Account,
    fresh: &[u8; 48],
    stamp: &[u8],
    request: &[u8],
) -> Result<(Committed, Vec<u8>), Abort> {
    respond::still_sound(s)?;
    let (g, row, places) = (s.group(), &s.g.row, s.g.row.places());
    let tk = token(s, fresh, stamp);
    let nonces = draw_all(g, &tk.0);
    if nonces.len() != row.k {
        return Err(Abort::Nobody);
    }
    let seeds: Wiped<[u8; 96]> = h(b"seeds").part(&tk.0[..]).secret();
    let low = view::low(g, s.i, &seeds.0[..SEED])?;
    let high = view::high(g, s.i, &seeds.0[SEED..])?;
    let mut out = wire::reply(request, &[], PAIR + row.k * pack::coarse_len(row));
    out.extend_from_slice(&low.cm);
    out.extend_from_slice(&high.cm);
    for j in 0..row.k {
        let pads = &low.pads.0[places * j..places * (j + 1)];
        put_padded(row, &nonces[j], pads, &high.top.0[places / 2 * j..], &mut out);
    }
    let name = Name { home: *home, gid: g.gid, account: *account, cm: low.cm };
    Ok((Committed(Drawn { name, second: high.cm, tk, seeds, fine: high.fine, nonces }), out))
}

impl Process {
    /// Commit, for the account that the transport names, on 48 fresh bytes that are not zero and a request that names a key of this
    /// process: the state, and the two digests with the padded vectors. No credit changes.
    pub fn commit(
        &mut self,
        account: &Account,
        fresh: &[u8; 48],
        request: &[u8],
    ) -> Result<(Committed, Vec<u8>), Abort> {
        ct::wiped!(STEP, {
            if request.len() != HEAD {
                return Err(Abort::Malformed);
            }
            if request[0] != wire::COMMIT || same(fresh, &[0; 48]) {
                return Err(Abort::Refused);
            }
            let gid = pack::digest_at(request, 1);
            let (stamp, seat) = (self.stamp(&gid, account)?, self.seat(&gid)?);
            commit_step(self.home(&seat, &gid, account)?, &seat, account, fresh, &stamp, request)
        })
    }
}

/// (C1) on the set, which the caller approves: the own place in it.
fn own_place(s: &Signer, set: Parties, named: &[u8]) -> Result<usize, Abort> {
    let own = s.i - s.g.row.first_party();
    if !same(named, &set.to_le_bytes()[..named.len()])
        || !view::quorum(&s.g.row, set)
        || (set >> own) & 1 == 0
    {
        return Err(Abort::Refused);
    }
    Ok(view::members(&s.g.row, set & ((1 << own) - 1)).len())
}
/// Tests the set of a state against its second copy, and as (C1) did at Open. Else memory has changed.
fn seated(s: &Signer, set: Parties, mirror: Parties) -> Result<(), Abort> {
    let own = s.i - s.g.row.first_party();
    if set == !mirror && view::quorum(&s.g.row, set) && (set >> own) & 1 == 1 {
        Ok(())
    } else {
        Err(Abort::Fault)
    }
}
/// The tests of Open on Paired and on public values, which give the sums and the view.
fn open_tests(
    d: &Drawn,
    p: &Process,
    file: &File,
    set: Parties,
    request: &[u8],
) -> Result<(Vec<u8>, Vec<u16>, Digest), Abort> {
    let s = d.name.fits(p, wire::OPEN, request)?;
    respond::still_sound(s)?;
    if !s.g.sound() {
        return Err(Abort::Fault);
    }
    let row = &s.g.row;
    let list_at = HEAD + 64 + row.set_len();
    let at = list_at + PAIR * row.t;
    if request.len() != at + row.k * pack::coarse_len(row) {
        return Err(Abort::Malformed);
    }
    let sums = take_sums(row, &request[at..])?;
    let own = list_at + PAIR * own_place(s, set, &request[HEAD + 64..list_at])?;
    if request[own..own + 64] != d.name.cm || request[own + 64..own + PAIR] != d.second {
        return Err(Abort::Coordinator);
    }
    if file.gid != d.name.gid || request[HEAD..HEAD + 64] != file.fd {
        return Err(Abort::Refused);
    }
    let vw = view::first(&s.g, &file.fd, set, &request[list_at..at], &request[at..]);
    Ok((request[list_at..at].to_vec(), sums, vw))
}
fn open_step(
    d: Drawn,
    p: &mut Process,
    file: &File,
    set: Parties,
    request: &[u8],
) -> Result<(Opened, Vec<u8>), Abort> {
    let (list, sums, vw) = open_tests(&d, p, file, set, request)?;
    let formed = p.formed(&d.name.gid, set)?;
    p.raise(&d.name.gid, &d.name.account);
    ct::open_slice(&d.seeds.0[..SEED]);
    let mut out = wire::reply(request, &[], SEED);
    out.extend_from_slice(&d.seeds.0[..SEED]);
    Ok((Opened { d, set, mirror: !set, formed, fd: file.fd, list, sums, vw }, out))
}

impl Committed {
    /// The digest cm, under which the host keeps the state.
    pub fn handle(&self) -> &Digest {
        &self.0.name.cm
    }
    /// The account of the state.
    pub fn account(&self) -> &Account {
        &self.0.name.account
    }
    /// Open: binds the session to the signer set that the caller approves (C1) and to the file in hand (C1'), forms
    /// the rest and raises the credit. A fixed set is the set of all parties.
    pub fn open(
        self,
        p: &mut Process,
        account: &Account,
        file: &File,
        set: Parties,
        request: &[u8],
    ) -> Result<(Opened, Vec<u8>), Stop<Committed>> {
        ct::wiped!(DEEP, {
            if *account != self.0.name.account {
                return Err(Stop::Stranger(self));
            }
            ended(open_step(self.0, p, file, set, request))
        })
    }
    /// Expire on a request: erases the state, or gives it back to a stranger. On the word of the host it is dropped.
    pub fn expire(self, account: &Account) -> Option<Committed> {
        if *account == self.0.name.account { None } else { Some(self) }
    }
}

/// Refines attempt j under the offset e, and appends its values if it is kept.
fn refine_one(
    g: &Group,
    file: &File,
    o: &mut Opened,
    seeds: &[u8],
    base: &[u16],
    j: usize,
    e: u16,
    out: &mut Vec<u8>,
) -> Option<Box<Kept>> {
    let (image, count) = (file.off(g, e, base).o, g.row.refined());
    let places = view::places(&g.row, &o.vw, seeds, j as u16, base, &image)?;
    let (r, keep) = nonce::finer(g, &o.d.tk.0, j as u16, &mut o.d.nonces[j], &places);
    if !keep {
        return None;
    }
    put_refined(&g.row, &r.0, &o.d.fine.0[count * j..count * (j + 1)], out);
    Some(Box::new(Kept { o: image, places, sum: Vec::new() }))
}
fn refine_step(mut o: Opened, p: &Process, file: &File, request: &[u8]) -> Result<(Refined, Vec<u8>), Abort> {
    let s = o.d.name.fits(p, wire::REFINE, request)?;
    respond::still_sound(s)?;
    seated(s, o.set, o.mirror)?;
    let (g, k, places) = (s.group(), s.g.row.k, s.g.row.places());
    if file.gid != o.d.name.gid || file.fd != o.fd {
        return Err(Abort::Refused);
    }
    let (named_at, offsets_at) = (HEAD + SEED * g.row.t, HEAD + SEED * g.row.t + pack::bits_len(k));
    if request.len() < offsets_at {
        return Err(Abort::Malformed);
    }
    let named = pack::take_bits(&request[named_at..offsets_at], k)?;
    if request.len() != offsets_at + 2 * pack::ones(&named) {
        return Err(Abort::Malformed);
    }
    let seeds = &request[HEAD..named_at];
    let base = relayed(view::unpadded(g, &view::members(&g.row, o.set), &o.list, seeds, &o.sums))?;
    let (mut kept, mut bits, mut values, mut at) = (Vec::new(), Vec::new(), Vec::new(), offsets_at);
    for j in 0..k {
        let mut x = None;
        if named[j] {
            let e = u16::from_le_bytes([request[at], request[at + 1]]);
            x = refine_one(g, file, &mut o, seeds, &base[places * j..places * (j + 1)], j, e, &mut values);
            at += 2;
        }
        bits.push(x.is_some());
        kept.push(x);
    }
    let mut out = wire::reply(request, &[], 0);
    pack::put_bits(&mut out, &bits);
    out.extend_from_slice(&values);
    let vw = view::second(&g.row, &o.vw, seeds, &request[named_at..offsets_at], &request[offsets_at..]);
    #[cfg(feature = "trial-rows")]
    {
        o.set ^= crate::hooks::slip(wire::REFINE);
    }
    Ok((
        Refined { d: o.d, set: o.set, mirror: o.mirror, formed: o.formed, list: o.list, base, kept, vw },
        out,
    ))
}

impl Opened {
    /// The digest cm.
    pub fn handle(&self) -> &Digest {
        &self.d.name.cm
    }
    /// The account of the state.
    pub fn account(&self) -> &Account {
        &self.d.name.account
    }
    /// The name of the file that Refine needs.
    pub fn file(&self) -> &Digest {
        &self.fd
    }
    /// Refine: tests the file (C11), the seeds and the offsets, and gives the keep bits with the padded refinements.
    pub fn refine(
        self,
        p: &Process,
        account: &Account,
        file: &File,
        request: &[u8],
    ) -> Result<(Refined, Vec<u8>), Stop<Opened>> {
        ct::wiped!(STEP, {
            if *account != self.d.name.account {
                return Err(Stop::Stranger(self));
            }
            ended(refine_step(self, p, file, request))
        })
    }
    /// Expire on a request: erases the state, or gives it back to a stranger. On the word of the host it is dropped.
    pub fn expire(self, account: &Account) -> Option<Opened> {
        if *account == self.d.name.account { None } else { Some(self) }
    }
}

/// A live attempt with its sum (C5).
fn enliven(row: &Row, kept: Option<Box<Kept>>, b: &[u8]) -> Result<Box<Kept>, Abort> {
    let sum = pack::take_fine(row, b)?;
    match kept {
        Some(x) => Ok(Box::new(Kept { o: x.o, places: x.places, sum })),
        None => Err(Abort::Refused),
    }
}
/// Keeps the live attempts alone, each with its sum.
fn keep_live(row: &Row, kept: &mut [Option<Box<Kept>>], live: &[bool], sums: &[u8]) -> Result<(), Abort> {
    let (len, mut at, mut result) = (pack::fine_len(row), 0, Ok(()));
    for j in 0..kept.len() {
        let x = kept[j].take();
        if live[j] {
            match enliven(row, x, &sums[at..at + len]) {
                Ok(y) => kept[j] = Some(y),
                Err(e) => result = Err(e),
            }
            at += len;
        }
    }
    result
}
fn reveal_step(
    mut r: Refined,
    p: &Process,
    gid: &Digest,
    ctx: &[u8],
    msg: &[u8],
    request: &[u8],
) -> Result<(Revealed, Vec<u8>), Abort> {
    let s = r.d.name.fits(p, wire::REVEAL, request)?;
    respond::still_sound(s)?;
    seated(s, r.set, r.mirror)?;
    let row = &s.g.row;
    let sums_at = HEAD + pack::bits_len(row.k);
    if request.len() < sums_at {
        return Err(Abort::Malformed);
    }
    let live = pack::take_bits(&request[HEAD..sums_at], row.k)?;
    let ctx_at = sums_at + pack::fine_len(row) * pack::ones(&live);
    if request.len() <= ctx_at || request.len() - ctx_at - 1 < usize::from(request[ctx_at]) {
        return Err(Abort::Malformed);
    }
    keep_live(row, &mut r.kept, &live, &request[sums_at..ctx_at])?;
    let msg_at = ctx_at + 1 + usize::from(request[ctx_at]);
    if *gid != r.d.name.gid || !same(&request[ctx_at + 1..msg_at], ctx) || !same(&request[msg_at..], msg) {
        return Err(Abort::Refused);
    }
    let mu = message_hash(&s.g, ctx, msg);
    r.vw = view::third(row, &r.vw, &mu, &request[HEAD..sums_at], &request[sums_at..ctx_at]);
    let mut tags = Wiped::new(Vec::with_capacity(row.tag_len() * row.t));
    respond::put_tags(s, r.set, &r.vw, &mut tags.0);
    respond::still_sound(s)?;
    ct::open_slice(&r.d.seeds.0[SEED..]);
    let mut out = wire::reply(request, &[], SEED + tags.0.len());
    out.extend_from_slice(&r.d.seeds.0[SEED..]);
    out.extend_from_slice(&tags.0);
    Ok((Revealed { r, mu }, out))
}
/// mu of FIPS 204 in the pure mode, for a context of at most 255 bytes.
pub(crate) fn message_hash(g: &Group, ctx: &[u8], msg: &[u8]) -> Digest {
    let input = pack::join(&pack::join(&pack::join(&g.tr, &[0, ctx.len() as u8]), ctx), msg);
    let mut mu = [0; 64];
    hash::shake256(&input, &mut mu);
    mu
}

impl Refined {
    /// The digest cm.
    pub fn handle(&self) -> &Digest {
        &self.d.name.cm
    }
    /// The account of the state.
    pub fn account(&self) -> &Account {
        &self.d.name.account
    }
    /// The signer set.
    pub fn signers(&self) -> Parties {
        self.set
    }
    /// Reveal: binds the session to the key, context and message that the caller approves (C6), and opens the top
    /// bits. A caller with no approval drops the state.
    pub fn reveal(
        self,
        p: &Process,
        account: &Account,
        gid: &Digest,
        ctx: &[u8],
        msg: &[u8],
        request: &[u8],
    ) -> Result<(Revealed, Vec<u8>), Stop<Refined>> {
        ct::wiped!(STEP, {
            if *account != self.d.name.account {
                return Err(Stop::Stranger(self));
            }
            ended(reveal_step(self, p, gid, ctx, msg, request))
        })
    }
    /// Expire on a request: erases the state, or gives it back to a stranger. On the word of the host it is dropped.
    pub fn expire(self, account: &Account) -> Option<Refined> {
        if *account == self.d.name.account { None } else { Some(self) }
    }
}

/// The test of a live attempt j, which gives what a response needs if the flag is set.
fn flag(g: &Group, v: &Revealed, highs: &Highs, seeds: &[u8], j: usize, x: &Kept) -> Option<Box<Ready>> {
    let (nonce, count, places) = (&v.r.d.nonces[j], g.row.refined(), g.row.places());
    let (base, top) = (&v.r.base[places * j..places * (j + 1)], &highs.top[places * j..places * (j + 1)]);
    let a = pick::point(&g.row, base, top, &x.sum, &highs.fine[count * j..count * (j + 1)], &x.places, &x.o);
    let chosen = pick::pick(g, &v.mu, &pick::label(&v.r.vw, seeds, j), &a, &x.places)?;
    if !g.admit.admits(&g.tables, &chosen.fit.spec, &x.places) {
        return None;
    }
    let e = test::exponent(&g.row, &v.r.formed.rest.0, &chosen.fit.c, &nonce.y.0, &nonce.n.0, &x.places);
    if !ct::open(test::accept(e, &bytes(&v.r.d.tk.0, COIN, j as u16, 0, 0, 12).0)) {
        return None;
    }
    Some(Box::new(Ready { y: Wiped::new(nonce.y.0.to_vec()), c: chosen.fit.c, ctilde: chosen.ctilde }))
}
fn sign_step(v: Revealed, p: &Process, request: &[u8]) -> Result<(Flagged, Vec<u8>), Abort> {
    let s = v.r.d.name.fits(p, wire::SIGN, request)?;
    respond::still_sound(s)?;
    seated(s, v.r.set, v.r.mirror)?;
    let row = &s.g.row;
    let tags_at = HEAD + SEED * row.t;
    if request.len() != tags_at + row.tag_len() * (row.t - 1) {
        return Err(Abort::Malformed);
    }
    let seeds = &request[HEAD..tags_at];
    let highs = relayed(view::highs(&s.g, &view::members(row, v.r.set), &v.r.list, seeds))?;
    let tagged = respond::tagged(s, v.r.set, &v.r.vw, &request[tags_at..]);
    respond::still_sound(s)?;
    if !tagged {
        return Err(Abort::Nobody);
    }
    let (mut ready, mut flags) = (Vec::new(), Vec::new());
    for j in 0..row.k {
        let x = match &v.r.kept[j] {
            Some(x) => flag(&s.g, &v, &highs, seeds, j, x),
            None => None,
        };
        flags.push(x.is_some());
        ready.push(x);
    }
    let mut out = wire::reply(request, &[], 0);
    pack::put_bits(&mut out, &flags);
    let r = v.r;
    #[cfg(feature = "trial-rows")]
    let r = Refined { set: r.set ^ crate::hooks::slip(wire::SIGN), ..r };
    Ok((
        Flagged {
            name: r.d.name,
            set: r.set,
            mirror: r.mirror,
            answer: r.formed.answer,
            vw: r.vw,
            ready,
            given: 0,
        },
        out,
    ))
}

impl Revealed {
    /// The digest cm.
    pub fn handle(&self) -> &Digest {
        &self.r.d.name.cm
    }
    /// The account of the state.
    pub fn account(&self) -> &Account {
        &self.r.d.name.account
    }
    /// Sign: tests the second seeds and the tags, runs the test on the pick of each live attempt, and gives the flags.
    pub fn sign(
        self,
        p: &Process,
        account: &Account,
        request: &[u8],
    ) -> Result<(Flagged, Vec<u8>), Stop<Revealed>> {
        ct::wiped!(STEP, {
            if *account != self.r.d.name.account {
                return Err(Stop::Stranger(self));
            }
            ended(sign_step(self, p, request))
        })
    }
    /// Expire on a request: erases the state, or gives it back to a stranger. On the word of the host it is dropped.
    pub fn expire(self, account: &Account) -> Option<Revealed> {
        if *account == self.r.d.name.account { None } else { Some(self) }
    }
}

/// The attempts of a request, which must rise and lie below K. So a list of more than K is refused before it is read.
fn take_list(b: &[u8], k: usize) -> Result<Vec<usize>, Abort> {
    if b.len() > 2 * k {
        return Err(Abort::Malformed);
    }
    let (mut out, mut fine, mut least) = (Vec::new(), b.len() % 2 == 0 && !b.is_empty(), 0);
    for a in 0..b.len() / 2 {
        let j = usize::from(u16::from_le_bytes([b[2 * a], b[2 * a + 1]]));
        fine &= least <= j && j < k;
        least = j + 1;
        out.push(j);
    }
    if fine { Ok(out) } else { Err(Abort::Malformed) }
}
/// The number of listed attempts that are flagged and not erased.
fn flagged(ready: &[Option<Box<Ready>>], list: &[usize]) -> usize {
    let mut count = 0;
    for a in 0..list.len() {
        count += usize::from(ready[list[a]].is_some());
    }
    count
}
/// What the echo reads of the picks in a list.
fn picks(ready: &[Option<Box<Ready>>], list: &[usize]) -> Vec<u8> {
    let mut out = Vec::new();
    for a in 0..list.len() {
        if let Some(x) = &ready[list[a]] {
            wire::put_pick(&x.ctilde, &x.c, &mut out);
        }
    }
    out
}
/// (C0), (C8') and the reply, which has not left yet, with the list.
fn responses(f: &Flagged, p: &Process, request: &[u8]) -> Result<(Vec<usize>, Vec<u8>), Abort> {
    let s = f.name.fits(p, wire::RESPOND, request)?;
    respond::still_sound(s)?;
    seated(s, f.set, f.mirror)?;
    let list = take_list(&request[HEAD..], s.g.row.k)?;
    if flagged(&f.ready, &list) != list.len() || f.given + list.len() > RESPONSES {
        return Err(Abort::Refused);
    }
    let mut out = wire::reply(request, &picks(&f.ready, &list), respond::room(&s.g.row, list.len()));
    #[cfg(feature = "trial-rows")]
    let f = plays::Struck::of(f);
    respond::put_responses(s, f.set, f.mirror, &f.vw, &f.answer.0, &f.ready, &list, &mut out)?;
    Ok((list, out))
}
fn respond_step(mut f: Flagged, p: &mut Process, request: &[u8]) -> Result<(Flagged, Vec<u8>), Abort> {
    let (list, out) = responses(&f, p, request)?;
    p.charge(&f.name.gid, &f.name.account, list.len());
    f.given += list.len();
    for a in 0..list.len() {
        let _ = f.ready[list[a]].take();
    }
    Ok((f, out))
}
/// The length of the list in a request, as (E1) reads it.
fn asked(request: &[u8]) -> usize {
    if request.len() > HEAD { (request.len() - HEAD) / 2 } else { 0 }
}

impl Flagged {
    /// The digest cm.
    pub fn handle(&self) -> &Digest {
        &self.name.cm
    }
    /// The account of the state.
    pub fn account(&self) -> &Account {
        &self.name.account
    }
    /// Respond: waits if the credit is short (E1), and else takes the price off, gives the responses and erases their
    /// attempts. The state stays for its other attempts.
    pub fn respond(
        self,
        p: &mut Process,
        account: &Account,
        request: &[u8],
    ) -> Result<(Flagged, Vec<u8>), Stop<Flagged>> {
        ct::wiped!(STEP, {
            if *account != self.name.account {
                return Err(Stop::Stranger(self));
            }
            if !p.covers(&self.name.gid, &self.name.account, asked(request)) {
                return Err(Stop::Wait(self, wire::wait(request).to_vec()));
            }
            ended(respond_step(self, p, request))
        })
    }
    /// Expire on a request: erases the state, or gives it back to a stranger. On the word of the host it is dropped.
    pub fn expire(self, account: &Account) -> Option<Flagged> {
        if *account == self.name.account { None } else { Some(self) }
    }
}

#[cfg(feature = "trial-rows")]
pub mod plays;
#[cfg(feature = "trial-rows")]
pub mod units;
