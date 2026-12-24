//! The trusted dealer of keys: it deals a key of T pieces among T = N parties with one key for each pair of parties,
//! or takes the shares and rests of a key that another crate dealt, and runs the key check before it hands out a key.
use crate::centred::Installed;
use crate::draw::Draw;
use crate::fips::Public;
use crate::key;
use crate::key::Rest;
use crate::list;
use crate::list::Entry;
use crate::list::List;
use crate::nonce::Samplers;
use crate::params;
use crate::params::Format;
use crate::params::Row;
use crate::ring::Int;
use crate::ring::N;
use crate::session::Group;
use crate::session::Key;
use crate::session::equal_keys;
use crate::session::key_name;
use crate::session::own_apart;
use crate::session::pairs_apart;
use crate::steer;
use std::sync::Arc;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Variances of a piece of Glaze's key on ML-DSA-65 on the two parts, as fractions: rho^2 = (7.2^2, 1.475^2).
const PIECE_VARIANCES: [(i64, i64); 2] = [(5184, 100), (2_175_625, 1_000_000)];

/// The names of both formats, as Format::name gives them.
const NAMES: [[u8; 9]; 2] = [*b"ML-DSA-65", *b"ML-DSA-87"];

/// Forms a group in frames of its own that were just overwritten, so that its own unset bytes take nothing
/// old but registers that the wipe's frame saved. Arguments that are moved in whole keep theirs.
#[cfg(not(lean))]
macro_rules! cleared {
    ($value:expr) => {{
        ct::wiping::<{ 1 << 19 }, _>(|| ());
        ct::wiping::<{ 1 << 10 }, _>(|| $value)
    }};
}

/// The translation to Lean reads the value alone.
#[cfg(lean)]
macro_rules! cleared {
    ($value:expr) => {
        $value
    };
}

/// Why dealing failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Dealing {
    /// The crate or the call has no such row, or the key, members, u_0, list or tables do not fit it, or the argument's
    /// parameters are neither of its two sets.
    Unsupported,
    /// A rest failed the key check; deal again with another seed.
    Check(key::KeyCheck),
}

/// Deals a key of ML-DSA-65 among T = N parties, with the argument at the given parameters.
pub fn deal(
    t: usize,
    n: usize,
    proof: glaze_proof::Params,
    seed: &[u8; 32],
) -> Result<(Arc<Group>, Vec<Key>), Dealing> {
    if t != n {
        return Err(Dealing::Unsupported);
    }
    let row = params::row(t, n).ok_or(Dealing::Unsupported)?;
    deal_for(row, proof, seed)
}

/// Deals a key for a row of params with T = T' = N: one Gaussian piece of the row's widths for each party, whose share
/// and rest are that piece.
pub fn deal_for(
    row: Row,
    proof: glaze_proof::Params,
    seed: &[u8; 32],
) -> Result<(Arc<Group>, Vec<Key>), Dealing> {
    if !tabled(&row) {
        return Err(Dealing::Unsupported);
    }
    deal_on(row, proof, seed)
}

fn deal_on(row: Row, proof: glaze_proof::Params, seed: &[u8; 32]) -> Result<(Arc<Group>, Vec<Key>), Dealing> {
    ct::wiped!(1 << 18, {
        let (public, members) = deal_pieces(row, proof, seed)?;
        assemble_on(row, proof, public, None, members)
    })
}

/// The two calls for keys with no list on rows that params does not list, for tests.
#[cfg(feature = "testing")]
pub mod any {
    use super::*;

    /// As [super::deal_for].
    pub fn deal_for(
        row: Row,
        proof: glaze_proof::Params,
        seed: &[u8; 32],
    ) -> Result<(Arc<Group>, Vec<Key>), Dealing> {
        deal_on(row, proof, seed)
    }

    /// As [super::assemble].
    pub fn assemble(
        row: Row,
        proof: glaze_proof::Params,
        public: Public,
        centre: Option<Vec<Int>>,
        members: Vec<Member>,
    ) -> Result<(Arc<Group>, Vec<Key>), Dealing> {
        assemble_on(row, proof, public, centre, members)
    }
}

/// Deals a key with a list of rows among T = N parties. It gives the public key and, for each row of the list, the
/// entries of the parties.
pub fn deal_listed(
    list: &List,
    proof: glaze_proof::Params,
    seed: &[u8; 32],
) -> Result<(Public, Vec<Vec<Entry>>), Dealing> {
    ct::wiped!(1 << 19, {
        let class = list::row(list.rows()[0]).ok_or(Dealing::Unsupported)?;
        let (mut wide, mut short) = (Zeroizing::new([0u8; 64]), Zeroizing::new([0u8; 32]));
        list.seed(seed, &mut wide);
        short.copy_from_slice(&wide[..32]);
        let (public, members) = deal_pieces(class, proof, &short)?;
        let (mut all, mut failed) = (Vec::with_capacity(list.rows().len()), None);
        for i in 0..list.rows().len() {
            if failed.is_none() {
                match entries(list, list.rows()[i], &public, None, &members) {
                    Ok(made) => all.push(made),
                    Err(e) => failed = Some(e),
                }
            }
        }
        match failed {
            Some(e) => Err(e),
            None => Ok((public, all)),
        }
    })
}

/// The entries of a listed set and row, once the members have passed the tests of assemble and each rest has passed the
/// check in integers. A recentred key comes with its u_0. A dealer holds the entries back until all listed sets have
/// passed at all rows of their size. The call cannot see which member holds which share.
pub fn entries(
    list: &List,
    number: u8,
    public: &Public,
    centre: Option<&[Int]>,
    members: &[Member],
) -> Result<Vec<Entry>, Dealing> {
    ct::wiped!(1 << 18, {
        let row = list::row(number).ok_or(Dealing::Unsupported)?;
        let (d, name, set) = (params::derive(&row), key_name(public), ids(members));
        if !list.serves(&row, &set) || !key_fits(&row, public) || !centre_fits(&row, centre) {
            return Err(Dealing::Unsupported);
        }
        if !whole(&row, public, centre, &set, members) {
            return Err(Dealing::Unsupported);
        }
        entries_of(&row, &d, &name, &set, members)
    })
}

/// Whether the members of the set, at least one, fit the row, are paired, hold no zero rest beside a share, and hold
/// shares below 2^40 that add up.
fn whole(row: &Row, public: &Public, centre: Option<&[Int]>, set: &[usize], members: &[Member]) -> bool {
    let (all, mut fits) = (parties(row), true);
    for i in 0..members.len() {
        fits &= placed(row, set, i) & sized(row, &members[i]) & apart(row, &all, &members[i]);
    }
    if !fits || !paired(members) || any_long(members) || any_bare(members) {
        return false;
    }
    adds_up(public, centre, members, row.n == row.t)
}

/// The entries of all members, or the first failed check.
fn entries_of(
    row: &Row,
    derived: &params::Derived,
    name: &[u8; 64],
    set: &[usize],
    members: &[Member],
) -> Result<Vec<Entry>, Dealing> {
    let (mut out, mut failed) = (Vec::with_capacity(members.len()), None);
    for i in 0..members.len() {
        if failed.is_none() {
            match entry_of(row, derived, name, set, &members[i]) {
                Ok(entry) => out.push(entry),
                Err(e) => failed = Some(e),
            }
        }
    }
    match failed {
        Some(e) => Err(Dealing::Check(e)),
        None => Ok(out),
    }
}

/// Whether the member at place i is a party of the row that stands above the one before it.
fn placed(row: &Row, set: &[usize], i: usize) -> bool {
    set[i] < row.n && (i == 0 || set[i - 1] < set[i])
}

/// Whether share, rest and pair keys have the lengths of the row.
fn sized(row: &Row, m: &Member) -> bool {
    let polys = row.format.l() + row.format.k();
    m.share.len() == polys && m.rest.len() == polys && m.pairs.len() == row.n
}

/// Whether the scale is the row's, and the keys with all parties and the own key are not zero and differ.
fn apart(row: &Row, all: &[usize], m: &Member) -> bool {
    m.scale == list::scale(row) && pairs_apart(&m.pairs, all, m.id) && own_apart(&m.pairs, m.id)
}

/// Whether both ends of each pair hold one key, and two members hold no other key alike. The verdict is opened.
fn paired(members: &[Member]) -> bool {
    let mut weak = 0u8;
    for i in 0..members.len() {
        for j in 0..i {
            weak |= crossed(&members[i], &members[j]);
        }
    }
    ct::open(weak == 0)
}

/// 1 if the keys of a and b for their pair differ, or if any other key of a is one of b.
fn crossed(a: &Member, b: &Member) -> u8 {
    let mut weak = 0u8;
    for x in 0..a.pairs.len() {
        for y in 0..b.pairs.len() {
            let theirs = (x == b.id && y == a.id) as u8;
            weak |= equal_keys(&a.pairs[x], &b.pairs[y]) ^ theirs;
        }
    }
    weak
}

/// Whether a member holds a zero rest beside a share that is not zero. The verdict is opened.
fn any_bare(members: &[Member]) -> bool {
    let mut found = false;
    for i in 0..members.len() {
        found |= list::bare(&members[i].share, &members[i].rest);
    }
    ct::open(found)
}

/// The entry of a member whose rest passes the check.
fn entry_of(
    row: &Row,
    derived: &params::Derived,
    name: &[u8; 64],
    set: &[usize],
    m: &Member,
) -> Result<Entry, key::KeyCheck> {
    let rest = Rest { x: m.rest.clone(), scale: m.scale };
    let (kappa, _) = key::design(row, derived, &rest)?;
    Ok(list::entry(name, row.number, set, m, &kappa))
}

/// Whether a share has an entry that list::load refuses. The verdict is opened.
fn any_long(members: &[Member]) -> bool {
    let mut long = false;
    for i in 0..members.len() {
        long |= list::long(&members[i].share);
    }
    ct::open(long)
}

/// The group of a key at a listed row, which each party and the coordinator build. A centred row takes the tables that
/// were installed for this key and row, and a plain row takes none.
pub fn group_listed(
    number: u8,
    proof: glaze_proof::Params,
    public: Public,
    centre: Option<Vec<Int>>,
    installed: Option<Installed>,
) -> Result<Arc<Group>, Dealing> {
    let row = list::row(number).ok_or(Dealing::Unsupported)?;
    if !tables_fit(&row, &public, &installed) {
        return Err(Dealing::Unsupported);
    }
    cleared!(Ok(Arc::new(group(row, proof, public, centre, installed)?)))
}

/// Whether the tables name this row and key and read its t0, which tr does not cover, or the row is plain and has none.
fn tables_fit(row: &Row, public: &Public, installed: &Option<Installed>) -> bool {
    match installed {
        Some(i) => i.row == row.number && i.tr == public.tr && i.table.t0 == public.t0,
        None => !row.centred(),
    }
}

/// The group of a key with no list, which each party and the coordinator build. It refuses a row that is not one of
/// params.
pub fn group_plain(
    row: Row,
    proof: glaze_proof::Params,
    public: Public,
    centre: Option<Vec<Int>>,
) -> Result<Arc<Group>, Dealing> {
    if !tabled(&row) {
        return Err(Dealing::Unsupported);
    }
    cleared!(Ok(Arc::new(group(row, proof, public, centre, None)?)))
}

/// Whether params lists this row, number by number.
fn tabled(row: &Row) -> bool {
    match params::find(row.format, row.t, row.n, row.signers, row.widths, row.cell_bits) {
        Some(known) => alike(&known, row),
        None => false,
    }
}

/// Whether two rows agree in the numbers that params::find does not read.
fn alike(a: &Row, b: &Row) -> bool {
    [a.dev0, a.dev1, a.dev2, a.b, a.level, a.bar] == [b.dev0, b.dev1, b.dev2, b.b, b.level, b.bar]
        && [a.chain, a.per_block, a.number as usize] == [b.chain, b.per_block, b.number as usize]
}

/// Whether the sum of the shares, of one scale D, less D u_0 has the image D t mod q and, if same is set, the shares are
/// the rests. The verdict is opened.
fn adds_up(public: &Public, centre: Option<&[Int]>, members: &[Member], same: bool) -> bool {
    let (scale, mut apart) = (members[0].scale, 0);
    let mut sum = Zeroizing::new(vec![[0i64; N]; members[0].share.len()]);
    for m in 0..members.len() {
        add_times(&mut sum, 1, &members[m].share);
        if same {
            apart |= list::differences(&members[m].share, &members[m].rest);
        }
    }
    if let Some(u) = centre {
        add_times(&mut sum, -scale, u);
    }
    let (image, mut differ) = (Zeroizing::new(public.image(&sum)), 0);
    for r in 0..image.len() {
        for i in 0..N {
            let t = ((public.t1[r][i] as i64) << 13) + public.t0[r][i];
            differ |= image[r][i] ^ mldsa::ring::reduce_signed(scale * t);
        }
    }
    ct::open((differ == 0) & (apart == 0))
}

/// Adds a public multiple of x to the sum.
fn add_times(sum: &mut [Int], by: i64, x: &[Int]) {
    for j in 0..sum.len() {
        for i in 0..N {
            sum[j][i] = sum[j][i].wrapping_add(by.wrapping_mul(x[j][i]));
        }
    }
}

/// The numbers of all parties of the row.
fn parties(row: &Row) -> Vec<usize> {
    let mut all = Vec::new();
    for i in 0..row.n {
        all.push(i);
    }
    all
}

/// Whether u_0 is given just where the row's key is recentred, with entries below 2^36.
fn centre_fits(row: &Row, centre: Option<&[Int]>) -> bool {
    match centre {
        Some(u) => row.recentred() && u.len() == row.format.l() + row.format.k() && within(u, (1 << 36) - 1),
        None => !row.recentred(),
    }
}

/// Whether the key has the row's format, and a t0 of its rows with entries of at most 2^12.
fn key_fits(row: &Row, public: &Public) -> bool {
    let k = row.format.k();
    public.format == row.format && public.t1.len() >= k && public.t0.len() >= k && within(&public.t0, 1 << 12)
}

/// Whether no entry of a public vector passes the bound in size.
fn within(x: &[Int], bound: i64) -> bool {
    let mut within = true;
    for j in 0..x.len() {
        for i in 0..N {
            within &= -bound <= x[j][i] && x[j][i] <= bound;
        }
    }
    within
}

fn proved(proof: glaze_proof::Params) -> bool {
    proof.known()
}

fn ids(members: &[Member]) -> Vec<usize> {
    let mut set = Vec::with_capacity(members.len());
    for i in 0..members.len() {
        set.push(members[i].id);
    }
    set
}

/// The group, if the key's format and u_0 and the argument's parameters fit the row.
fn group(
    row: Row,
    proof: glaze_proof::Params,
    public: Public,
    centre: Option<Vec<Int>>,
    installed: Option<Installed>,
) -> Result<Group, Dealing> {
    let centred = match &centre {
        Some(u) => centre_fits(&row, Some(u)),
        None => centre_fits(&row, None),
    };
    if !centred || !proved(proof) || !key_fits(&row, &public) {
        return Err(Dealing::Unsupported);
    }
    let derived = params::derive(&row);
    let samplers = Samplers::new(&derived);
    let (steering, name) = match installed {
        Some(i) => (i.table, Some(i.name)),
        None => (steer::Table::new(&public, row.dev2, derived.cell), None),
    };
    Ok(Group { row, derived, public, steering, samplers, proof, per_block: row.per_block, centre, name })
}

fn deal_pieces(
    row: Row,
    proof: glaze_proof::Params,
    seed: &[u8; 32],
) -> Result<(Public, Vec<Member>), Dealing> {
    let (t, n) = (row.t, row.n);
    if t != n || row.signers != n || !proved(proof) {
        return Err(Dealing::Unsupported);
    }
    let (l, k) = (row.format.l(), row.format.k());
    let variances = piece_variances(&row);
    // The stream names the format, the row (T, N), the pieces' variances and the argument's hash width, so that one
    // seed dealt under two rows or forms gives unrelated keys.
    let mut form = match row.format {
        Format::MlDsa65 => NAMES[0].to_vec(),
        Format::MlDsa87 => NAMES[1].to_vec(),
    };
    let [one, two] = variances;
    let numbers = [t as i64, n as i64, proof.hash_bytes as i64, one.0, one.1, two.0, two.1];
    for i in 0..numbers.len() {
        form.extend_from_slice(&(numbers[i] as u64).to_le_bytes());
    }
    let mut d = Draw::new("glaze/deal", &[seed, &form]);
    // Each piece by Rime's sampler (common/gauss), a discrete Gaussian of the row's variances rho^2: (7.2^2, 1.475^2) for
    // Glaze's key on ML-DSA-65, (1.0, 0.663^2) for Rime-87's.
    let pieces = Samplers::with_variances(variances, l, k);
    let mut shares = Zeroizing::new(Vec::with_capacity(t));
    let mut sum = vec![[0i64; N]; l + k];
    for _ in 0..t {
        let p = pieces.draw(&mut d);
        add_times(&mut sum, 1, &p);
        shares.push(p);
    }
    let public = Public::of_key(row.format, ct::open(d.key()), &sum);
    sum.zeroize();
    let mut pairs = Zeroizing::new(vec![vec![[0u8; 32]; n]; n]);
    for i in 0..n {
        for j in i + 1..n {
            let pair = d.key();
            pairs[i][j] = pair;
            pairs[j][i] = pair;
        }
    }
    for i in 0..n {
        pairs[i][i] = d.key();
    }
    let mut members = Vec::with_capacity(t);
    for i in 0..t {
        let (share, rest) = (shares[i].clone(), shares[i].clone());
        members.push(Member { id: i, share, rest, scale: 1, pairs: pairs[i].clone() });
    }
    Ok((public, members))
}

/// The variances rho^2 of a row's pieces on the two parts, as fractions: those that the proof prints for Glaze's key on
/// ML-DSA-65, (7.2^2, 1.475^2) = (5184 / 100, 2175625 / 10^6), and w^2 / 10^6 for other widths w in thousandths.
pub fn piece_variances(row: &Row) -> [(i64, i64); 2] {
    if row.widths == params::WIDTHS_65 {
        return PIECE_VARIANCES;
    }
    [(row.widths[0] * row.widths[0], 1_000_000), (row.widths[1] * row.widths[1], 1_000_000)]
}

/// What a member of the signer set gets from a deal, before the key check. It is wiped when it is dropped.
pub struct Member {
    /// The party's number, from 0.
    pub id: usize,
    /// The share for the signer set, times the scale.
    pub share: Vec<Int>,
    /// The rest for the signer set, times the scale.
    pub rest: Vec<Int>,
    /// The scale.
    pub scale: i64,
    /// The pair keys, by party.
    pub pairs: Vec<[u8; 32]>,
}

impl Drop for Member {
    fn drop(&mut self) {
        self.share.zeroize();
        self.rest.zeroize();
        self.pairs.zeroize();
    }
}

/// A group and its signers' keys for a row of params, from the public part of a key and the members of one signer set.
/// Each rest goes through the key check; the public key must be in the row's format, the members as many as its signers,
/// and their shares must lie below 2^40, have a sum that less D u_0 has the image D t mod q and, at N = T, be the rests.
/// Members rise below N and have the row's lengths and scale, and a zero rest needs a zero share. No key is zero, both
/// ends of a pair hold one key, and no other keys of the members are equal.
/// A key with N > T is recentred from T = 13 on and comes with its u_0 (l + k polynomials), whose image the public key
/// already takes off; no other key has a u_0. The call checks this one set, so a dealer holds the keys back until the
/// rests of every listed set have passed.
pub fn assemble(
    row: Row,
    proof: glaze_proof::Params,
    public: Public,
    centre: Option<Vec<Int>>,
    members: Vec<Member>,
) -> Result<(Arc<Group>, Vec<Key>), Dealing> {
    if !tabled(&row) {
        return Err(Dealing::Unsupported);
    }
    assemble_on(row, proof, public, centre, members)
}

fn assemble_on(
    row: Row,
    proof: glaze_proof::Params,
    public: Public,
    centre: Option<Vec<Int>>,
    mut members: Vec<Member>,
) -> Result<(Arc<Group>, Vec<Key>), Dealing> {
    ct::wiped!(9 << 16, { cleared!(check_members(row, proof, public, centre, &mut members)) })
}

fn check_members(
    row: Row,
    proof: glaze_proof::Params,
    public: Public,
    centre: Option<Vec<Int>>,
    members: &mut [Member],
) -> Result<(Arc<Group>, Vec<Key>), Dealing> {
    // A listed row goes through entries and group_listed.
    if members.len() != row.signers || row.number != 0 || row.centred() {
        return Err(Dealing::Unsupported);
    }
    let group = group(row, proof, public, centre, None)?;
    let (derived, name, set) = (group.derived, key_name(&group.public), ids(members));
    let fits = match &group.centre {
        Some(u) => whole(&row, &group.public, Some(u), &set, members),
        None => whole(&row, &group.public, None, &set, members),
    };
    if !fits {
        return Err(Dealing::Unsupported);
    }
    let keys = keys_of(&row, &derived, &name, &set, members)?;
    Ok((Arc::new(group), keys))
}

/// The keys of all members, or the first failed check.
fn keys_of(
    row: &Row,
    derived: &params::Derived,
    name: &[u8; 64],
    set: &[usize],
    members: &mut [Member],
) -> Result<Vec<Key>, Dealing> {
    let (mut keys, mut failed) = (Vec::with_capacity(members.len()), None);
    for i in 0..members.len() {
        if failed.is_none() {
            match key_of(row, derived, name, set, &mut members[i]) {
                Ok(key) => keys.push(key),
                Err(e) => failed = Some(e),
            }
        }
    }
    match failed {
        Some(e) => Err(Dealing::Check(e)),
        None => Ok(keys),
    }
}

/// The key of a member whose rest passes the check. It takes the member's values.
fn key_of(
    row: &Row,
    derived: &params::Derived,
    name: &[u8; 64],
    set: &[usize],
    m: &mut Member,
) -> Result<Key, key::KeyCheck> {
    let rest = Rest { x: core::mem::take(&mut m.rest), scale: m.scale };
    let tested = key::test(row, derived, rest)?;
    let (share, pairs) = (core::mem::take(&mut m.share), core::mem::take(&mut m.pairs));
    Ok(Key { id: m.id, share, scale: m.scale, tested, pairs, set: set.to_vec(), group: *name, list: None })
}

#[cfg(test)]
mod row_tests {
    use super::*;

    #[test]
    fn the_names_are_those_of_the_formats() {
        assert_eq!([Format::MlDsa65.name().as_bytes(), Format::MlDsa87.name().as_bytes()], NAMES);
    }

    #[test]
    fn one_seed_under_two_rows_gives_unrelated_pieces() {
        // The deal's stream names the row, so party 0's s_1 at 8 of 8 and at 12 of 12 under one seed differ; a control
        // under one row and one seed gives the same s_1 twice.
        let p = glaze_proof::Params::level192();
        let (_, a) = deal(8, 8, p, &[5u8; 32]).expect("8 of 8");
        let (_, b) = deal(12, 12, p, &[5u8; 32]).expect("12 of 12");
        let (_, c) = deal(8, 8, p, &[5u8; 32]).expect("8 of 8 again");
        // Party 0's s_1, the first l polynomials of its share, is what a repeated seed would give away.
        let l = params::Format::MlDsa65.l();
        assert_ne!(a[0].share[..l], b[0].share[..l]);
        assert_eq!(a[0].share[..l], c[0].share[..l]);
    }
}
