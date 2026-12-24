//! Groups, keys, lists and the deal. A key has a list of rows and signer sets that is fixed before the deal, and each
//! rest passes the key check in integers at each listed row of its size.
use crate::form::Form;
use crate::grid;
use crate::install::Installed;
use crate::rows;
use crate::rows::Follows;
use crate::rows::Row;
use crate::wire::prime;
use core::ops::Deref;
use glaze::dealer::Member;
use glaze::dealer::piece_variances;
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::fixed;
use glaze::key;
use glaze::key::KeyCheck;
use glaze::key::Rest;
use glaze::list::mask;
use glaze::nonce::Samplers;
use glaze::params::Derived;
use glaze::ring::Int;
use glaze::ring::N;
use glaze::session::key_name;
use glaze::session::pairs_apart;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The steering name: the row's number, then a digest.
pub type Name = [u8; 65];

/// What all parties and the coordinator share about a key at one row. Only [group] makes it, on a row of the table.
/// Its parts can be read, and changed only under the feature lab.
pub struct Group(Box<GroupParts>);

/// A signer's key for one set and row. Only [load] and [checked] make one that serves a group, and both run the key
/// check. Its parts can be read, and changed only under the feature lab.
pub struct Key(KeyParts);

impl Deref for Group {
    type Target = GroupParts;

    fn deref(&self) -> &GroupParts {
        &self.0
    }
}

impl Deref for Key {
    type Target = KeyParts;

    fn deref(&self) -> &KeyParts {
        &self.0
    }
}

#[cfg(feature = "lab")]
impl core::ops::DerefMut for Group {
    fn deref_mut(&mut self) -> &mut GroupParts {
        &mut self.0
    }
}

#[cfg(feature = "lab")]
impl core::ops::DerefMut for Key {
    fn deref_mut(&mut self) -> &mut KeyParts {
        &mut self.0
    }
}

/// The parts of a group.
pub struct GroupParts {
    /// The row.
    pub row: Row,
    /// Its numbers.
    pub follows: Follows,
    /// The public key, with t0.
    pub public: Public,
    /// The digest of the public key.
    pub digest: [u8; 64],
    /// The tables of steering.
    pub steering: crate::steer::Table,
    /// The steering name.
    pub name: Name,
    /// The samplers of the nonce.
    pub samplers: Samplers,
    /// u_0 of a recentred key, or the centre of a key on the grid. The box makes the empty value one word of zeros.
    pub centre: Option<Box<Vec<Int>>>,
}

/// The parts of a key. They are wiped when they are dropped.
pub struct KeyParts {
    /// The party's number, from 0.
    pub id: usize,
    /// The share, times the scale, as a centred residue modulo the prime of the responses.
    pub share: Vec<Int>,
    /// The scale.
    pub scale: i64,
    /// What the key check gave, with the inverse ready for the widened centre.
    pub tested: Box<key::Tested>,
    /// The number of the row that tested the rest.
    pub row: u8,
    /// The form that the key's list names.
    pub form: Form,
    /// The pair keys, by party. The own entry is the party's lasting secret, which each call hashes with its bytes.
    pub pairs: Vec<[u8; 32]>,
    /// The signer set.
    pub set: Vec<usize>,
    /// The digest of the public key.
    pub group: [u8; 64],
}

impl Drop for KeyParts {
    fn drop(&mut self) {
        self.share.zeroize();
        self.pairs.zeroize();
    }
}

impl Key {
    /// kappa_0..kappa_127.
    pub fn kappa(&self) -> [i32; 128] {
        ct::wiped!(1 << 11, {
            let mut out = [0i32; 128];
            for t in 0..128 {
                out[t] = self.tested.kappa[t] as i32;
            }
            out
        })
    }

    /// A key that holds nothing and serves no group, to fill the place of a key that moved.
    pub fn empty(id: usize) -> Key {
        let (rest, none) = (Rest { x: Vec::new(), scale: 1 }, (0, 1));
        let (kappa, inverse, phi, variances) = ([0; N], [0; N], [0; N], [none; 2]);
        let tested =
            key::Tested { rest, kappa, inverse, phi, variances, wide: none, row: 0, bound: none, l: 0 };
        let (share, pairs, set, tested) = (Vec::new(), Vec::new(), Vec::new(), Box::new(tested));
        Key(KeyParts { id, share, scale: 1, tested, row: 0, form: Form::PLAIN, pairs, set, group: [0; 64] })
    }

    /// The bytes of a call: its fresh bytes, hashed with the own key, the key's name, the party, the step and the
    /// request.
    pub fn hedge(&self, step: u8, request: &[u8], fresh: &[u8]) -> [u8; 64] {
        ct::wiped!(1 << 13, {
            let (party, mut out) = ((self.id as u16).to_le_bytes(), [0u8; 64]);
            let parts: [&[u8]; 6] = [&self.pairs[self.id], &self.group, &party, &[step], request, fresh];
            Draw::new("glaze-joined/hedge", &parts).fill(&mut out);
            out
        })
    }

    /// Whether the key belongs to this group and was tested at its row.
    pub fn serves(&self, group: &Group) -> bool {
        let (row, numbers) = (group.row.core, group.follows.numbers);
        let tested = self.row == row.number && self.tested.bound == (numbers.m0, numbers.b);
        let sized = self.set.len() == row.signers && self.pairs.len() == row.n;
        let sized = sized && self.scale == rows::scale(&group.row);
        self.group == group.digest && self.form == group.row.form && tested && sized
    }
}

/// Whether the fresh bytes of a call are all zero, as a source that failed may leave them. The verdict is opened.
pub fn blank(fresh: &[u8]) -> bool {
    let mut any = 0u8;
    for i in 0..fresh.len() {
        any |= fresh[i];
    }
    ct::open(core::hint::black_box(any) == 0)
}

/// The rows at which a key may sign and the signer sets that it serves, named before the deal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct List {
    form: Form,
    rows: Vec<u8>,
    sets: Vec<u32>,
}

impl List {
    /// The list, if its rows rise and are of one class (format, widths, T, N and h) and its sets rise and have listed
    /// sizes. A set has bit i for party i, and no sets at all stand for all sets of the listed sizes.
    pub fn new(rows: &[u8], sets: &[u32]) -> Option<List> {
        List::formed(Form::PLAIN, rows, sets)
    }

    /// The same in a form of the specification, which all rows of the list take.
    pub fn formed(form: Form, rows: &[u8], sets: &[u32]) -> Option<List> {
        if rows.is_empty() {
            return None;
        }
        let (class, h) = (rows::formed(rows[0], form)?.core, rows::row(rows[0])?.groups[0]);
        let (mut ok, mut sizes) = (rows.len() < 256 && class.n < 32, 0u64);
        for i in 0..rows.len() {
            let r = rows::formed(rows[i], form)?.core;
            ok &= i == 0 || rows[i - 1] < rows[i];
            ok &= r.format == class.format && r.widths == class.widths && r.t == class.t && r.n == class.n;
            ok &= rows::row(rows[i])?.groups[0] == h;
            sizes |= 1 << r.signers;
        }
        for i in 0..sets.len() {
            ok &= i == 0 || sets[i - 1] < sets[i];
            ok &= sets[i] >> (class.n % 32) == 0 && sizes >> sets[i].count_ones() & 1 == 1;
        }
        if ok { Some(List { form, rows: rows.to_vec(), sets: sets.to_vec() }) } else { None }
    }

    /// The form of the key.
    pub fn form(&self) -> Form {
        self.form
    }

    /// The row of this number in the form of the list, if the list names it.
    pub fn row(&self, number: u8) -> Option<Row> {
        if self.rows.contains(&number) { rows::formed(number, self.form) } else { None }
    }

    /// The numbers of the rows.
    pub fn rows(&self) -> &[u8] {
        &self.rows
    }

    /// The listed sets; none stand for all sets of the listed sizes.
    pub fn sets(&self) -> &[u32] {
        &self.sets
    }

    /// Whether the list names this row and this set, which has the row's size.
    pub fn serves(&self, row: &Row, set: &[usize]) -> bool {
        let listed = self.sets.is_empty() || self.sets.contains(&mask(set));
        let named = self.rows.contains(&row.core.number) && row.form == self.form;
        named && set.len() == row.core.signers && listed
    }

    /// Writes the seed of the deal, from fresh bytes, the records of the rows and the sets.
    pub fn seed(&self, fresh: &[u8; 32], out: &mut [u8; 64]) {
        ct::wiped!(1 << 13, { self.expand(fresh, out) })
    }

    fn expand(&self, fresh: &[u8; 32], out: &mut [u8; 64]) {
        let (mut records, mut sets) = (Vec::new(), Vec::new());
        for i in 0..self.rows.len() {
            if let Some(row) = self.row(self.rows[i]) {
                records.extend_from_slice(&rows::record(&row));
            }
        }
        for i in 0..self.sets.len() {
            sets.extend_from_slice(&self.sets[i].to_le_bytes());
        }
        Draw::new("glaze-joined/deal-list", &[fresh, &records, &sets]).fill(out);
    }
}

/// The version of an entry's form and of the tests at a load. A build that changes either, the key check too, raises
/// it. The digest holds it, so [load] refuses an entry of another version as damaged, and [checked] reads no version. A change of [thin] or of the check on the grid also raises the version constants of glaze-keygen.
pub const VERSION: u8 = 1;

/// What a party stores for one listed set and row, in secret and unchanged. Its secret fields are wiped at a drop.
pub struct Entry {
    /// The party's number.
    pub id: usize,
    /// The row's number.
    pub row: u8,
    /// The form for which the key was made. It comes from the store, or from a list that the store's test binds, and never from
    /// the list of the call alone.
    pub form: Form,
    /// The signer set, rising.
    pub set: Vec<usize>,
    /// The share, times the scale, as a centred residue modulo the prime of the responses.
    pub share: Vec<Int>,
    /// The rest, times the scale.
    pub rest: Vec<Int>,
    /// The scale of the row (rows::scale): D, or 64 D for a key on the grid.
    pub scale: i64,
    /// kappa_0..kappa_127.
    pub kappa: Box<[i32; N / 2]>,
    /// The pair keys, by party, with the own key at the own place. The digest covers those of the set alone.
    pub pairs: Vec<[u8; 32]>,
    /// The digest over these, the key's name and the version. It finds faults only, and it is as secret as the share.
    pub digest: Box<[u8; 64]>,
}

impl Drop for Entry {
    fn drop(&mut self) {
        self.share.zeroize();
        self.rest.zeroize();
        self.kappa.zeroize();
        self.pairs.zeroize();
        self.digest.zeroize();
    }
}

fn values(x: &[Int]) -> Zeroizing<Vec<u8>> {
    let mut out = Zeroizing::new(Vec::with_capacity(8 * N * x.len()));
    for j in 0..x.len() {
        for i in 0..N {
            out.extend_from_slice(&(x[j][i] as u64).to_le_bytes());
        }
    }
    out
}

/// The digest of an entry under the key named g, over the version and the row's record too. Each member of the set has a key.
fn digest(g: &[u8; 64], row: &Row, e: &Entry) -> [u8; 64] {
    let (share, rest) = (values(&e.share), values(&e.rest));
    let mut kappa = Zeroizing::new(Vec::with_capacity(4 * N / 2));
    for t in 0..N / 2 {
        kappa.extend_from_slice(&(e.kappa[t] as u32).to_le_bytes());
    }
    let mut pairs = Zeroizing::new(Vec::with_capacity(32 * e.set.len()));
    for i in 0..e.set.len() {
        pairs.extend_from_slice(&e.pairs[e.set[i]]);
    }
    let (set, scale) = (mask(&e.set).to_le_bytes(), (e.scale as u32).to_le_bytes());
    let (version, id, record, mut out) = ([VERSION], [e.id as u8], rows::record(row), [0u8; 64]);
    let parts: [&[u8]; 10] = [g, &version, &id, &record, &set, &scale, &share, &rest, &kappa, &pairs];
    Draw::new("glaze-joined/entry", &parts).fill(&mut out);
    out
}

/// Whether the keys of party id with its set are not zero and all differ, and its own key is not zero and differs from
/// its keys with all parties. The verdict is opened.
pub(crate) fn keys_apart(pairs: &[[u8; 32]], set: &[usize], id: usize) -> bool {
    let mut equal = 0u8;
    for j in 0..pairs.len() {
        let mut differ = (j == id) as u8;
        for b in 0..32 {
            differ |= pairs[j][b] ^ pairs[id][b];
        }
        equal |= (differ == 0) as u8;
    }
    ct::open(equal == 0) && pairs_apart(pairs, set, usize::MAX)
}

/// Whether the parts of a member have the lengths of the row, and its set rises, lies below N and holds it.
fn sized(row: &Row, set: &[usize], id: usize, lengths: [usize; 3], d: i64) -> bool {
    let polys = row.core.format.l() + row.core.format.k();
    let mut fits = set.contains(&id) && lengths == [polys, polys, row.core.n] && d == rows::scale(row);
    for i in 0..set.len() {
        fits &= set[i] < row.core.n && (i == 0 || set[i - 1] < set[i]);
    }
    fits
}

/// Why dealing failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Dealing {
    /// The list, the key, its members or its u_0 do not fit the row, or the bytes of a deal are all zero.
    Unsupported,
    /// A rest failed the key check; deal again with another seed.
    Check(KeyCheck),
}

/// Whether the public values x have count polynomials with entries from low to high.
fn within(x: &[Int], count: usize, low: i64, high: i64) -> bool {
    let mut ok = x.len() == count;
    for j in 0..x.len() {
        for i in 0..N {
            ok &= low <= x[j][i] && x[j][i] <= high;
        }
    }
    ok
}

/// Whether the key has the row's format, t1 and t0 have k polynomials, and t0 lies from -4,095 to 4,096.
pub(crate) fn key_fits(row: &Row, public: &Public) -> bool {
    let k = row.core.format.k();
    public.format == row.core.format && public.t1.len() == k && within(&public.t0, k, -4095, 4096)
}

/// Whether u_0, below 2^36 in size, is given just for a recentred row not on groups. A key on the grid
/// always has a centre, in steps of the grid, which is a fraction alone where the key is not recentred. Many of its values are odd.
fn centre_fits(row: &Row, centre: Option<&[Int]>) -> bool {
    let (polys, most) = (row.core.format.l() + row.core.format.k(), (1 << 36) - 1);
    match centre {
        Some(u) if grid::bits(row) > 0 && !grid::fine(u, row.core.format.l()) => false,
        Some(u) if grid::bits(row) > 0 && !row.core.recentred() => within(u, polys, 0, (1 << grid::BITS) - 1),
        None if grid::bits(row) > 0 => false,
        Some(u) => row.core.recentred() && row.groups[0] == 0 && within(u, polys, -most, most),
        None => !row.core.recentred() || row.groups[0] > 0,
    }
}

/// The same for a u_0 that the caller hands over.
fn given_fits(row: &Row, centre: &Option<Vec<Int>>) -> bool {
    match centre {
        Some(u) => centre_fits(row, Some(u)),
        None => centre_fits(row, None),
    }
}

/// The inverse of an odd number modulo 2^64, by Newton's steps.
fn inverse_odd(d: i64) -> i64 {
    let mut x = d;
    for _ in 0..5 {
        x = x.wrapping_mul(2i64.wrapping_sub(d.wrapping_mul(x)));
    }
    x
}

/// The sum of one entry of the shares, modulo 2^64.
fn summed(members: &[Member], j: usize, i: usize) -> i64 {
    let mut sum = 0i64;
    for m in 0..members.len() {
        sum = sum.wrapping_add(members[m].share[j][i]);
    }
    sum
}

/// An entry of u_0, or zero if there is none.
fn entry_of(centre: &[Int], j: usize, i: usize) -> i64 {
    if centre.is_empty() { 0 } else { centre[j][i] }
}

/// Whether the shares, of one scale D and below 2^40, add up over the integers to D (s + u_0) for a vector s with
/// entries below 2^13 whose image is t. On a grid of so many bits u_0 counts in its steps, and shares lie below 2^47.
/// The squared length of each part of s must reach the floor. The verdict is opened.
fn adds_up(public: &Public, centre: Option<&[Int]>, members: &[Member], bits: u32, floor: [i64; 2]) -> bool {
    ct::wiped!(1 << 17, {
        match centre {
            Some(u) => sums_to(public, u, members, bits, floor),
            None => sums_to(public, &[], members, bits, floor),
        }
    })
}

/// The same, where no polynomials stand for no u_0.
fn sums_to(public: &Public, centre: &[Int], members: &[Member], bits: u32, floor: [i64; 2]) -> bool {
    let (scale, mut off, mut squares) = (members[0].scale, 0u64, [0i64; 2]);
    let (twos, mut sum) =
        ((scale as u64).trailing_zeros(), Zeroizing::new(vec![[0i64; N]; members[0].share.len()]));
    let inverse = inverse_odd(scale >> twos);
    for j in 0..sum.len() {
        for i in 0..N {
            sum[j][i] =
                summed(members, j, i).wrapping_sub((scale >> bits).wrapping_mul(entry_of(centre, j, i)));
            // A short quotient modulo 2^64 is the quotient over the integers.
            off |= (sum[j][i] & ((1 << twos) - 1)) as u64;
            sum[j][i] = (sum[j][i] >> twos).wrapping_mul(inverse);
            off |= sum[j][i].wrapping_add(1 << 13) as u64 >> 14;
            let part = (j >= public.format.l()) as usize;
            squares[part] = squares[part].wrapping_add(sum[j][i].wrapping_mul(sum[j][i]));
        }
    }
    off |= (squares[0] < floor[0]) as u64 | (squares[1] < floor[1]) as u64;
    squares.zeroize();
    let image = Zeroizing::new(public.image(&sum));
    for r in 0..image.len() {
        for i in 0..N {
            let t = ((public.t1[r][i] as i64) << 13) + public.t0[r][i];
            off |= (image[r][i] ^ mldsa::ring::reduce_signed(t)) as u64;
        }
    }
    ct::open(off == 0)
}

/// Appends the keys that the members hold toward parties outside their set, and the places of these keys.
fn add_outside(members: &[Member], set: &[usize], all: &mut Vec<[u8; 32]>, places: &mut Vec<usize>) {
    for i in 0..members.len() {
        for j in 0..members[i].pairs.len() {
            if !set.contains(&j) {
                places.push(all.len());
                all.push(members[i].pairs[j]);
            }
        }
    }
}

/// Whether each pair of members holds one key, and these keys, the own keys and the keys toward the other parties
/// among n are not zero and all differ. The verdict is opened.
fn pairs_agree(members: &[Member], set: &[usize], n: usize) -> bool {
    let count = members.len() * n;
    let (mut all, mut places, mut differ) = (Zeroizing::new(Vec::with_capacity(count)), Vec::new(), 0u8);
    for i in 0..members.len() {
        for j in i..members.len() {
            places.push(all.len());
            all.push(members[i].pairs[members[j].id]);
            for b in 0..32 {
                differ |= members[i].pairs[members[j].id][b] ^ members[j].pairs[members[i].id][b];
            }
        }
    }
    add_outside(members, set, &mut all, &mut places);
    ct::open(differ == 0) && pairs_apart(&all, &places, usize::MAX)
}

/// The largest size of an entry of a stored share, which is a centred residue modulo the prime of the responses.
const STORED: i64 = (rows::RESPONSE_PRIME - 1) / 2;

/// The share as it is stored.
fn centred(share: &[Int]) -> Vec<Int> {
    let mut out = vec![[0i64; N]; share.len()];
    for j in 0..share.len() {
        for i in 0..N {
            let value = prime::reduce_signed(share[j][i] + STORED) as i64 - STORED;
            out[j][i] = value;
        }
    }
    out
}

/// Whether an entry of the share passes most in size, or at N = T the share is not the rest. The verdict is opened.
fn bad_share(row: &Row, share: &[Int], rest: &[Int], most: i64) -> bool {
    let mut over = 0i64;
    for j in 0..share.len() {
        for i in 0..N {
            over |= (share[j][i].wrapping_add(most) as u64 > 2 * most as u64) as i64;
            if row.core.n == row.core.t {
                over |= share[j][i] ^ rest[j][i];
            }
        }
    }
    ct::open(over != 0)
}

/// Whether the squared length of a part of the rest is under half of its mean. The rest has passed the key check, so
/// the squares add up to less than 2^54. The verdict is opened.
pub fn thin(row: &Row, rest: &Rest) -> bool {
    let (l, mut squares, mut under) = (row.core.format.l(), [0i64; 2], false);
    for j in 0..rest.x.len() {
        for i in 0..N {
            squares[(j >= l) as usize] += rest.x[j][i] * rest.x[j][i];
        }
    }
    for p in 0..2 {
        let (count, width) = ([l, row.core.format.k()][p] * N, row.core.widths[p] * rest.scale);
        let mean = count as i128 * (width * width) as i128 * rows::rest_variance(row) as i128 / 1_000_000_000;
        under |= squares[p] < (mean / 2) as i64;
    }
    squares.zeroize();
    ct::open(under)
}

/// Forms a value in frames that are overwritten before and after, so that its padding, which no drop wipes,
/// takes no old bytes but registers that the wipe's frame saved. A part that moves in whole brings its own padding along.
#[cfg(not(lean))]
macro_rules! cleared {
    ($value:block) => {{
        ct::wiping::<{ 1 << 18 }, _>(|| ());
        ct::wiping::<{ 1 << 18 }, _>(|| $value)
    }};
}

/// The translation to Lean reads the value alone.
#[cfg(lean)]
macro_rules! cleared {
    ($value:block) => {
        $value
    };
}

/// The entries of one listed set at one listed row, once the shares add up to the key, the keys of the pairs agree, all
/// keys of the members differ, and each rest has passed the check and is not too short. A recentred key comes with its
/// u_0 and must not be too short either. The call cannot see which member holds which rest or share. A dealer holds
/// the entries back until all listed sets have passed at all rows of their size.
pub fn entries(
    list: &List,
    number: u8,
    public: &Public,
    centre: Option<&[Int]>,
    members: &[Member],
) -> Result<Vec<Entry>, Dealing> {
    cleared!({ check_members(list, number, public, centre, members) })
}

fn check_members(
    list: &List,
    number: u8,
    public: &Public,
    centre: Option<&[Int]>,
    members: &[Member],
) -> Result<Vec<Entry>, Dealing> {
    let row = list.row(number).ok_or(Dealing::Unsupported)?;
    let mut set = Vec::with_capacity(members.len());
    for i in 0..members.len() {
        set.push(members[i].id);
    }
    let mut fits = list.serves(&row, &set) && key_fits(&row, public) && centre_fits(&row, centre);
    fits &= row.groups[0] == 0;
    let bits = grid::bits(&row);
    let most = if bits > 0 { (1 << 47) - 1 } else { (1 << 40) - 1 };
    for i in 0..members.len() {
        let m = &members[i];
        fits = fits && sized(&row, &set, m.id, [m.share.len(), m.rest.len(), m.pairs.len()], m.scale);
        fits = fits && !bad_share(&row, &m.share, &m.rest, most);
    }
    if !fits
        || !pairs_agree(members, &set, row.core.n)
        || !adds_up(public, centre, members, bits, grid::floor(&row))
    {
        return Err(Dealing::Unsupported);
    }
    let (check, name) = (rows::follows(&row).check, key_name(public));
    let mut out = Vec::with_capacity(members.len());
    for i in 0..members.len() {
        out.push(entry(&row, &check, &name, &set, &members[i])?);
    }
    Ok(out)
}

/// The entry of one member, if its rest passes the check and is not too short.
fn entry(row: &Row, check: &Derived, name: &[u8; 64], set: &[usize], m: &Member) -> Result<Entry, Dealing> {
    let mut e = Entry {
        id: m.id,
        row: row.core.number,
        form: row.form,
        set: set.to_vec(),
        share: centred(&m.share),
        rest: m.rest.clone(),
        scale: m.scale,
        kappa: Box::new([0; N / 2]),
        pairs: m.pairs.clone(),
        digest: Box::new([0; 64]),
    };
    completed(row, check, name, &mut e)?;
    Ok(e)
}

/// Checks the rest and writes kappa and the digest, in frames of its own, which the next entry finds overwritten.
fn completed(row: &Row, check: &Derived, name: &[u8; 64], e: &mut Entry) -> Result<(), Dealing> {
    ct::wiped!(1 << 17, {
        let rest = Rest { x: e.rest.clone(), scale: e.scale };
        let mut kappa = match verdict(row, check, &rest) {
            Ok(kappa) => kappa,
            Err(why) => return Err(Dealing::Check(why)),
        };
        for t in 0..N / 2 {
            e.kappa[t] = kappa[t] as i32;
        }
        kappa.zeroize();
        if thin(row, &rest) {
            return Err(Dealing::Unsupported);
        }
        *e.digest = digest(name, row, e);
        Ok(())
    })
}

/// One Gaussian piece for each of T = N parties, with the pair keys and the own keys.
fn pieces(row: &Row, seed: &[u8; 64]) -> (Public, Vec<Member>) {
    let (n, l, k) = (row.core.n, row.core.format.l(), row.core.format.k());
    let mut d = Draw::new("glaze-joined/deal", &[seed]);
    let sampler = Samplers::with_variances(piece_variances(&row.core), l, k);
    let mut shares = Zeroizing::new(Vec::with_capacity(n));
    let mut sum = Zeroizing::new(vec![[0i64; N]; l + k]);
    for _ in 0..n {
        let p = sampler.draw(&mut d);
        for j in 0..l + k {
            for i in 0..N {
                sum[j][i] += p[j][i];
            }
        }
        shares.push(p);
    }
    let public = Public::of_key(row.core.format, ct::open(d.key()), &sum);
    let mut pairs = Zeroizing::new(vec![vec![[0u8; 32]; n]; n]);
    for i in 0..n {
        for j in i..n {
            let pair = d.key();
            pairs[i][j] = pair;
            pairs[j][i] = pair;
        }
    }
    let mut members = Vec::with_capacity(n);
    for i in 0..n {
        let (share, rest) = (shares[i].clone(), shares[i].clone());
        members.push(Member { id: i, share, rest, scale: 1, pairs: pairs[i].clone() });
    }
    (public, members)
}

/// Deals a key among T = N parties. It gives the public key and, for each row of the list, the entries of the parties.
/// It refuses bytes that are all zero.
pub fn deal(list: &List, fresh: &[u8; 32]) -> Result<(Public, Vec<Vec<Entry>>), Dealing> {
    ct::wiped!(1 << 18, { if blank(fresh) { Err(Dealing::Unsupported) } else { dealt(list, fresh) } })
}

/// For tests alone: the deal on 32 zero bytes, which gives the keys of the vectors.
#[cfg(feature = "lab")]
pub fn deal_on_zeros(list: &List) -> Result<(Public, Vec<Vec<Entry>>), Dealing> {
    ct::wiped!(1 << 18, { dealt(list, &[0; 32]) })
}

fn dealt(list: &List, fresh: &[u8; 32]) -> Result<(Public, Vec<Vec<Entry>>), Dealing> {
    let class = list.row(list.rows[0]).ok_or(Dealing::Unsupported)?;
    if class.core.t != class.core.n {
        return Err(Dealing::Unsupported);
    }
    let mut seed = Zeroizing::new([0u8; 64]);
    list.seed(fresh, &mut seed);
    let (public, members) = pieces(&class, &seed);
    let mut all = Vec::with_capacity(list.rows.len());
    for i in 0..list.rows.len() {
        all.push(entries(list, list.rows[i], &public, None, &members)?);
    }
    Ok((public, all))
}

/// Why an entry does not load.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Load {
    /// The list names no such form, row or set, or the entry has other lengths or another scale than its row.
    /// A load also gives it for a row on groups.
    Unlisted,
    /// The share is no centred residue or at N = T is not the rest, a key of the set is zero or equals another of the set,
    /// the own key equals any pair key, the rest is too short, or the key check fails or gives another kappa. If a second
    /// run of [load] on a stored entry confirms it, the host writes a lasting stop. It writes none at a taking, and after
    /// [checked] the rule of the entry's store holds.
    Faulty,
    /// The digest fails: the entry was changed, or it is for another name, record or version. The party stops signing, and the host writes no stop to disk.
    /// Keys outside the set are not under the digest, so only the host's tag shows a change there.
    Damaged,
}

/// KeyCheck, or GridCheck for a key on the grid.
fn verdict(row: &Row, check: &Derived, rest: &Rest) -> Result<Int, KeyCheck> {
    if grid::bits(row) > 0 {
        return grid::check(check, rest);
    }
    let (kappa, mut gamma) = key::design(&row.core, check, rest)?;
    gamma.zeroize();
    Ok(kappa)
}

/// The key check alone: kappa_0..kappa_127 for a rest at a row. A rest that is too short fails with Length.
pub fn design(row: &Row, rest: &Rest) -> Result<[i32; N / 2], KeyCheck> {
    ct::wiped!(1 << 17, {
        let (kappa, mut out) = (Zeroizing::new(verdict(row, &rows::follows(row).check, rest)?), [0; N / 2]);
        if thin(row, rest) {
            return Err(KeyCheck::Length);
        }
        for t in 0..N / 2 {
            out[t] = kappa[t] as i32;
        }
        Ok(out)
    })
}

/// The key check on a rest at a row, and what a party keeps for it. A rest that is too short fails with Length.
pub fn tested(row: &Row, rest: Rest) -> Result<Box<key::Tested>, KeyCheck> {
    ct::wiped!(1 << 18, {
        let follows = rows::follows(row);
        let check = &follows.check;
        let mut tested = if grid::bits(row) > 0 {
            grid::test(&row.core, check, rest)?
        } else {
            key::test(&row.core, check, rest)?
        };
        if thin(row, &tested.rest) {
            return Err(KeyCheck::Length);
        }
        // The check read kappa / sqrt(1 + t), and the centre takes (1 + t) / kappa.
        for i in 0..N {
            tested.inverse[i] = fixed::mul_shift(tested.inverse[i], follows.root, 96);
        }
        Ok(tested)
    })
}

/// The key of a party for one set and row, from its entry under the key named g. It tests list and lengths,
/// then the digest, and then the rest of what [checked] tests.
pub fn load(g: &[u8; 64], list: &List, mut e: Entry) -> Result<Key, Load> {
    ct::wiped!(1 << 18, { open_entry(g, list, &mut e, true) })
}

/// The same for an entry whose store has a test of its own, as in key generation: the digest is not read. It tests list
/// and lengths, the sizes of share and rest and the keys, and runs the key check, which must give the entry's kappa. It
/// refuses a list of another form than the entry names.
pub fn checked(g: &[u8; 64], list: &List, mut e: Entry) -> Result<Key, Load> {
    ct::wiped!(1 << 18, { open_entry(g, list, &mut e, false) })
}

fn open_entry(g: &[u8; 64], list: &List, e: &mut Entry, sealed: bool) -> Result<Key, Load> {
    let row = list.row(e.row).ok_or(Load::Unlisted)?;
    let lengths = [e.share.len(), e.rest.len(), e.pairs.len()];
    if e.form != row.form
        || (sealed && row.groups[0] > 0)
        || !list.serves(&row, &e.set)
        || !sized(&row, &e.set, e.id, lengths, e.scale)
    {
        return Err(Load::Unlisted);
    }
    let (made, mut differ) = (digest(g, &row, e), 0u8);
    for i in 0..64 {
        differ |= made[i] ^ e.digest[i];
    }
    if sealed && ct::open(differ != 0) {
        return Err(Load::Damaged);
    }
    if bad_share(&row, &e.share, &e.rest, STORED) || !keys_apart(&e.pairs, &e.set, e.id) {
        return Err(Load::Faulty);
    }
    let rest = Rest { x: core::mem::take(&mut e.rest), scale: e.scale };
    let tested = tested(&row, rest).map_err(|_| Load::Faulty)?;
    let mut other = 0i64;
    for t in 0..N / 2 {
        other |= tested.kappa[t] ^ e.kappa[t] as i64;
    }
    if ct::open(other != 0) {
        return Err(Load::Faulty);
    }
    let (share, pairs, set) = (core::mem::take(&mut e.share), core::mem::take(&mut e.pairs), e.set.clone());
    let (id, scale, form) = (e.id, e.scale, row.form);
    Ok(Key(KeyParts { id, share, scale, tested, row: e.row, form, pairs, set, group: *g }))
}

/// The same value behind one word.
#[allow(clippy::box_collection)]
fn boxed(centre: Option<Vec<Int>>) -> Option<Box<Vec<Int>>> {
    match centre {
        Some(u) => Some(Box::new(u)),
        None => None,
    }
}

/// The group of a key at the row for which the tables were installed, which each party and the coordinator build.
pub fn group(public: Public, centre: Option<Vec<Int>>, installed: Installed) -> Result<Group, Dealing> {
    cleared!({
        let row = rows::formed(installed.name[0], installed.form).ok_or(Dealing::Unsupported)?;
        if installed.tr != public.tr
            || installed.t0 != public.t0
            || !key_fits(&row, &public)
            || !given_fits(&row, &centre)
        {
            return Err(Dealing::Unsupported);
        }
        let follows = rows::follows(&row);
        let (digest, samplers) = (key_name(&public), Samplers::new(&follows.score));
        let (steering, name, centre) = (installed.table, installed.name, boxed(centre));
        // A move of the whole value would copy its padding too.
        let Public { format, rho, a, t1, t0, pk, tr } = public;
        let public = Public { format, rho, a, t1, t0, pk, tr };
        Ok(Group(Box::new(GroupParts { row, follows, public, digest, steering, name, samplers, centre })))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A faulty dealer makes a true digest over a share that is not the rest, equal keys, another kappa or a rest that fails.
    #[test]
    fn load_tests_more_than_the_digest() {
        let (list, row) = (List::new(&[207], &[]).unwrap(), rows::row(207).unwrap());
        let load = |change: &dyn Fn(&mut Entry)| {
            let (public, mut all) = (0..8).find_map(|s| deal(&list, &[s; 32]).ok()).unwrap();
            let (g, mut e) = (key_name(&public), all[0].swap_remove(2));
            change(&mut e);
            *e.digest = digest(&g, &row, &e);
            load(&g, &list, e).err()
        };
        assert_eq!(load(&|_| {}), None);
        assert_eq!(load(&|e| e.share[14][255] += 1), Some(Load::Faulty));
        assert_eq!(load(&|e| e.pairs[2] = e.pairs[4]), Some(Load::Faulty));
        assert_eq!(load(&|e| e.pairs[2] = [0; 32]), Some(Load::Faulty));
        assert_eq!(load(&|e| e.kappa[0] += 1), Some(Load::Faulty));
        assert_eq!(load(&|e| e.kappa[127] -= 1), Some(Load::Faulty));
        assert_eq!(load(&|e| (e.share[9], e.rest[9]) = ([9; N], [9; N])), Some(Load::Faulty));
        let long = Rest { x: [vec![[1; N]; 9], vec![[9; N]; 6]].concat(), scale: 1 };
        assert!(tested(&row, long).err() == Some(KeyCheck::Upper));
    }

    #[test]
    fn sizes_of_shares_and_rests_and_exact_quotients() {
        let row = rows::row(201).unwrap();
        let long = |x: i64| bad_share(&row, &[[x; N]], &[[0; N]], STORED);
        assert!(!long(STORED) && !long(-STORED) && long(STORED + 1) && long(-STORED - 1) && long(i64::MIN));
        for x in [0, -1, STORED, STORED + 1, -STORED, -STORED - 1, (1 << 40) - 1, 1 - (1 << 40)] {
            let y = centred(&[[x; N]])[0][9];
            assert!(y.abs() <= STORED && (x - y) % rows::RESPONSE_PRIME == 0);
        }
        // At the scale 12 the mean squares are 144 * 1.856 = 267.3 and 267.3 * 0.663^2 = 117.5.
        let rest = |a: i64, b: i64| Rest { x: [vec![[a; N]; 7], vec![[b; N]; 8]].concat(), scale: 12 };
        assert!(!thin(&row, &rest(12, 8)) && thin(&row, &rest(11, 99)) && thin(&row, &rest(99, 7)));
        for d in [1, 3, 105, 315] {
            assert_eq!(inverse_odd(d).wrapping_mul(d), 1);
        }
        assert!(Key::empty(3).id == 3 && Key::empty(3).kappa() == [0; 128]);
    }

    #[test]
    fn the_digest_and_the_seed_read_the_record_and_own_keys_differ() {
        let (list, row) = (List::new(&[207], &[]).unwrap(), rows::row(207).unwrap());
        let (public, all) = (0..8).find_map(|s| deal(&list, &[s; 32]).ok()).unwrap();
        let (g, e) = (key_name(&public), &all[0][0]);
        assert!(digest(&g, &row, e) == *e.digest && digest(&g, &Row { m1: 1, ..row }, e) != *e.digest);
        let (mut seed, mut want) = ([0; 64], [0; 64]);
        list.seed(&[3; 32], &mut seed);
        Draw::new("glaze-joined/deal-list", &[&[3; 32], &rows::record(&row), &[]]).fill(&mut want);
        assert!(seed == want);
        // Own keys differ from party to party, and pair keys agree at both ends.
        assert!(all[0][0].pairs[0] != all[0][1].pairs[1] && all[0][0].pairs[1] == all[0][1].pairs[0]);
    }
}
