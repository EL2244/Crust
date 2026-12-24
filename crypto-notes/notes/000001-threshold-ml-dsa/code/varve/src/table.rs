//! The public table and all that reads it: the field of a vote, its check, and the opening of a row.
use crate::count;
use crate::ext::{self, Secret};
use crate::field::{self, hankel};
use crate::hash;
use crate::setup::{COIN, Identity, Setup, WIDTH, others, place, set_bytes, set_of};
pub use crate::wire::KEY;
use crate::wire::{CAPSULE, DIGEST, Digest, digest_at, key_at, same};
use zeroize::{Zeroize, Zeroizing};

const HEAD: usize = 3 * DIGEST + 32 + COIN / 2 * 3;

/// The short key at the address (run, u, j, h): under j's secret if h = 0, else under the key of h's capsule to j.
pub fn short_key(run: &Digest, u: usize, j: u16, h: u16, secret: &[u8; KEY]) -> [u8; KEY] {
    hash::key(run, u as u32, j as u8, h as u8, secret)
}

/// The pad of m values and then the mask that a short key gives at its address.
pub fn pair(run: &Digest, u: usize, j: u16, h: u16, m: usize, key: &[u8; KEY]) -> Vec<u16> {
    hash::pad(run, u as u32, j as u8, h as u8, key, m + WIDTH)
}

/// The tag of a pad and a mask under the coin: mask + Hankel(coin) pad.
pub fn tag(coin: &[u16], pad: &[u16], mask: &[u16]) -> [u16; WIDTH] {
    let mut out = hankel::<WIDTH>(coin, pad);
    field::add_assign(&mut out, mask);
    out
}

/// The pads and masks of all rows at (j, h), laid out as the plan says.
pub fn pairs(setup: &Setup, run: &Digest, j: u16, h: u16, secret: &[u8; KEY]) -> Zeroizing<Vec<u16>> {
    let mut out = Zeroizing::new(vec![0; setup.plan.pairs_len()]);
    for u in 1..setup.plan.rows() + 1 {
        let (m, pad, mask) = (setup.plan.pad_len(u), setup.plan.pad_at(u), setup.plan.mask_at(u));
        let key = Zeroizing::new(short_key(run, u, j, h, secret));
        let both = Zeroizing::new(pair(run, u, j, h, m, &key));
        out[pad..pad + m].copy_from_slice(&both[..m]);
        out[mask..mask + WIDTH].copy_from_slice(&both[m..]);
    }
    out
}

/// The seed of a view, from the value at 0 of the polynomial of the row that it reads.
fn seed(run: &Digest, view: u64, value: &[u16]) -> [u8; 32] {
    hash::seed(run, view, &crate::open::packed(&value[..WIDTH]))
}

/// What a table says of all rows.
#[derive(Clone, PartialEq, Eq)]
pub struct Head {
    /// The session.
    pub sid: Digest,
    /// The run.
    pub run: Digest,
    /// The parties whose dealing counts. The first T are the base.
    pub dealers: Vec<u16>,
    /// The others.
    pub missing: Vec<u16>,
    /// The 2f + 1 helpers whose files count, or none if nobody is missing.
    pub helpers: Vec<u16>,
    /// The coin.
    pub coin: Vec<u16>,
    /// The digest of the capsules, by missing party and then by helper.
    pub capsules: Digest,
}

impl Head {
    /// Its bytes.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.sid.to_vec();
        out.extend_from_slice(&self.run);
        out.extend_from_slice(&set_bytes(&self.dealers));
        out.extend_from_slice(&set_bytes(&self.helpers));
        field::pack(&self.coin, &mut out);
        out.extend_from_slice(&self.capsules);
        out
    }

    /// The head of these bytes, if it is well formed and names this session.
    pub fn from_bytes(setup: &Setup, bytes: &[u8]) -> Option<Head> {
        if bytes.len() != HEAD || digest_at(bytes, 0) != setup.sid {
            return None;
        }
        let dealers = set_of(bytes, 2 * DIGEST, setup.n)?;
        let helpers = set_of(bytes, 2 * DIGEST + 16, setup.n)?;
        let missing = others(setup.n, &dealers);
        let wanted = if missing.is_empty() { 0 } else { 2 * setup.f + 1 };
        if dealers.len() < setup.t || helpers.len() != wanted {
            return None;
        }
        let coin = field::unpack(&bytes[2 * DIGEST + 32..HEAD - DIGEST], COIN)?;
        let (run, capsules) = (digest_at(bytes, DIGEST), digest_at(bytes, HEAD - DIGEST));
        Some(Head { sid: setup.sid, run, dealers, missing, helpers, coin, capsules })
    }

    /// A leaf starts with a tag for each dealer and an offset for each dealer outside the base. This is their
    /// number of values.
    pub fn own_len(&self, setup: &Setup, u: usize) -> usize {
        WIDTH * self.dealers.len() + setup.plan.pad_len(u) * (self.dealers.len() - setup.t)
    }

    /// Then it has an offset and a tag for each missing party and helper. This is the number of all values.
    pub fn leaf_len(&self, setup: &Setup, u: usize) -> usize {
        self.own_len(setup, u) + (setup.plan.pad_len(u) + WIDTH) * self.missing.len() * self.helpers.len()
    }
}

/// The point that a short key gives at the address (u, j, h), if it fits the entry (offset, tag). An empty
/// offset is zero.
pub fn gives(
    head: &Head,
    u: usize,
    j: u16,
    h: u16,
    m: usize,
    key: &[u8; KEY],
    offset: &[u16],
    entry: &[u16],
) -> Option<Vec<u16>> {
    let mut both = pair(&head.run, u, j, h, m, key);
    let found = tag(&head.coin, &both[..m], &both[m..]);
    if !ct::open(field::equal(&found, entry)) {
        let _wiped = Zeroizing::new(both);
        return None;
    }
    both[m..].zeroize();
    both.truncate(m);
    field::add_assign(&mut both[..offset.len()], offset);
    Some(both)
}

/// One row of a table: its number and its leaf, of the length that the head gives. It serves this head alone, and a
/// reader gets it only under a root.
/// ```
/// let _ = varve::Row::from_path;
/// ```
/// ```compile_fail
/// let _ = varve::Row::new;
/// ```
pub struct Row {
    /// The row.
    pub u: usize,
    values: Vec<u16>,
    head: Digest,
}

impl Row {
    /// The row with these values, if u and the length fit. It tests no root.
    pub(crate) fn new(setup: &Setup, head: &Head, u: usize, values: Vec<u16>) -> Option<Row> {
        let fits = u >= 1 && u <= setup.plan.rows() && values.len() == head.leaf_len(setup, u);
        if fits { Some(Row { u, values, head: head_id(head) }) } else { None }
    }

    /// The packed leaf.
    pub fn to_bytes(&self) -> Vec<u8> {
        crate::open::packed(&self.values)
    }

    fn digest(&self, run: &Digest) -> Digest {
        hash::leaf(run, self.u as u32, &self.to_bytes())
    }

    /// The row of a packed leaf, if its path leads to the root.
    pub fn from_path(
        setup: &Setup,
        root: &Digest,
        head: &Head,
        u: usize,
        leaf: &[u8],
        path: &[Digest],
    ) -> Option<Row> {
        if u < 1 || u > setup.plan.rows() || head.sid != setup.sid {
            return None;
        }
        let row = Row::new(setup, head, u, field::unpack(leaf, head.leaf_len(setup, u))?)?;
        let top = crate::tree::climb(setup.plan.rows(), u - 1, row.digest(&head.run), path)?;
        if table_root(head, &top) == *root { Some(row) } else { None }
    }

    /// The point that the dealer at this place gives with its own key.
    fn own(&self, setup: &Setup, head: &Head, at: usize, key: &[u8; KEY]) -> Option<Vec<u16>> {
        let m = setup.plan.pad_len(self.u);
        let (mut from, mut to) = (0, 0);
        if at >= setup.t {
            from = WIDTH * head.dealers.len() + m * (at - setup.t);
            to = from + m;
        }
        let entry = &self.values[WIDTH * at..WIDTH * (at + 1)];
        gives(head, self.u, head.dealers[at], 0, m, key, &self.values[from..to], entry)
    }

    /// The point that a helper's key gives for a missing party, both named by their places.
    fn helped(
        &self,
        setup: &Setup,
        head: &Head,
        at: usize,
        helper: usize,
        key: &[u8; KEY],
    ) -> Option<Vec<u16>> {
        let m = setup.plan.pad_len(self.u);
        let from = head.own_len(setup, self.u) + (m + WIDTH) * (at * head.helpers.len() + helper);
        let (offset, entry) = (&self.values[from..from + m], &self.values[from + m..from + m + WIDTH]);
        gives(head, self.u, head.missing[at], head.helpers[helper], m, key, offset, entry)
    }

    /// The points that the keys of a field give, one for each named helper, if all are listed and fit. They are
    /// wiped, since a party checks its own field before the field leaves.
    fn all_helped(
        &self,
        setup: &Setup,
        head: &Head,
        at: usize,
        named: &[u16],
        field: &[u8],
    ) -> Option<Zeroizing<Vec<Vec<u16>>>> {
        let mut rows = Zeroizing::new(Vec::new());
        for k in 0..named.len() {
            let helper = place(&head.helpers, named[k])?;
            let point = self.helped(setup, head, at, helper, &key_at(field, 16 + KEY * k))?;
            rows.push(point);
        }
        Some(rows)
    }

    /// Whether the head is the row's own, under this setup, and the view reads this row.
    fn serves(&self, setup: &Setup, head: &Head, view: u64) -> bool {
        if !same(&head.sid, &setup.sid) || !same(&head_id(head), &self.head) {
            return false;
        }
        match setup.plan.row(view) {
            Some(u) => u == self.u,
            None => false,
        }
    }

    /// The point P(j) that a field on a view shows, if the view reads this row and the field passes. It wipes all else
    /// that the keys give, so a party may check a field that has not left.
    pub fn check(&self, setup: &Setup, head: &Head, view: u64, j: u16, field: &[u8]) -> Option<Vec<u16>> {
        ct::wiped!(16384, {
            if !self.serves(setup, head, view) {
                return None;
            }
            self.point(setup, head, j, field)
        })
    }

    /// The same under a head that was hashed before.
    pub fn check_hashed(
        &self,
        setup: &Setup,
        hashed: &HashedHead,
        view: u64,
        j: u16,
        field: &[u8],
    ) -> Option<Vec<u16>> {
        ct::wiped!(16384, {
            if !same(&hashed.head.sid, &setup.sid) || !same(&hashed.id, &self.head) {
                return None;
            }
            if setup.plan.row(view) == Some(self.u) {
                self.point(setup, &hashed.head, j, field)
            } else {
                None
            }
        })
    }

    /// A dealer's field is its short key. A missing party's is a set of f + 1 helpers and their keys.
    fn point(&self, setup: &Setup, head: &Head, j: u16, field: &[u8]) -> Option<Vec<u16>> {
        if let Some(at) = place(&head.dealers, j) {
            if field.len() != KEY {
                return None;
            }
            return self.own(setup, head, at, &key_at(field, 0));
        }
        let at = place(&head.missing, j)?;
        if field.len() != 16 + KEY * (setup.f + 1) {
            return None;
        }
        let named = set_of(field, 0, setup.n)?;
        if named.len() != setup.f + 1 {
            return None;
        }
        let rows = self.all_helped(setup, head, at, &named, field)?;
        Some(field::through(&named, &rows, setup.plan.pad_len(self.u), 0))
    }

    /// The points that the fields of voters in rising order show, if all pass.
    fn check_all(
        &self,
        setup: &Setup,
        head: &Head,
        voters: &[u16],
        fields: &[Vec<u8>],
    ) -> Option<Vec<Vec<u16>>> {
        let mut rows = Vec::new();
        for k in 0..voters.len() {
            if k > 0 && voters[k - 1] >= voters[k] {
                return None;
            }
            rows.push(self.point(setup, head, voters[k], &fields[k])?);
        }
        Some(rows)
    }

    /// P(0), if the view reads this row and the fields of exactly T parties in rising order pass.
    pub fn open(
        &self,
        setup: &Setup,
        head: &Head,
        view: u64,
        voters: &[u16],
        fields: &[Vec<u8>],
    ) -> Option<Vec<u16>> {
        if !self.serves(setup, head, view) || voters.len() != setup.t || fields.len() != setup.t {
            return None;
        }
        let rows = self.check_all(setup, head, voters, fields)?;
        Some(field::through(voters, &rows, setup.plan.pad_len(self.u), 0))
    }

    /// The seed of a view and P(0), on the same terms.
    pub fn open_seed(
        &self,
        setup: &Setup,
        head: &Head,
        view: u64,
        voters: &[u16],
        fields: &[Vec<u8>],
    ) -> Option<([u8; 32], Vec<u16>)> {
        let value = self.open(setup, head, view, voters, fields)?;
        Some((seed(&head.run, view, &value), value))
    }
}

fn table_root(head: &Head, top: &Digest) -> Digest {
    hash::root(&head.to_bytes(), top)
}

/// A digest of the head alone, which is never sent.
fn head_id(head: &Head) -> Digest {
    table_root(head, &[0; DIGEST])
}

/// A head with its digest, for a reader that checks many fields.
pub struct HashedHead {
    head: Head,
    id: Digest,
}

impl HashedHead {
    /// Hashes the head once.
    pub fn new(head: Head) -> HashedHead {
        let id = head_id(&head);
        HashedHead { head, id }
    }
}

/// The digest of the capsules.
pub fn capsules_digest(capsules: &[u8]) -> Digest {
    hash::capsules(capsules)
}

/// The rows in the packed leaves from the place from on, with the place after them.
fn rows_of(setup: &Setup, head: &Head, bytes: &[u8], from: usize) -> Option<(Vec<Row>, usize)> {
    let (mut rows, mut at, id) = (Vec::new(), from, head_id(head));
    for u in 1..setup.plan.rows() + 1 {
        let len = head.leaf_len(setup, u);
        let next = at + field::packed_len(len);
        if bytes.len() < next {
            return None;
        }
        rows.push(Row { u, values: field::unpack(&bytes[at..next], len)?, head: id });
        at = next;
    }
    Some((rows, at))
}

/// A whole table.
pub struct Table {
    /// The head.
    pub head: Head,
    /// The capsules.
    pub capsules: Vec<u8>,
    /// The rows, from 1.
    pub rows: Vec<Row>,
    tree: Vec<Digest>,
}

impl Table {
    pub(crate) fn new(head: Head, capsules: Vec<u8>, rows: Vec<Row>) -> Table {
        let mut leaves = Vec::with_capacity(rows.len());
        for i in 0..rows.len() {
            leaves.push(rows[i].digest(&head.run));
        }
        Table { head, capsules, rows, tree: crate::tree::build(&leaves) }
    }

    /// The place in rows of the row that a view reads.
    pub fn place_of(&self, setup: &Setup, view: u64) -> Option<usize> {
        let u = setup.plan.row(view)?;
        if u <= self.rows.len() { Some(u - 1) } else { None }
    }

    /// The digest that T parties sign.
    pub fn root(&self) -> Digest {
        table_root(&self.head, &self.tree[1])
    }

    /// The path of row u, from 1. It is empty if the table has no such row.
    pub fn path(&self, u: usize) -> Vec<Digest> {
        if u < 1 || u > self.rows.len() {
            return Vec::new();
        }
        crate::tree::path(&self.tree, u - 1)
    }

    /// The head, the capsules and the packed leaves.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.head.to_bytes();
        out.extend_from_slice(&self.capsules);
        for i in 0..self.rows.len() {
            field::pack(&self.rows[i].values, &mut out);
        }
        out
    }

    /// The table of these bytes, if it has this root.
    pub fn from_bytes(setup: &Setup, root: &Digest, bytes: &[u8]) -> Option<Table> {
        if bytes.len() < HEAD {
            return None;
        }
        let head = Head::from_bytes(setup, &bytes[..HEAD])?;
        let at = HEAD + CAPSULE * head.missing.len() * head.helpers.len();
        if bytes.len() < at || capsules_digest(&bytes[HEAD..at]) != head.capsules {
            return None;
        }
        let (rows, end) = rows_of(setup, &head, bytes, at)?;
        let table = Table::new(head, bytes[HEAD..at].to_vec(), rows);
        if end == bytes.len() && table.root() == *root { Some(table) } else { None }
    }
}

/// The keys of count capsules, from the capsule with the number first on.
fn capsule_keys(dk: &[u8], capsules: &[u8], first: usize, count: usize) -> Vec<Secret> {
    let mut keys = Vec::with_capacity(count);
    for h in first..first + count {
        match ext::decapsulate(dk, &capsules[CAPSULE * h..CAPSULE * (h + 1)]) {
            Some(key) => keys.push(key),
            None => keys.push(Zeroizing::new([0; KEY])),
        }
    }
    keys
}

/// A field filled with zeros to the one size 16 + 32 (f + 1), for votes that must have one size. The room is taken
/// first, so that no outgrown block keeps a key.
pub fn padded(setup: &Setup, field: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(16 + KEY * (setup.f + 1));
    out.extend_from_slice(field);
    while out.len() < 16 + KEY * (setup.f + 1) {
        out.push(0);
    }
    out
}

/// The field of party j in padded bytes, if they have that size and the filling is zero.
pub fn unpadded(setup: &Setup, head: &Head, j: u16, bytes: &[u8]) -> Option<Vec<u8>> {
    let len = if place(&head.dealers, j).is_some() { KEY } else { 16 + KEY * (setup.f + 1) };
    if bytes.len() < len || !same(&padded(setup, &bytes[..len]), bytes) {
        return None;
    }
    Some(bytes[..len].to_vec())
}

/// Whether a key gave a point, which is wiped.
fn gave(point: Option<Vec<u16>>) -> bool {
    match point {
        Some(point) => {
            let _wiped = Zeroizing::new(point);
            true
        }
        None => false,
    }
}

/// What a party needs to vote: its secret, or the keys of the capsules to it. Both lie on the heap. A party gets it
/// only after the test of place and run.
/// ```
/// let _ = varve::Voter::on;
/// ```
/// ```compile_fail
/// let _ = varve::Voter::new;
/// ```
pub struct Voter {
    j: u16,
    sid: Digest,
    run: Digest,
    secret: Box<Zeroizing<[u8; KEY]>>,
    keys: Vec<Secret>,
}

impl Voter {
    /// The voter of party j on a table with this head and these capsules, if the head's setup lists both keys of the
    /// party at j and the join list gives the head's run. Without the last test, T corrupt members of another
    /// committee could name the run of this one.
    pub fn on(
        setup: &Setup,
        me: &Identity,
        j: u16,
        head: &Head,
        capsules: &[u8],
        joins: &[u8],
    ) -> Option<Voter> {
        if !same(&head.sid, &setup.sid) || !setup.lists(me, j) {
            return None;
        }
        if count::names(&head.sid, &head.run, joins) { Voter::new(me, j, head, capsules) } else { None }
    }

    /// The same with no test of place or run.
    pub(crate) fn new(me: &Identity, j: u16, head: &Head, capsules: &[u8]) -> Option<Voter> {
        ct::wiped!(16384, {
            let count = head.helpers.len();
            let whole = capsules.len() == CAPSULE * head.missing.len() * count;
            if !whole || capsules_digest(capsules) != head.capsules {
                return None;
            }
            let mut keys = Vec::new();
            if let Some(at) = place(&head.missing, j) {
                keys = capsule_keys(&ext::kem_expanded(&me.kem_seed()), capsules, at * count, count);
            }
            Some(Voter { j, sid: head.sid, run: head.run, secret: Box::new(Zeroizing::new(*me.own)), keys })
        })
    }

    /// The field for a vote on a view, if it reads this row of the voter's own session and run. It shows the point
    /// P(j), so it leaves only in that vote.
    pub fn field(&self, setup: &Setup, head: &Head, row: &Row, view: u64) -> Option<Vec<u8>> {
        ct::wiped!(16384, {
            let own = same(&setup.sid, &self.sid) && same(&head.sid, &self.sid) && same(&head.run, &self.run);
            if !own || !row.serves(setup, head, view) {
                return None;
            }
            if place(&head.dealers, self.j).is_some() {
                return Some(ct::open(short_key(&head.run, row.u, self.j, 0, &self.secret)).to_vec());
            }
            let at = place(&head.missing, self.j)?;
            let (mut named, mut keys) = (Vec::new(), Vec::with_capacity(KEY * (setup.f + 1)));
            for h in 0..self.keys.len() {
                let key = short_key(&head.run, row.u, self.j, head.helpers[h], &self.keys[h]);
                if named.len() <= setup.f && gave(row.helped(setup, head, at, h, &key)) {
                    named.push(head.helpers[h]);
                    keys.extend_from_slice(&key);
                }
            }
            let keys = Zeroizing::new(keys);
            if named.len() != setup.f + 1 {
                return None;
            }
            let mut out = set_bytes(&named).to_vec();
            out.extend_from_slice(&keys);
            ct::open_slice(&out);
            Some(out)
        })
    }
}
