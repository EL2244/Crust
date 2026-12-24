//! Branches of a log for Varve, what cheaters compute, and the judges. A play that includes this file also includes the driver of
//! the crate's own tests as common.
#![allow(dead_code)]
use crate::common::{Draft, World, subsets};
use std::collections::{BTreeMap, BTreeSet};
use varve::deal::{Frame, Sharing};
use varve::ext::{self, VERIFYING};
use varve::field::{self, P, inverse, mul, sub};
use varve::hash::{self, Digest};
use varve::session::process_seed;
use varve::setup::{COIN, WIDTH};
use varve::source::Source;
use varve::{Head, Member, Setup, Step, Table, Voter, count, log, open, table, tree};

/// One post for each party, empty if there is none.
pub type Posts = Vec<Vec<u8>>;
pub type Seed = [u8; 32];
pub type Points = BTreeMap<u16, Vec<u16>>;

/// Processes that read the same branch of the log, but for what a play hides. A process that stops drops out.
pub struct Branch {
    pub members: Vec<(u16, Option<Member>)>,
    /// The posts by step, with the context of the first.
    pub sent: BTreeMap<u8, (Digest, Posts)>,
}

impl Branch {
    pub fn new(w: &World, parties: &[u16]) -> Branch {
        let new = |&j: &u16| (j, Member::at(&w.setup, w.of(j), j, &w.fresh[j as usize - 1]));
        Branch { members: parties.iter().map(new).collect(), sent: BTreeMap::new() }
    }

    /// Each process reads what is shown to its party, and posts.
    pub fn round(&mut self, w: &World, shown: impl Fn(u16) -> Posts) -> Posts {
        let mut out = vec![Vec::new(); w.setup.n];
        for (j, slot) in &mut self.members {
            let Some(m) = slot else { continue };
            match m.round(&w.setup, w.of(*j), &log::deliver(&shown(*j), *j)) {
                Ok(post) => {
                    let (step, context) = m.posted();
                    let blank = || (context, vec![Vec::new(); w.setup.n]);
                    self.sent.entry(step.unwrap() as u8).or_insert_with(blank).1[*j as usize - 1] =
                        post.clone();
                    out[*j as usize - 1] = post;
                }
                Err(_) => *slot = None,
            }
        }
        out
    }

    /// Moves the processes of these parties to another branch.
    pub fn split(&mut self, parties: &[u16]) -> Branch {
        let (moved, kept) = self.members.drain(..).partition(|m| parties.contains(&m.0));
        self.members = kept;
        Branch { members: moved, sent: self.sent.clone() }
    }

    pub fn live(&self) -> impl Iterator<Item = &Member> {
        self.members.iter().filter_map(|m| m.1.as_ref())
    }

    /// Runs on its own posts until the roots are signed or all have stopped.
    pub fn end(&mut self, w: &World, mut posts: Posts) -> Posts {
        while self.live().any(|m| m.table().is_none()) {
            posts = self.round(w, |_| posts.clone());
        }
        posts
    }

    pub fn posts(&self, step: Step) -> Option<&Posts> {
        self.sent.get(&(step as u8)).map(|s| &s.1)
    }

    /// A copy of the table that the members have built.
    pub fn table(&self, s: &Setup) -> Option<Table> {
        let built = self.live().next()?.table().as_ref()?;
        Table::from_bytes(s, &built.root(), &built.to_bytes())
    }

    /// Whether T parties signed its root. The call takes the table from the first live member.
    pub fn certified(&mut self, s: &Setup, shown: &Posts) -> bool {
        let first = self.members.iter_mut().find_map(|(j, m)| Some((*j, m.as_mut()?)));
        first.is_some_and(|(j, m)| m.finish(s, &log::deliver(shown, j)).is_ok())
    }
}

/// The posts of a, and those of b where a has none.
pub fn filled(a: &Posts, b: &Posts) -> Posts {
    a.iter().zip(b).map(|(x, y)| if x.is_empty() { y.clone() } else { x.clone() }).collect()
}

/// The posts without those of some parties.
pub fn less(posts: &Posts, out: &[u16]) -> Posts {
    (1..).zip(posts).map(|(j, post)| if out.contains(&j) { Vec::new() } else { post.clone() }).collect()
}

/// The join list that these joins give.
pub fn list(s: &Setup, joins: &Posts) -> Vec<u8> {
    varve::lab::joins(s, 1, &log::deliver(joins, 1)).unwrap()
}

/// The x with Hankel(g) x = y, for 21 values.
pub fn undo(g: &[u16], y: &[u16]) -> Option<Vec<u16>> {
    let mut rows: Vec<Vec<u16>> = (0..WIDTH).map(|i| [&g[i..i + WIDTH], &[y[i]]].concat()).collect();
    for c in 0..WIDTH {
        let at = (c..WIDTH).find(|&r| rows[r][c] != 0)?;
        rows.swap(c, at);
        let pivot: Vec<u16> = rows[c].iter().map(|&x| mul(x, inverse(rows[c][c]))).collect();
        for row in rows.iter_mut() {
            *row = row.iter().zip(&pivot).map(|(&x, &p)| sub(x, mul(row[c], p))).collect();
        }
        rows[c] = pivot;
    }
    Some(rows.iter().map(|row| row[WIDTH]).collect())
}

pub fn leaf(s: &Setup, table: &Table, u: usize) -> Vec<u16> {
    field::unpack(&table.rows[u - 1].to_bytes(), table.head.leaf_len(s, u)).unwrap()
}

/// The points of row u of a table on plain views, for each dealer whose mask also shows under a second coin. "other"
/// gives the check value of a dealer under this coin.
pub fn two_coins(
    s: &Setup,
    t: &Table,
    u: usize,
    coin: &[u16],
    other: impl Fn(u16) -> Option<Vec<u16>>,
) -> Points {
    let (values, dealers) = (leaf(s, t, u), &t.head.dealers);
    let mut gap = t.head.coin.clone();
    field::sub_assign(&mut gap, coin);
    let point = |(at, &j): (usize, &u16)| {
        let mut y = values[WIDTH * at..WIDTH * (at + 1)].to_vec();
        field::sub_assign(&mut y, &other(j)?);
        let mut pad = undo(&gap, &y)?;
        if at >= s.t {
            field::add_assign(&mut pad, &values[WIDTH * (dealers.len() + at - s.t)..]);
        }
        Some((j, pad))
    };
    dealers.iter().enumerate().filter_map(point).collect()
}

/// The check value of dealer j in row u of another table.
pub fn check_in(s: &Setup, t: &Table, u: usize, j: u16) -> Option<Vec<u16>> {
    let at = t.head.dealers.iter().position(|&d| d == j)?;
    Some(leaf(s, t, u)[WIDTH * at..WIDTH * (at + 1)].to_vec())
}

pub fn seed_of(t: &Table, view: u64, value: &[u16]) -> Seed {
    hash::seed(&t.head.run, view, &open::packed(&value[..WIDTH]))
}

/// The claim on a seed through the points at hand, T at most.
pub fn claim(s: &Setup, t: &Table, view: u64, points: &Points) -> Seed {
    let (at, rows): (Vec<_>, Vec<_>) = points.clone().into_iter().take(s.t).unzip();
    seed_of(t, view, &field::through(&at, &rows, WIDTH, 0))
}

/// The field in the vote of party j on a view, after its test of the join list.
pub fn field_of(w: &World, s: &Setup, t: &Table, joins: &[u8], j: u16, view: u64) -> Option<Vec<u8>> {
    let voter = Voter::on(s, w.of(j), j, &t.head, &t.capsules, joins)?;
    voter.field(s, &t.head, &t.rows[t.place_of(s, view)?], view)
}

/// The point that this vote shows to any reader of the table.
pub fn point_of(w: &World, t: &Table, joins: &[u8], j: u16, view: u64) -> Option<Vec<u16>> {
    let s = &w.setup;
    t.rows[t.place_of(s, view)?].check(s, &t.head, view, j, &field_of(w, s, t, joins, j, view)?)
}

/// The judge: the seeds that the sets of T passing votes open on a view.
pub fn seeds(w: &World, t: &Table, joins: &[u8], view: u64) -> BTreeSet<Seed> {
    let s = &w.setup;
    let open = |voters: Vec<u16>| {
        let fields: Option<Vec<_>> = voters.iter().map(|&j| field_of(w, s, t, joins, j, view)).collect();
        Some(t.rows[t.place_of(s, view)?].open_seed(s, &t.head, view, &voters, &fields?)?.0)
    };
    subsets(s.n, s.t).into_iter().filter_map(open).collect()
}

/// The judge: on how many views the claim from these points is a seed that votes open.
pub fn right(w: &World, t: &Table, joins: &[u8], points: impl Fn(usize) -> Points) -> usize {
    let hit = |&u: &usize| seeds(w, t, joins, u as u64).contains(&claim(&w.setup, t, u as u64, &points(u)));
    (1..=w.setup.plan.views).filter(hit).count()
}

/// The judge: the fewest votes of these honest parties, in their order, after which a claim on view 1 is right. A play
/// makes one claim for each form that the table can take, and the head shows which form it is.
pub fn votes_needed(
    w: &World,
    t: &Table,
    joins: &[u8],
    voters: &[u16],
    claims: impl Fn(&Points) -> Vec<Seed>,
) -> usize {
    let truth = seeds(w, t, joins, 1);
    let shown =
        |k: usize| voters[..k].iter().filter_map(|&j| Some((j, point_of(w, t, joins, j, 1)?))).collect();
    (0..=voters.len())
        .find(|&k| claims(&shown(k)).iter().any(|c| truth.contains(c)))
        .expect("votes open the view")
}

/// What anyone reads off the joins.
pub fn public(s: &Setup, joins: &Posts) -> Frame {
    let bytes = log::deliver(joins, 1);
    let posts = log::read(s.n, &s.keys, &s.sid, Step::Join as u8, 1, &bytes).unwrap();
    let mut frame = count::frame(s.n, &s.sid, VERIFYING, &posts, &bytes);
    frame.sharings.push(Sharing { degree: s.f, len: s.plan.pairs_len() + COIN, zero: false });
    frame
}

/// The points of row u that the lasting secrets of these parties give.
pub fn lasting(w: &World, held: &[u16], t: &Table, joins: &[u8], u: usize) -> Points {
    held.iter().filter_map(|&j| Some((j, point_of(w, t, joins, j, u as u64)?))).collect()
}

/// Parties whose processes a play runs outside the calls of the crate: corrupt ones, or a host on another build.
pub struct Corrupt<'a>(pub &'a World, pub Vec<u16>);

impl Corrupt<'_> {
    pub fn seed(&self, j: u16) -> Source {
        assert!(self.1.contains(&j), "party {j} is honest");
        process_seed(self.0.of(j), j, &self.0.fresh[j as usize - 1], &self.0.setup.sid)
    }

    pub fn seal(&self, draft: &Draft) -> Vec<u8> {
        assert!(self.1.contains(&draft.sender), "party {} is honest", draft.sender);
        draft.seal(self.0)
    }

    pub fn post(&self, sender: u16, step: Step, context: Digest, body: Vec<u8>, parts: Posts) -> Vec<u8> {
        self.seal(&Draft { sender, step: step as u8, context, body, parts })
    }

    /// The points of member j in the dealings of these dealers, its own among them.
    pub fn shares(&self, frame: &Frame, deals: &Posts, dealers: &[u16], j: u16) -> Option<Vec<Vec<u16>>> {
        let (s, seed) = (&self.0.setup, self.seed(j));
        let own = || {
            let (bound, secret) = (seed.under(&frame.run), self.0.seeds.get("secret", j as usize - 1, 0));
            let mut values = table::pairs(s, &frame.run, j, 0, &hash::own(&secret));
            values.extend_from_slice(&bound.values(4, 0, COIN));
            Some(frame.deal(j, &[values], &bound)?.own[0].to_vec())
        };
        let one =
            |&d: &u16| if d == j { own() } else { received(frame, d, &deals[d as usize - 1], j, &seed) };
        dealers.iter().map(one).collect()
    }

    /// The points of row u that their own votes would show.
    pub fn points(&self, t: &Table, joins: &[u8], u: usize) -> Points {
        lasting(self.0, &self.1, t, joins, u)
    }
}

/// The point of member j in the dealing that this post holds, read as a dealing of "dealer".
pub fn received(frame: &Frame, dealer: u16, post: &[u8], j: u16, seed: &Source) -> Option<Vec<u16>> {
    let d = Draft::of(dealer, frame.run, post);
    let digests: Vec<_> = d.parts.iter().map(|part| log::part_digest(part)).collect();
    let dk = ext::kem_expanded(&count::kem_seed(seed));
    let shares = frame.receive(dealer, j, &digests, &frame.sums(&d.body)?, &dk, &d.parts[j as usize - 1])?;
    Some(shares[0].to_vec())
}

/// Step 7: the point of the coin, packed.
pub fn coin_point(s: &Setup, shares: &[Vec<u16>]) -> Vec<u8> {
    let (ones, all) = (vec![1; shares.len()], field::first(shares.len()));
    open::packed(&field::combine(&ones, shares, &all, s.plan.pairs_len(), COIN))
}

/// The sender and body of each post.
pub fn bodies(posts: &Posts) -> Vec<(u16, Vec<u8>)> {
    let some = (1..).zip(posts).filter(|(_, post)| !post.is_empty());
    some.map(|(j, post)| (j, Draft::of(j, [0; 48], post).body)).collect()
}

pub fn borrowed(rows: &[(u16, Vec<u8>)]) -> Vec<(u16, &[u8])> {
    rows.iter().map(|(j, row)| (*j, &row[..])).collect()
}

/// Step 8 (a) by the formulas of the specification, with no missing party: the parts for all members, from the points
/// of a member and the coin as it reads it.
pub fn slices(s: &Setup, dealers: &[u16], members: &[u16], shares: &[Vec<u16>], coin: &[u16]) -> Posts {
    let (plan, mut list) = (s.plan, Vec::new());
    for u in 1..=plan.rows() {
        let pad = plan.pad_at(u)..plan.pad_at(u + 1);
        for row in shares {
            list.extend(table::tag(coin, &row[pad.clone()], &row[plan.mask_at(u)..][..WIDTH]));
        }
        for k in s.t..dealers.len() {
            let mut offset = field::through(&dealers[..s.t], shares, pad.end, dealers[k]);
            field::sub_assign(&mut offset, &shares[k]);
            list.extend(&offset[pad.clone()]);
        }
    }
    open::spread(s.n, s.f, members, &list)
}

/// The values at a point of the polynomials through the packed rows of f + 1 senders at most.
pub fn through(s: &Setup, rows: &[(u16, &[u8])], len: usize, at: u16) -> Vec<u16> {
    let read = |(j, bytes): &(u16, &[u8])| Some((*j, field::unpack(bytes, len)?));
    let (xs, rows): (Vec<_>, Vec<_>) = rows.iter().filter_map(read).take(s.f + 1).unzip();
    field::through(&xs, &rows, len, at)
}

/// The opened list of len values, from the slices of f + 1 senders.
pub fn opened(s: &Setup, senders: &[(u16, Posts)], len: usize) -> Vec<u16> {
    let width = open::columns(s.f, len);
    let at = |r: u16| {
        let rows: Vec<_> = senders.iter().map(|(j, parts)| (*j, &parts[r as usize - 1][..])).collect();
        through(s, &rows, width, 0)
    };
    let readers: Vec<u16> = (1..=s.f as u16 + 1).collect();
    let rows: Vec<_> = readers.iter().map(|&r| at(r)).collect();
    (0..=s.f)
        .flat_map(|k| field::through(&readers, &rows, width, (P as usize - 1 - k) as u16))
        .take(len)
        .collect()
}

/// A table from any head, capsules and leaves.
pub fn made(s: &Setup, head: &Head, capsules: &[u8], leaves: &[Vec<u16>]) -> Table {
    let packed: Vec<_> = leaves.iter().map(|values| open::packed(values)).collect();
    let digests: Vec<_> = (1..).zip(&packed).map(|(u, row)| hash::leaf(&head.run, u, row)).collect();
    let root = hash::root(&head.to_bytes(), &tree::build(&digests)[1]);
    Table::from_bytes(s, &root, &[head.to_bytes(), capsules.to_vec(), packed.concat()].concat()).unwrap()
}

/// What a party signs for a root.
pub fn root_id(s: &Setup, j: u16, root: &Digest) -> Digest {
    log::id_of(&s.sid, j, Step::Show as u8, root, &[])
}

pub fn yes(x: bool) -> &'static str {
    if x { "yes" } else { "no" }
}
