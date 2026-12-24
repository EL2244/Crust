//! Opening of shared values on the log. A long list is cut into f + 1 rows, and each column is read as a
//! polynomial of degree f with its values at -1, -2, ... In the first round each member r decodes the
//! columns at the point r, and in the second all decode these results.
use crate::decode::{MOST, agree, value_at};
use crate::field::{self, P};
use crate::log::{Post, Span};
use zeroize::Zeroizing;

/// Public vectors of one length, each from one party.
pub struct Points {
    /// The parties.
    pub xs: Vec<u16>,
    /// Their vectors.
    pub rows: Vec<Vec<u16>>,
    /// The length.
    pub len: usize,
}

impl Points {
    fn add(&mut self, sender: u16, incoming: &[u8], span: Span) {
        if let Some(row) = field::unpack(&incoming[span.from..span.to], self.len) {
            self.xs.push(sender);
            self.rows.push(row);
        }
    }

    /// The bodies that hold len values.
    pub fn of_bodies(posts: &[Post], incoming: &[u8], len: usize) -> Points {
        let mut points = Points { xs: Vec::new(), rows: Vec::new(), len };
        for i in 0..posts.len() {
            points.add(posts[i].sender, incoming, posts[i].body);
        }
        points
    }

    /// The bodies that hold skip bytes and then len values.
    pub fn of_ends(posts: &[Post], incoming: &[u8], skip: usize, len: usize) -> Points {
        let mut points = Points { xs: Vec::new(), rows: Vec::new(), len };
        for i in 0..posts.len() {
            let body = posts[i].body;
            if body.to - body.from >= skip {
                points.add(posts[i].sender, incoming, Span { from: body.from + skip, to: body.to });
            }
        }
        points
    }

    /// The parts that came and hold len values.
    pub fn of_parts(posts: &[Post], incoming: &[u8], len: usize) -> Points {
        let mut points = Points { xs: Vec::new(), rows: Vec::new(), len };
        for i in 0..posts.len() {
            let came = posts[i].part;
            if let Some(part) = came {
                points.add(posts[i].sender, incoming, part);
            }
        }
        points
    }

    /// The values at 0, if need parties lie on polynomials of this degree.
    pub fn open(&self, degree: usize, need: usize) -> Option<Vec<u16>> {
        let agreed = agree(degree, need, &self.xs, &self.rows, self.len)?;
        Some(value_at(degree, &self.xs, &self.rows, &agreed, self.len, 0))
    }

    /// The values at each of these points, if 2f + 1 parties lie on polynomials of degree f.
    pub fn show(&self, f: usize, at: &[u16]) -> Option<Vec<Vec<u16>>> {
        if f >= MOST {
            return None;
        }
        let agreed = agree(f, 2 * f + 1, &self.xs, &self.rows, self.len)?;
        let mut out = Vec::new();
        for i in 0..at.len() {
            out.push(value_at(f, &self.xs, &self.rows, &agreed, self.len, at[i]));
        }
        Some(out)
    }

    /// The list of len values, from the results of the second round.
    pub fn list(&self, f: usize, len: usize) -> Option<Vec<u16>> {
        if MOST <= f {
            return None;
        }
        let rows = self.show(f, &slots(f))?;
        let mut out = Vec::with_capacity((f + 1) * self.len);
        for k in 0..f + 1 {
            out.extend_from_slice(&rows[k]);
        }
        out.truncate(len);
        Some(out)
    }
}

/// The points -1, -2, .., -(f + 1), at which a column holds its values.
fn slots(f: usize) -> Vec<u16> {
    let mut out = Vec::with_capacity(f + 1);
    for k in 0..f + 1 {
        out.push((P as usize - 1 - k) as u16);
    }
    out
}

/// The number of columns of a list of len values, for f below 387.
pub fn columns(f: usize, len: usize) -> usize {
    len.div_ceil(f + 1)
}

/// Row k of a list that is cut into rows of this width and filled with zeros.
fn cut(list: &[u16], k: usize, width: usize) -> Vec<u16> {
    let mut row = vec![0; width];
    for c in 0..width {
        if k * width + c < list.len() {
            row[c] = list[k * width + c];
        }
    }
    row
}

/// The parts of the first round, one for each of the n parties and empty for those who are not readers. The
/// list holds a member's points of values that are to be opened, so the parts are public. f is below 387.
pub fn spread(n: usize, f: usize, readers: &[u16], list: &[u16]) -> Vec<Vec<u8>> {
    let width = columns(f, list.len());
    let mut rows = Vec::with_capacity(f + 1);
    for k in 0..f + 1 {
        rows.push(cut(list, k, width));
    }
    let rows = Zeroizing::new(rows);
    let xs = slots(f);
    let mut parts = vec![Vec::new(); n];
    for r in 0..readers.len() {
        let values = field::through(&xs, &rows, width, readers[r]);
        field::pack(&values, &mut parts[readers[r] as usize - 1]);
    }
    parts
}

/// Packed values.
pub fn packed(values: &[u16]) -> Vec<u8> {
    let mut out = Vec::with_capacity(field::packed_len(values.len()));
    field::pack(values, &mut out);
    out
}
