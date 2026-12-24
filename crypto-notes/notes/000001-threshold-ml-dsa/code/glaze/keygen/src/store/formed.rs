//! Descriptions, records and stores of version 4. A description names the form of signing in two bytes.
use super::Ask;
use super::Held;
use super::KEYS;
use super::PACKED;
use super::Record;
use super::Setup;
use super::Store;
use super::certified;
use super::loaded;
use super::own_key;
use super::pack_long;
use super::packed;
use super::place;
use super::unpack_long;
use super::whole;
use super::words;
use crate::Abort;
use crate::Digest;
use crate::STACK;
use crate::Workers;
use crate::class::Class;
use crate::hash;
use crate::joined::GRID;
use crate::list::List;
use crate::space;
use glaze::key;
use glaze::ring::Int;
use glaze::session;
use glaze_joined::form::Form;
use glaze_joined::keys;
use glaze_proof::Params;
use mldsa::ring;
use mldsa::ring::Poly;
use pingo::wire::Reader;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The version.
const VERSION: u8 = super::VERSION + 3;
/// The least width of a key on the integers, in thousandths.
const NARROWEST: i64 = 663;

/// The part of a description before the keys: version, level, kind, and then as in version 2.
fn head(class: &Class, form: Form) -> Vec<u8> {
    [&[VERSION, form.level, form.kind], &super::head(class, form.level)[2..]].concat()
}

/// The description of a group, for a list with its form. It must reach parties and verifiers over a channel that they
/// trust.
pub fn describe(list: &keys::List, keys: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
    if !whole(keys) {
        return Err(Abort::Malformed);
    }
    let class = Class::new(&List::Joined(list.clone())).ok_or(Abort::Refused)?;
    let out = [head(&class, list.form()), keys.concat()].concat();
    read(&out).map(|_| out)
}

/// (G0).
pub(crate) fn read(description: &[u8]) -> Result<Setup, Abort> {
    let mut r = Reader::new(description);
    let start: [u8; 4] = r.array()?;
    let rows = r.take(start[3] as usize)?;
    let count = u32::from_le_bytes(r.array()?) as usize;
    let sets = words(r.take(count.checked_mul(4).ok_or(Abort::Malformed)?)?);
    let form = Form { kind: start[2], level: start[1] };
    let list = List::formed(form, rows, &sets).ok_or(Abort::Refused)?;
    let class = Class::new(&list).ok_or(Abort::Refused)?;
    if list.grid() == 0 && class.rows[0].widths[1] < NARROWEST {
        return Err(Abort::Refused);
    }
    r.take(64)?;
    let keys = r.take(KEYS * class.n())?.to_vec();
    r.done()?;
    let named = description[..description.len() - keys.len()] == head(&class, form)[..];
    let did = hash("glaze/key-description", &[description]).digest64();
    // The joined form has an argument of its own, so these numbers are not read.
    let s = Setup { class, did, few: super::FEW, proof: Params::level192(), keys };
    if s.valid() && named { Ok(s) } else { Err(Abort::Refused) }
}

/// As store::verify.
pub fn verify(description: &[u8], kid: &Digest, record: &[u8], certificate: &[u8]) -> Result<Record, Abort> {
    certified(read(description)?, kid, record, certificate)
}

/// As store::name.
pub fn name(description: &[u8], record: &[u8]) -> Result<Digest, Abort> {
    Ok(session::key_name(&super::read(read(description)?, record)?.public()))
}

/// As store::load.
pub fn load(
    description: &[u8],
    filed: (&Digest, usize),
    stored: &[u8],
    certificate: &[u8],
) -> Result<Store, Abort> {
    ct::wiped!(STACK, { loaded(read(description)?, filed, stored, certificate) })
}

/// Bits of the low part of a stored rest on the grid.
const LOW: u32 = 12;

/// U in steps of the grid, from its parts in a record: the high part on a recentred key, and the low one.
pub(super) fn centre(class: &Class, parts: &[Poly]) -> Result<Vec<Int>, Abort> {
    let (polys, mut fits) = (class.polys(), true);
    let (high, low) = parts.split_at(parts.len() - polys);
    let mut out = vec![[0i64; 256]; polys];
    for j in 0..polys {
        for c in 0..256 {
            let top = high.get(j).map_or(0, |h| ring::centre(h[c]) as i64);
            fits &= low[j][c] >> GRID == 0 && top.abs() <= 1 << 18;
            out[j][c] = (top << GRID) + low[j][c] as i64;
        }
    }
    if fits { Ok(out) } else { Err(Abort::Malformed) }
}

/// Appends a rest on the grid, as a high and a low part.
pub(crate) fn pack_rest(rest: &[Int], out: &mut Vec<u8>) {
    let mut part = Zeroizing::new(rest.to_vec());
    part.iter_mut().flatten().for_each(|x| *x >>= LOW);
    pack_long(&part, out);
    part.copy_from_slice(rest);
    part.iter_mut().flatten().for_each(|x| *x &= (1 << LOW) - 1);
    pack_long(&part, out);
}

/// Reads a rest that this party packed.
fn unpack_rest(b: &[u8]) -> Zeroizing<Vec<Int>> {
    let mut rest = Zeroizing::new(unpack_long(&b[..b.len() / 2]));
    let low = Zeroizing::new(unpack_long(&b[b.len() / 2..]));
    for c in 0..256 * rest.len() {
        rest[c / 256][c % 256] = (rest[c / 256][c % 256] << LOW) + low[c / 256][c % 256];
    }
    rest
}

impl Store {
    /// The stored share and rest of a listed set.
    fn entry_on_grid(&self, own: &[u32], set: u32, body: &[u8]) -> Result<Held, Abort> {
        let third = PACKED * self.record.s.class.polys();
        let at = 3 * third * place(own, set).ok_or(Abort::Refused)?;
        Ok((Zeroizing::new(body[at..at + third].to_vec()), unpack_rest(&body[at + third..at + 3 * third])))
    }

    /// Keys, for a key on the grid.
    pub(super) fn on_grid<W: Workers + ?Sized>(
        &self,
        asked: &[Ask],
        workers: &W,
    ) -> Result<Vec<Option<keys::Entry>>, Abort> {
        let (class, (_, masks), i) = (&self.record.s.class, self.admit_all(asked)?, self.i);
        let (names, body) = self.body()?;
        let (pairs, body) = body.split_at(32 * (class.n() - 1));
        let all = class.list.sets().is_empty();
        let made = if all { Some(self.redraw(&names, body, &masks, workers)?) } else { None };
        let (own, scale, mut out) = (class.own_sets(i), class.scale() << GRID, space(asked.len())?);
        for x in 0..asked.len() {
            let (share, mut rest) = match &made {
                Some(made) => packed(made, x),
                None => self.entry_on_grid(&own, masks[x], body)?,
            };
            let row = class.list.whole(asked[x].0).ok_or(Abort::Refused)?;
            let mut rest = key::Rest { x: core::mem::take(&mut rest), scale };
            let mut found = keys::design(&row, &rest).map_err(|_| Abort::Own)?;
            let (mut kappa, mut keys) = (Box::new([0; 128]), vec![[0u8; 32]; class.n()]);
            kappa.copy_from_slice(&found);
            found.zeroize();
            for j in 0..class.n() - 1 {
                keys[j + usize::from(j >= i)].copy_from_slice(&pairs[32 * j..32 * j + 32]);
            }
            keys[i] = *own_key(&self.record.kid, i, pairs);
            let (share, rest, set) = (unpack_long(&share), core::mem::take(&mut rest.x), asked[x].1.clone());
            let (id, form, row, pairs, digest) = (i, row.form, asked[x].0, keys, Box::new([0; 64]));
            cleared!(out.push(Some(keys::Entry {
                id,
                row,
                form,
                set,
                share,
                rest,
                scale,
                kappa,
                pairs,
                digest
            })));
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// At 17 of 25 on ML-DSA-65 an entry of a rest passes q / 2. Two parts keep it, and one part modulo q does not.
    #[test]
    fn a_long_rest_stays_whole() {
        let edges = [0, -1, 4095, 4096, -4096, -4097, 1 << 22, -(1 << 22), (1 << 30) - 1, -(1 << 30)];
        let rest = vec![core::array::from_fn(|c| edges[c % 10]); 3];
        let (mut two, mut one) = (Vec::new(), Vec::new());
        pack_rest(&rest, &mut two);
        pack_long(&rest, &mut one);
        assert!(*unpack_rest(&two) == rest && unpack_long(&one) != rest);
    }
}
