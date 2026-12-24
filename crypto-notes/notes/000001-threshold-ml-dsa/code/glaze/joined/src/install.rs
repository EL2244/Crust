//! The public test of a file and its installation under a name. The file and the rule Centre are those of
//! specs/glaze-centred.md. All values here are public.
use crate::form::Form;
use crate::keys;
use crate::keys::List;
use crate::keys::Name;
use crate::rows;
use crate::rows::Row;
use crate::rows::TRIALS;
use crate::steer;
use crate::steer::Table;
use glaze::centred;
use glaze::centred::File;
use glaze::centred::Passed;
use glaze::centred::Refused;
use glaze::draw::Draw;
use glaze::fips;
use glaze::fips::Public;
use glaze::params::Q;
use glaze::ring;
use mldsa::round;

/// 256 values of two bytes each, under the mask.
fn two_bytes(d: &mut Draw, mask: u16) -> [u16; 256] {
    let (mut b, mut out) = ([0u8; 512], [0u16; 256]);
    d.fill(&mut b);
    for i in 0..256 {
        out[i] = u16::from_le_bytes([b[2 * i], b[2 * i + 1]]) & mask;
    }
    out
}

/// Trial r of the test: whether it passes, and the commitment hash of its pick (zero if it is void). The trial sets the
/// table's t0.
pub fn trial(table: &mut Table, row: &Row, bd: &[u8; 64], r: u16) -> (bool, [u8; 64]) {
    let (core, k, set) = (row.core, row.core.format.k(), row.core.format.set());
    let mut d = Draw::new("glaze-joined/rate", &[bd, &rows::record(row), &r.to_le_bytes()]);
    let mut mu = [0u8; 64];
    d.fill(&mut mu);
    let (mut x, mut t0) = (Vec::with_capacity(k), vec![[0i64; 256]; k]);
    for _ in 0..k {
        x.push(two_bytes(&mut d, (1 << core.cell_bits) - 1));
    }
    for i in 0..k {
        let low = two_bytes(&mut d, 8191);
        for j in 0..256 {
            let value = low[j] as i64 - 4095;
            t0[i][j] = value;
        }
    }
    table.set_t0(&t0);
    let (pick, v) = match steer::steer_with_image(table, &mu, &x) {
        Some(both) => both,
        None => return (false, [0; 64]),
    };
    let (y, mut pass, mut ones) = (centred::noise(&mut d, core.dev1), true, 0);
    for i in 0..256 {
        pass &= (y[i] + pick.offset[0][i]).abs() < fips::GAMMA1 - core.format.beta();
    }
    for i in 0..k {
        let e = centred::noise(&mut d, if i == 0 { core.dev0 } else { core.dev2 });
        let ct0 = ring::mul_sparse(&pick.c, &t0[i]);
        let mut seen = [0u32; 256];
        for j in 0..256 {
            seen[j] = (v[i][j] as i64 - e[j] + ct0[j]).rem_euclid(Q) as u32;
        }
        let hint = round::differences(&round::high_bits(set, &seen), &pick.w1[i]);
        pass &= round::use_hints(set, &hint, &seen) == pick.w1[i];
        ones += round::weight(&hint) as usize;
    }
    (pass && ones <= core.format.omega(), pick.c_tilde)
}

/// Rate: the count of trials that pass and the digest pd of all picks, or None once the row's bar is out of reach.
pub fn rate(table: &mut Table, row: &Row, bd: &[u8; 64]) -> Option<(i64, [u8; 64])> {
    let bytes = row.core.format.set().params().hash;
    let (mut count, mut picks, mut r) = (0, Vec::with_capacity(TRIALS * bytes), 0);
    while r < TRIALS && count + ((TRIALS - r) as i64) >= row.core.bar {
        let (pass, pick) = trial(table, row, bd, r as u16);
        count += pass as i64;
        picks.extend_from_slice(&pick[..bytes]);
        r += 1;
    }
    if count < row.core.bar {
        return None;
    }
    let mut pd = [0u8; 64];
    Draw::new("glaze-joined/rate-picks", &[&picks]).fill(&mut pd);
    Some((count, pd))
}

/// The steering name of a row, a file and the picks of its test.
pub fn name(row: &Row, bd: &[u8; 64], pd: &[u8; 64]) -> Name {
    let mut out = [row.core.number; 65];
    Draw::new("glaze-joined/steer-name", &[&rows::record(row), bd, pd]).fill(&mut out[1..]);
    out
}

/// What a pass keeps of the digest of a file. Off Form::PLAIN it binds the record, so a pass serves one form.
pub fn kept_digest(row: &Row, bd: &[u8; 64]) -> [u8; 64] {
    let mut out = *bd;
    if row.form != Form::PLAIN {
        Draw::new("glaze-joined/pass", &[bd, &rows::record(row)]).fill(&mut out);
    }
    out
}

/// The tables of a file for one key and row, under their name.
pub struct Installed {
    pub(crate) tr: [u8; 64],
    pub(crate) t0: Vec<ring::Int>,
    pub(crate) table: Table,
    pub(crate) name: Name,
    pub(crate) form: Form,
    passed: Passed,
}

impl Installed {
    /// The pass to keep.
    pub fn passed(&self) -> Passed {
        self.passed
    }

    /// The steering name.
    pub fn name(&self) -> Name {
        self.name
    }
}

/// Install, on the application's approval. The test runs unless kept is a pass for these bytes, this row and this form. A t0 of
/// another length or range is refused as Row.
pub fn install(
    public: &Public,
    list: &List,
    number: u8,
    bytes: &[u8],
    kept: Option<Passed>,
) -> Result<Installed, Refused> {
    let file = File::read(bytes).ok_or(Refused::Length)?;
    let row = list.row(number).ok_or(Refused::Row)?;
    if !keys::key_fits(&row, public) {
        return Err(Refused::Row);
    }
    let bd = centred::digest(&public.rho, bytes);
    let (mut table, held) = (Table::new(public, &row, file), kept_digest(&row, &bd));
    let pd = match kept {
        Some(p) if p.row == number && p.bd == held => p.pd,
        _ => {
            let (_, pd) = rate(&mut table, &row, &bd).ok_or(Refused::Rate)?;
            table.set_t0(&public.t0);
            pd
        }
    };
    let (passed, name) = (Passed { row: number, bd: held, pd }, name(&row, &bd, &pd));
    Ok(Installed { tr: public.tr, t0: public.t0.clone(), table, name, form: row.form, passed })
}
