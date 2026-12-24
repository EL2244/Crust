//! The program Pi: one template of gates for a row of cells, with wiring between 11 rows.
//! Also its syntax check, the trusted emitter of its constraints, and the AES-256 program.
//! Also the setup (matrix R and digest), addresses, nullifiers and note commitments.
use crate::{field::*, oracle::*};

/// Shape of a program row: TW cells (the width of the program rectangle), the first NIN of which
/// are inputs. D is the largest allowed constraint degree, and NR the number of temporaries.
pub const TW: usize = 1096;
pub const NIN: usize = 64;
pub const D: usize = 17;
pub const NR: usize = 1536;
/// One op of the row template. Kinds t: 0 temporary d := cell c; 1 d := constant c; 2 d := a+b;
/// 3 d := a*b; 4 d := a + c*b; 5 P-gate cell c := a; 6 V-gate cell c := a^{-1}, with 0^{-1}=0.
/// Here a, b and d are temporaries. Cells 0..NIN are the row's inputs.
#[derive(Clone, Copy, Debug)]
pub struct Op {
    /// Kind of op, 0 to 6.
    pub t: u16,
    /// Temporary that receives the result (ignored for gates).
    pub d: u16,
    /// First operand temporary.
    pub a: u16,
    /// Second operand temporary.
    pub b: u16,
    /// Cell index (kinds 0, 5, 6) or constant in F (kinds 1, 4).
    pub c: u16,
}

/// Where an input cell of a row gets its value.
#[derive(Clone, Copy, Debug)]
pub enum Source {
    /// A constant in F.
    C(u16),
    /// Byte `.1` of input kind `.0`: 0 s, 1 k, 2 position, 3 spending key sk, 4 nk.
    I(usize, usize),
    /// Cell `.1` of the earlier row `.0`.
    R(usize, usize),
}
/// Sizes: NA words of an address (w_a), NE words of E and of chi (w_e), KL and AK bytes of k and
/// ak, HL bytes of an output's nonce, RI the index of the last program row (which runs list 4),
/// NY words of a note commitment y, RW words of a record, NET the network id.
pub const NA: usize = 16;
pub const NE: usize = 15;
pub const KL: usize = 32;
pub const HL: usize = 24;
pub const AK: usize = 32;
pub const RI: usize = 10;
pub const NY: usize = NE + 1;
pub const RW: usize = 1 + NE + NY;
pub const NET: u64 = 1;
/// Byte counts of the five input kinds of Source::I: s, k, position, sk, nk.
pub const IL: [usize; 5] = [32, KL, 5, 32, 32];
/// Cell counts of the five exports: a_0, nk, the mask M, the mask of G_3, ak.
pub const XL: [usize; 5] = [8 * NA, 32, 8 * NY, 32, AK];
/// The list (0 to 3 for G_1 to G_4) whose rows each export must come from.
pub const XC: [usize; 5] = [0, 0, 1, 2, 3];
/// A program Pi: one gate template run on each of the rows 0..=RI, with per-row wiring.
#[derive(Clone, Debug)]
pub struct Program {
    /// The ops of the template, shared by all rows.
    pub ops: Vec<Op>,
    /// For each row, the list it computes: 0 to 3 for G_1 to G_4.
    pub cone: Vec<usize>,
    /// For each row, the sources of its NIN input cells.
    pub wire: Vec<Vec<Source>>,
    /// For each of the five exports, its (row, cell) places.
    pub exp: Vec<Vec<(usize, usize)>>,
}

/// The program rows of a witness, TW cells each.
pub type Rows = Vec<Vec<u16>>;
impl Program {
    /// The syntax check. In one pass over the ops, all temporaries named must be below NR. A gate
    /// (kind 5 or 6) must define a new cell below TW from a defined temporary, with emitted degree
    /// at most D: deg p for P, and max(2 deg p + 1, deg p + 2) for V. Other ops define temporaries
    /// from defined temporaries and defined cells. Then every cell must be defined, and shape,
    /// wiring and exports are checked.
    /// The error "cell defined twice" also covers a target cell out of range.
    pub fn check(&self) -> Result<(), &'static str> {
        // df marks defined cells (the inputs at the start); dg holds the degree of each temporary.
        let (mut df, mut dg) = ([false; TW], [None::<usize>; NR]);
        df[..NIN].fill(true);
        // One pass over the ops.
        for o in &self.ops {
            let (g, c) = (|r: u16| dg[r as usize].ok_or("register"), o.c as usize);
            if o.a.max(o.b).max(o.d) as usize >= NR {
                return Err("register");
            }
            if o.t > 4 {
                let d = g(o.a)?;
                if o.t > 6 {
                    return Err("unknown gate");
                }
                if c >= TW || df[c] {
                    return Err("cell defined twice");
                }
                if (if o.t == 5 { d } else { (2 * d + 1).max(d + 2) }) > D {
                    return Err("degree");
                }
                df[c] = true;
                continue;
            }
            let d = match o.t {
                0 => {
                    if c < TW && df[c] {
                        1
                    } else {
                        return Err("cell read before it is defined");
                    }
                }
                1 => 0,
                3 => (g(o.a)? + g(o.b)?).min(99),
                _ => g(o.a)?.max(g(o.b)?),
            };
            dg[o.d as usize] = Some(d)
        }
        // No cell of the row may be left free.
        if df.contains(&false) {
            return Err("free cell");
        }
        // Shape: RI+1 rows, list 4 in the last row only, NIN input cells per row.
        if self.wire.len() != RI + 1
            || self.cone.len() != RI + 1
            || self.exp.len() != 5
            || (0..=RI)
                .any(|r| self.cone[r] > 3 || (self.cone[r] == 3) != (r == RI) || self.wire[r].len() != NIN)
        {
            return Err("shape");
        }
        // Wiring: a constant, an input of the row's own list, or a cell of an earlier row of that list.
        for r in 0..=RI {
            for s in &self.wire[r] {
                if !match *s {
                    Source::C(_) => true,
                    Source::I(n, i) => n < 5 && i < IL[n] && self.cone[r] == [0, 1, 2, 3, 2][n],
                    Source::R(q, c) => q < r && c < TW && self.cone[q] == self.cone[r],
                } {
                    return Err("cone");
                }
            }
        }
        // Exports have their lengths and come from rows of the right list.
        for x in 0..5 {
            if self.exp[x].len() != XL[x]
                || self.exp[x].iter().any(|&(r, c)| r > RI || c >= TW || self.cone[r] != XC[x])
            {
                return Err("export");
            }
        }
        Ok(())
    }

    /// Computes one row of cells c from its input cells by running the ops. tp makes a cheating
    /// witness: 1 sets a V-gate cell to 1 where its input is 0; 2 first sets all non-input cells to 1,
    /// which remains on cells that no gate defines; 3 flips the low bit of a V-gate's cell 1000,
    /// and 5 sets that cell to 0.
    pub fn run(&self, c: &mut [u16], tp: u8) {
        let t = tb();
        let mut r = [0u16; NR];
        if tp == 2 {
            c[NIN..].fill(1)
        }
        for o in &self.ops {
            let (a, b) = (r[o.a as usize], r[o.b as usize]);
            match o.t {
                5 => c[o.c as usize] = a,
                6 if tp == 5 && o.c == 1000 => c[1000] = 0,
                6 => c[o.c as usize] = t.i(a) ^ (tp == 1 && a == 0 || tp == 3 && o.c == 1000) as u16,
                _ => {
                    r[o.d as usize] = match o.t {
                        0 => c[o.c as usize],
                        1 => o.c,
                        2 => a ^ b,
                        3 => t.m(a, b),
                        _ => a ^ t.m(o.c, b),
                    }
                }
            }
        }
    }

    /// Computes every row of list n (0 to 3 for G_1 to G_4) in w: fills its input cells from the
    /// wiring, with inputs from i (indexed by input kind) and earlier rows from w, then runs it.
    /// tp is as in run.
    pub fn cone(&self, n: usize, i: [&[u16]; 5], w: &mut Rows, tp: u8) {
        for r in 0..=RI {
            if self.cone[r] == n {
                for j in 0..NIN {
                    w[r][j] = match self.wire[r][j] {
                        Source::C(c) => c,
                        Source::I(a, b) => i[a][b],
                        Source::R(a, b) => w[a][b],
                    }
                }
                self.run(&mut w[r], tp)
            }
        }
    }

    /// Reads export x (0 a_0, 1 nk, 2 M, 3 mask of G_3, 4 ak) from the rows w.
    pub fn get(&self, x: usize, w: &Rows) -> Vec<u16> {
        self.exp[x].iter().map(|&(r, c)| w[r][c]).collect()
    }

    /// The trusted emitter: evaluates the ops on the cells w of a row at four points at once, and
    /// returns the emitted constraints weighted by g (two weights per cell, drawn with beta). A P-gate
    /// at cell c adds g[2c](p+y); a V-gate adds (py+1)(g[2c]p + g[2c+1]y), which equals
    /// g[2c](p^2y+p) + g[2c+1](py^2+y). ec holds the ops' constants embedded in K.
    pub fn emit(&self, ec: &[u64], g: &[L], w: &[L4]) -> L4 {
        let mut r = [bc(Z); NR];
        let (mut s, one) = (Acc4::default(), bc(ONE));
        for (o, e) in self.ops.iter().zip(ec) {
            let (a, c) = (r[o.a as usize], o.c as usize);
            r[o.d as usize] = match o.t {
                0 => w[c],
                1 => bk(*e),
                2 => a + r[o.b as usize],
                3 => {
                    if o.a == o.b {
                        a.sq()
                    } else {
                        a * r[o.b as usize]
                    }
                }
                4 => a + r[o.b as usize].mk(bk(*e)),
                5 => {
                    s.mac(bc(g[2 * c]), a + w[c]);
                    continue;
                }
                _ => {
                    let mut t = Acc4::default();
                    t.mac(a, bc(g[2 * c]));
                    t.mac(w[c], bc(g[2 * c + 1]));
                    s.mac(a * w[c] + one, t.red());
                    continue;
                }
            }
        }
        s.red()
    }
}

/// Builder of the AES row template.
struct AesBuilder {
    /// The ops so far.
    o: Vec<Op>,
    /// Offset n of the last scratch temporary handed out, which is temporary 300 + n.
    n: u16,
    /// Next free S-box cell.
    s: u16,
    /// Coefficients of the S-box's affine map, as in AC.
    ac: [u16; 9],
}

impl AesBuilder {
    /// Appends an op whose result goes to the next scratch temporary in 300..1500, cycling, and
    /// returns that temporary.
    fn op(&mut self, t: u16, a: u16, b: u16, c: u16) -> u16 {
        self.n = (self.n + 1) % 1200;
        let d = 300 + self.n;
        self.o.push(Op { t, d, a, b, c });
        d
    }

    /// Redirects the result of the last op to temporary d.
    fn pin(&mut self, d: u16) -> u16 {
        self.o.last_mut().unwrap().d = d;
        d
    }

    /// The S-box on temporary x, using two cells: V-gate cell c := x^{-1} = y, and P-gate cell
    /// c+1 := y^16. Returns the temporary of ac[8] + sum_{j<8} ac[j] y^(2^j), computed from the two
    /// cells and their squares.
    fn sb(&mut self, x: u16) -> u16 {
        let c = self.s;
        self.s += 2;
        self.op(6, x, 0, c);
        let mut r = 299;
        for h in 0..2 {
            let mut y = self.op(0, 0, 0, c + h);
            for i in 0..4 {
                r = self.op(4, r, y, self.ac[(4 * h + i) as usize]);
                if i < 3 || h == 0 {
                    y = self.op(3, y, y, 0)
                }
            }
            if h == 0 {
                self.op(5, y, 0, c + 1);
            }
        }
        r
    }
}

/// The AES S-box's affine map as coefficients of y^(2^j) for j < 8, followed by its constant.
pub const AC: [u16; 9] = [5, 9, 0xf9, 0x25, 0xf4, 1, 0xb5, 0x8f, 0x63];
/// The AES program with S-box map ac and `rounds` rounds. Its row template expands the 256-bit key
/// in cells 0..32 and encrypts the two blocks in cells 32..64 into cells 64..96. S-box cells
/// start at 96. The wiring runs list 1 on s, list 2 on k, list 3 on (nk, position), list 4 on sk.
pub fn aes(ac: [u16; 9], rounds: usize) -> Program {
    let mut b = AesBuilder { o: vec![], n: 0, s: 96, ac };
    // Temporary 299 holds the constant ac[8].
    b.op(1, 0, 0, ac[8]);
    b.pin(299);
    // Key schedule: temporaries 0..240 hold the expanded key, the first 32 read from cells 0..32.
    let mut rc = 1;
    for i in 0..240u16 {
        if i < 32 {
            b.op(0, 0, 0, i);
        } else {
            let (j, q) = (i % 4, i & !3);
            let mut x = if q % 32 == 0 {
                b.sb(q - 4 + (j + 1) % 4)
            } else if q % 32 == 16 {
                b.sb(i - 4)
            } else {
                i - 4
            };
            if i % 32 == 0 {
                let c = b.op(1, 0, 0, rc);
                x = b.op(2, x, c, 0);
                rc *= 2
            }
            b.op(2, i - 32, x, 0);
        }
        b.pin(i);
    }
    // Two blocks: plaintext cells 32+16k.. plus the first round key, then the rounds.
    for k in 0..2 {
        let mut s: Vec<u16> = (0..16)
            .map(|i| {
                let c = b.op(0, 0, 0, 32 + 16 * k + i);
                b.op(2, c, i, 0)
            })
            .collect();
        for r in 1..=rounds {
            let t: Vec<u16> = (0..16).map(|i| b.sb(s[i + 4 * (i & 3) & 15])).collect();
            for i in 0..16 {
                let (q, w) = (|j| t[(i & 12) + (i + j & 3)], (16 * r + i) as u16);
                s[i] = if r < rounds {
                    let x = b.op(2, q(0), q(1), 0);
                    let y = b.op(2, q(2), q(3), 0);
                    let y = b.op(2, y, q(1), 0);
                    let y = b.op(2, y, w, 0);
                    b.op(4, y, x, 2)
                } else {
                    b.op(2, q(0), w, 0)
                }
            }
        }
        // The ciphertext goes to cells 64+16k.. by P-gates.
        for i in 0..16 {
            b.op(5, s[i], 0, 64 + 16 * k + i as u16);
        }
    }
    // Remaining cells up to TW are set to the constant ac[8].
    while (b.s as usize) < TW {
        b.op(5, 299, 0, b.s);
        b.s += 1
    }
    // Rows 0 to 4 run list 1, rows 5 to 8 list 2, row 9 list 3, row 10 list 4.
    let cone = [&[0; 5][..], &[1; RI - 6], &[2, 3]].concat();
    let e = |r: usize, n| (0..n).map(|i| (r + i / 32, 64 + i % 32)).collect();
    Program {
        ops: b.o,
        // Input cells: 0..32 the key; byte 15 of each block the constant 2r or 2r+1; in list 3,
        // bytes 0 to 4 of each block the position; all others 0.
        wire: (0..=RI)
            .map(|r| {
                (0..NIN)
                    .map(|j| {
                        let c = cone[r];
                        if j < 32 {
                            Source::I([0, 1, 4, 3][c], j)
                        } else if j % 16 == 15 {
                            Source::C((2 * r + j / 48) as u16)
                        } else if c == 2 && j % 16 < IL[2] {
                            Source::I(2, j % 16)
                        } else {
                            Source::C(0)
                        }
                    })
                    .collect()
            })
            .collect(),
        cone,
        // Exports, 32 cells 64..96 per row: a_0 rows 0 to 3, nk row 4, M rows 5 to 8, G_3 row 9, ak row 10.
        exp: vec![e(0, 8 * NA), e(4, 32), e(5, 8 * NY), e(RI - 1, 32), e(RI, AK)],
    }
}

/// The fixed setup of a ledger: a program, its digest with the beacon, network and sizes, and the
/// matrix R drawn from that digest.
pub struct Setup {
    /// The program Pi.
    pub pi: Program,
    /// The constant c of each op, embedded in K, for the emitter.
    pub ec: Vec<u64>,
    /// The matrix R over B: 8*NA rows; columns for the 32 cells of nk, the AK cells of ak, and one
    /// multiplied by 1 for an account without a device and by 2 for one with a device.
    pub r: Vec<Vec<u16>>,
    /// The class word that leads every record.
    pub cls: u64,
    /// Digest of the program, beacon, network and sizes, from which R is drawn (the role of theta_0).
    pub dg: Dg,
}

impl std::fmt::Debug for Setup {
    /// Shows only the digest and the class word.
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{:?}{}", self.dg, self.cls)
    }
}

#[derive(Clone, Default, PartialEq)]
/// A full address (a, ck).
pub struct Address {
    /// Key shared by payer and payee, from which the keys k of outputs are hashed.
    pub ck: Vec<u16>,
    /// The NA words a = wd(a_0 + R(nk, ak, mode)).
    pub a: Vec<u64>,
}

/// A record of the table: the class word, the NE words of chi and the NY words of y.
pub type Row = [u64; RW];
/// The key k of an output, the input of list 2, hashed from the channel key ck and the output's
/// HL-byte nonce h. It does not depend on the amount.
pub fn nkey(ck: &[u16], h: &[u8]) -> Vec<u16> {
    Xof::new("k", &hh("k", &[bytes(ck), h])).by(KL)
}

/// Assembles a record from its class word, chi and y.
pub fn mkrow(cls: u64, chi: &[u64], y: &[u64]) -> Row {
    [&[cls], chi, y].concat().try_into().unwrap()
}

/// Blank program rows of a witness.
pub fn rows0() -> Rows {
    vec![vec![0; TW]; RI + 1]
}

/// Position i as five little-endian bytes, the position input of list 3.
pub fn ib(i: usize) -> Vec<u16> {
    (0..5).map(|j| (i >> 8 * j & 255) as u16).collect()
}

impl Setup {
    /// Runs the syntax check unless `force`, hashes the program with the beacon, network and sizes
    /// into dg, and draws R from dg. cls is the class word of records.
    pub fn new(pi: Program, cls: u64, beacon: u64, force: bool) -> Result<Setup, &'static str> {
        if !force {
            pi.check()?
        }
        let dg = hh(
            "crs",
            &[
                format!("{:?}", pi).as_bytes(),
                bytes(&[beacon, NET, NA as u64, NE as u64, AK as u64, HL as u64]),
            ],
        );
        let mut x = Xof::new("R", &dg);
        Ok(Setup {
            ec: pi.ops.iter().map(|o| emb(o.c)).collect(),
            pi,
            r: (0..8 * NA).map(|_| x.by(AK + 33)).collect(),
            cls,
            dg,
        })
    }

    /// Evaluates list 4 on the spending key ask (sk) and returns ak.
    pub fn ak(&self, ask: &[u16]) -> Vec<u16> {
        let mut w = rows0();
        self.pi.cone(3, [ask; 5], &mut w, 0);
        self.pi.get(4, &w)
    }

    /// Evaluates list 1 on s in the scratch rows w, and returns the address with ck hashed from s,
    /// together with nk. dev selects the value (1 or 2) of R's last column.
    pub fn addr(&self, s: &[u16], ak: &[u16], dev: bool, w: &mut Rows) -> (Address, Vec<u16>) {
        self.pi.cone(0, [s; 5], w, 0);
        let (nk, t) = (self.pi.get(1, w), tb());
        let z = [&nk, ak, &[1 + dev as u16]].concat();
        (
            Address {
                ck: Xof::new("ck", &hh("ck", &[bytes(s)])).by(32),
                a: wb(&self
                    .pi
                    .get(0, w)
                    .iter()
                    .zip(&self.r)
                    .map(|(a, r)| r.iter().zip(&z).fold(*a, |s, (x, y)| s ^ t.m(*x, *y)))
                    .collect::<Vec<_>>()),
            },
            nk,
        )
    }

    /// Evaluates list 2 on k in the scratch rows w, and returns the mask M as NY words.
    pub fn mask(&self, k: &[u16], w: &mut Rows) -> Vec<u64> {
        self.pi.cone(1, [k; 5], w, 0);
        wb(&self.pi.get(2, w))
    }

    /// The nullifier wd(G_3(nk, i)) + i*eta of position i, where eta is read from the first words of
    /// chi. k is passed as input kind 1, which the syntax check forbids list 3 to read.
    pub fn nf(&self, nk: &[u16], k: &[u16], i: usize, eta: &[u64]) -> Vec<u64> {
        let mut w = rows0();
        self.pi.cone(2, [nk, k, &ib(i), nk, nk], &mut w, 0);
        wb(&self.pi.get(3, &w)).iter().zip(eta).map(|(n, e)| n ^ km(crate::relation::fi(i), *e)).collect()
    }
}

/// Product in E = K[X]/(X^15+X+1) of a and b on four lanes; b may have fewer than NE words.
fn emul(a: &[L4], b: &[L4]) -> [L4; NE] {
    let mut r = [Acc4::default(); 2 * NE - 1];
    for i in 0..NE {
        for j in 0..b.len() {
            r[i + j].mac(a[i], b[j])
        }
    }
    let mut r = r.map(|x| x.red());
    for i in (NE..2 * NE - 1).rev() {
        let t = r[i];
        r[i - NE + 1] += t;
        r[i - NE] += t
    }
    std::array::from_fn(|i| r[i])
}

/// The note commitment without its mask, on four lanes: (V, chi*m_1 + chi^2*m_2) in K x E,
/// with m_1 = (V, words 0 to 13 of a) and m_2 = (words 14 and 15 of a).
pub fn tag(v: L4, a: &[L4], chi: &[L4]) -> [L4; NY] {
    let mut m = emul(chi, &a[NE - 1..NA]);
    m[0] += v;
    for i in 0..NE - 1 {
        m[i + 1] += a[i]
    }
    let m = emul(chi, &m);
    std::array::from_fn(|i| if i == 0 { v } else { m[i - 1] })
}

/// The note commitment y = M + (V, chi*m_1 + chi^2*m_2) as NY words, for mask m, value word
/// v = gamma^amount, address a and challenge chi.
pub fn rowy(m: &[u64], v: u64, a: &[u64], chi: &[u64]) -> Vec<u64> {
    let f = |x: &[u64]| x.iter().map(|x| bk(*x)).collect::<Vec<_>>();
    tag(bk(v), &f(a), &f(chi)).iter().zip(m).map(|(t, m)| un(*t)[0].0 ^ m).collect()
}
