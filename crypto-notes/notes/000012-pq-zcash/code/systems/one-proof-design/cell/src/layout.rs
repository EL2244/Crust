//! The circuit file and witnesses: 34 words a block, from the counter on, in the format of shared/flat-proof.
//! The signature checks are copies of one set of rows, on interleaved blocks from the block tb on.
//! The relation is first recorded with room to spare. A free word that is only copied into a hash or adder input takes that input's place; the others move to unused words.
use crate::{relation::*, values::ID};
use prover::{block::*, circuit::*, field::F};
pub const WORDS: usize = 34; const END: usize = J_IO + WORDS;
pub type Row = Vec<(u32, F)>;
pub struct Layout { pub p: Params, pub blocks: usize, sh: Shape, lent: usize, tb: usize, k: usize,
    /** repeated rows, then single rows; sections 0-2 a b = c, 3 linear, 8, 16-23, 24-31 sums of eight products */ pub rows: [Vec<Vec<Row>>; 2],
    /** columns in the order of allocation */ pub order: Vec<u32>, src: Vec<u32>, no_adder: Vec<usize>, idle: Vec<usize>, pub n: Count, /** unused words below tb, and in each copy */ pub spare: [usize; 2] }
fn run(c: &mut Cx, p: &Params, tb: usize, w: &Wit) -> [u64; 4] { c.id = ID; if p.r > 0 { c.parallel(tb, p.r); } let it = relation(c, p, w); base::failed(); it }
impl Layout {
    pub fn new(p: &Params, blocks: usize) -> Layout { let nb = lg(blocks) + 1; let sh = Shape::parse(&format!("{nb},56,1,0,0,1,{},6,{},2,0", 4 * blocks, nb + 1));
        let (lent, tb, k) = match p.part { Part::Whole => (if p.r == 4 { 20 } else { 32 }, 64, p.r), Part::Authority => (8, 16, p.r), Part::Value => (blocks, blocks, 1) }; assert!(blocks % k == 0);
        ORDER.set(Some(vec![])); let mut c = Cx::new(Mode::Setup, &sh); run(&mut c, p, tb, &Wit::default()); let n = c.n.clone(); let ci = c.finish().1.unwrap(); let ord = ORDER.take().unwrap();
        let (one, col) = (sh.one(), |b: usize, j: usize| (b << 8 | j) as u32); let mut used = vec![false; blocks << 8]; used[one as usize] = true; for &c in &ord { used[c as usize] = true; }
        let (m, moved) = ([&ci.rep, &ci.top], |c: u32| c as usize >> 8 >= tb);
        let mut lin = m.map(|m| -> Vec<Vec<(u32, u64)>> { (0..m[3].ptr.len()).flat_map(|r| { let r = m[3].row(r); (0..3).map(move |q| r.iter().filter(|e| e.1 .0[q] != 0).map(|e| (e.0, e.1 .0[q])).collect()) }).filter(|r: &Vec<_>| !r.is_empty()).collect() });
        // blocks whose control word is a constant with no selector: their four selected words are free
        let mut plain = vec![false; blocks]; for r in lin.iter().flatten() { if r.len() == 2 && r[0].0 == one && r[1].0 as usize & 255 == J_LF && r[0].1 >> CTL == 1 { plain[r[1].0 as usize >> 8] = true; } }
        let free = |c: u32| { let j = c as usize & 255; j >= J_AUX || (J_CUR..J_OUT).contains(&j) && plain[c as usize >> 8] };
        // the map is made for the blocks below tb and for copy 0, and the other copies follow it
        let mut to: Vec<u32> = (0..blocks as u32 * 256).collect();
        for (t, l) in lin.iter_mut().enumerate() { l.retain(|r| { if r.len() == 2 && r[0].1 == 1 && r[1].1 == 1 && r.iter().all(|e| moved(e.0) == (t == 0)) { for (a, b) in [(r[0].0, r[1].0), (r[1].0, r[0].0)] {
            if free(a) && to[a as usize] == a && !free(b) && b as usize & 255 >= J_M && b != one { to[a as usize] = b; used[a as usize] = false; return false; } } } true }); }
        let room = |b: usize| -> Vec<u32> { let (hash, add) = (used[col(b, J_LF) as usize], used[col(b, J_C) as usize]);
            (J_AUX..END).chain((J_CUR..J_OUT).filter(|_| plain[b] || !hash)).chain((J_X..J_C).filter(|_| !add)).chain((J_M..J_CUR).chain([J_T]).filter(|_| !hash)).map(|j| col(b, j)).filter(|&c| !used[c as usize]).collect() };
        // the blocks lent..tb hold single calls, and lend their last seven words to the copies
        let shared = |c: u32| (lent..tb).contains(&(c as usize >> 8)) && c as usize & 255 >= J_AUX;
        let mut slots: [Vec<u32>; 2] = [(0..tb).rev().flat_map(room).filter(|&c| !shared(c)).collect(), (lent..tb).step_by(k).flat_map(|b| (J_AUX..END).map(move |j| col(b, j))).chain((tb..blocks).step_by(k).rev().flat_map(room)).collect()];
        assert!(ci.rep.iter().flat_map(|s| &s.ent).all(|e| moved(e.0) || (e.0 as usize >> 8) < lent && (e.0 as usize & 255) < J_AUX));
        let copy = |c: u32| if moved(c) { (c as usize >> 8) % k } else { 0 };
        for &c in &ord { if copy(c) == 0 && (c as usize & 255 >= END || shared(c)) && to[c as usize] == c { to[c as usize] = slots[moved(c) as usize].pop().expect("out of words"); } }
        let to = |c: u32| { let y = 256 * copy(c) as u32; to[(c - y) as usize] + y };
        let norm = |mut v: Row| { for e in &mut v { e.0 = to(e.0); } v.sort_by_key(|e| e.0); let mut o: Row = vec![]; for e in v { match o.last_mut() { Some(l) if l.0 == e.0 => l.1 += e.1, _ => o.push(e) } } o.retain(|e| !e.1.is_zero()); o };
        let rows = [0, 1].map(|t| { let mut r: Vec<Vec<Row>> = m[t].iter().map(|s| (0..s.ptr.len()).map(|r| norm(s.row(r).to_vec())).collect()).collect();
            r[3] = lin[t].chunks(3).map(|g| norm(g.iter().enumerate().flat_map(|(q, r)| r.iter().map(move |e| (e.0, F(std::array::from_fn(|i| if i == q { e.1 } else { 0 }))))).collect())).collect(); r });
        // compact witnesses hold the blocks below tb, then copy by copy
        let (st, mut src, mut order, mut seen) = (sh.words() - J_IO, vec![u32::MAX; blocks * WORDS], vec![], vec![false; blocks << 8]);
        for &c in [one].iter().chain(&ord) { let (t, b) = (to(c) as usize, c as usize >> 8); let b = if moved(c) { tb + b % k * ((blocks - tb) / k) + (b - tb) / k } else { b };
            src[(t >> 8) * WORDS + (t & 255) - J_IO] = (b * st + (c as usize & 255) - J_IO) as u32; if !seen[t] && c != one { order.push(t as u32); } seen[t] = true; }
        let without = |j: usize| (0..blocks).filter(|&b| !used[col(b, j) as usize]).collect();
        let l = Layout { p: *p, blocks, sh, lent, tb, k, rows, order, src, no_adder: without(J_C), idle: without(J_LF), n, spare: slots.map(|s| s.len()) };
        assert!(l.count(S_DC) <= 4 * blocks && l.count(0) <= 4 * blocks && l.count(3) <= 8 * blocks, "more glue than four sums, four products and eight linear rows a block"); l }
    /// rows of section s, with the copies counted
    pub fn count(&self, s: usize) -> usize { self.rows[0][s].len() * self.k + self.rows[1][s].len() }
    pub fn file(&self) -> Vec<u64> { let b = self.blocks as u64; let mut o = vec![ID, 0, b, WORDS as u64, self.k.trailing_zeros() as u64, self.lent as u64, 1, b];
        for s in self.rows.iter().flatten() { o.extend([s.len() as u64, s.iter().map(|r| r.len() as u64).sum()]); let mut n = 0; for r in s { n += r.len() as u64; o.push(n); } for e in s.iter().flatten() { o.push(e.0 as u64); o.extend(e.1 .0); } } o }
    /// Writes blocks * 34 words, with every word that a block derives from its inputs. Returns the item if the witness is valid. buf is scratch space, empty at first.
    pub fn witness(&self, w: &Wit, out: &mut [u64], buf: &mut Vec<u64>) -> Option<[u64; 4]> { let mut c = Cx::compact(&self.sh, std::mem::take(buf)); let it = run(&mut c, &self.p, self.tb, w); let t = c.finish().0;
        for (o, &s) in out.iter_mut().zip(&self.src) { *o = if s == u32::MAX { 0 } else { t.w[s as usize] }; }
        for &b in &self.no_adder { let z = &mut out[b * WORDS..][..WORDS]; let (x, y) = (z[J_X - J_IO], z[J_Y - J_IO]); let (s, k) = x.overflowing_add(y); z[J_C - J_IO..J_AUX - J_IO].copy_from_slice(&[s ^ x ^ y, k as u64, x & y]); }
        for &b in &self.idle { let (mut z, mut a) = ([0; 256], [[0; RW]; 2]); z[J_IO..END].copy_from_slice(&out[b * WORDS..][..WORDS]); let [p, q] = &mut a; trace(&mut z, p, q); out[b * WORDS..][..WORDS].copy_from_slice(&z[J_IO..END]); }
        *buf = t.w; t.ok.then_some(it) }
}
