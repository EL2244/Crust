//! The machine, and the direct construction of large constants.
use crate::{code::*, heap::*, num, olean::*, prim, simp::Simp, term::*};
pub static mut STEPS: u64 = 0;
pub static mut NOW: *const Fun = std::ptr::null(); // for the profile
impl Gen {
    /// Applies a function value to arguments, all owned; sp is free stack.
    pub fn apply(&mut self, mut f: V, mut a: &[V], sp: *mut V) -> V {
        loop {
            if is(f, BOT) {
                return f;
            }
            assert!(is(f, CLOS));
            let kept = h(f).tag as usize;
            let id = *w(f, 0);
            let need = self.funs[id].arity - kept;
            if a.len() < need {
                let c = cell(CLOS, (kept + a.len()) as u16, 0, 1 + kept + a.len());
                *w(c, 0) = id;
                for i in 0..kept {
                    *w(c, 1 + i) = inc(*w(f, 1 + i));
                }
                for (i, &x) in a.iter().enumerate() {
                    *w(c, 1 + kept + i) = x;
                }
                dec(f);
                return c;
            }
            unsafe {
                for i in 0..kept {
                    *sp.add(3 + i) = inc(*w(f, 1 + i));
                }
                for i in 0..need {
                    *sp.add(3 + kept + i) = a[i];
                }
            }
            dec(f);
            f = self.enter(id as u32, sp);
            a = &a[need..];
            if a.is_empty() {
                return f;
            }
        }
    }
    fn force(&mut self, t: V, sp: *mut V) {
        let (n, id) = (h(t).tag as usize, *w(t, 0));
        h(t).kind = DONE;
        *w(t, 0) = self.consts[1];
        unsafe {
            for i in 0..n {
                *sp.add(3 + i) = *w(t, 1 + i);
            }
        }
        *w(t, 0) = self.enter(id as u32, sp);
    }
    pub fn once(&mut self, f: u32, sp: *mut V) -> V {
        if self.funs[f as usize].value == 0 {
            let data = match self.funs[f as usize].src {
                Src::Inst(c, ref a) if a.is_empty() && is_data(&mut self.s, c) => Some(body(&self.s.tm, c)),
                _ => None,
            };
            let v = match data {
                Some(e) => {
                    self.funs[f as usize].src = Src::Done;
                    self.build(e, &mut Map::default(), sp)
                }
                None => self.enter(f, sp),
            };
            self.funs[f as usize].value = v;
        }
        inc(self.funs[f as usize].value)
    }
    /// A closed term made mostly of constructors.
    fn build(&mut self, mut e: O, memo: &mut Map<O, V>, sp: *mut V) -> V {
        let (mut first, mut hole) = (0, std::ptr::null_mut::<V>()); // the last field is filled in by the loop
        loop {
            let mut next = None;
            let v = if let Some(&v) = memo.get(&e) {
                inc(v)
            } else if tag(e) == 9 {
                self.s.tm.literal(e)
            } else {
                let (f, a) = spine(e);
                let head = if tag(f) == 4 { Some(self.s.tm.sig(f)) } else { None };
                let v = match head.map(|(c, s)| (c, self.s.tm.info(c), s)) {
                    Some((_, i, s))
                        if tag(i) == 6 && a.len() == s.gone.len() && !s.void[0] && {
                            let t = self.s.tm.id(fld(fld(i, 0), 1));
                            matches!(self.s.tm.ind(t).kind, Kind::Plain | Kind::Wrap)
                        } =>
                    {
                        let t = self.s.tm.id(fld(fld(i, 0), 1));
                        let (d, k) = (self.s.tm.ind(t), num_at(i, 2));
                        let mut kept: Vec<O> = a[num_at(i, 3)..].iter().zip(&d.keep[k]).filter(|p| *p.1).map(|p| *p.0).collect();
                        if d.kind == Kind::Wrap {
                            e = kept[0];
                            continue;
                        }
                        next = kept.pop();
                        let mut fs: Vec<V> = kept.into_iter().map(|x| self.build(x, memo, sp)).collect();
                        if next.is_some() {
                            fs.push(imm(0));
                        }
                        ctor(k, &fs)
                    }
                    Some((c, i, s))
                        if tag(i) == 1
                            && !s.void[0]
                            && a.len() >= self.s.arity(c)
                            && (plain(e, 40) || ["List.append", "List.toArray"].contains(&&*name(cv(i, 0)))) =>
                    {
                        let none = self.s.tm.none();
                        let keep = |j: usize| s.gone.get(j) != Some(&true);
                        let f = self.instance(c, (0..a.len()).map(|j| if keep(j) { None } else { Some(none.clone()) }).collect());
                        let vs: Vec<V> = (0..a.len()).filter(|&j| keep(j)).map(|j| self.build(a[j], memo, sp)).collect();
                        if vs.is_empty() {
                            self.once(f, sp)
                        } else {
                            for (j, &x) in vs.iter().enumerate() {
                                unsafe {
                                    *sp.add(3 + j) = x;
                                }
                            }
                            self.enter(f, sp)
                        }
                    }
                    _ => {
                        let t = self.s.tm.closed_term(e);
                        let t = self.s.passes(t);
                        let f = self.fun(0, Src::Open(t), "part of a constant".into());
                        self.once(f, sp)
                    }
                };
                memo.insert(e, inc(v));
                v
            };
            if hole.is_null() {
                first = v
            } else {
                unsafe { *hole = v }
            }
            match next {
                Some(x) => {
                    hole = w(v, h(v).n as usize - 1);
                    e = x
                }
                None => return first,
            }
        }
    }
    /// Runs a function whose arguments lie at sp + 3.
    pub fn enter(&mut self, f: u32, sp: *mut V) -> V {
        unsafe {
            let mut bp = sp.add(3);
            *sp = 0;
            let (mut fun, mut pc): (*const Fun, *const Ins);
            macro_rules! start {
                ($f:expr) => {{
                    let f = $f;
                    fun = &**self.funs.get_unchecked(f as usize);
                    if (*fun).code.is_null() {
                        self.compile(f);
                    }
                    (*(fun as *mut Fun)).calls += 1;
                    std::ptr::write_volatile(&raw mut NOW, fun);
                    pc = (*fun).code;
                }};
            }
            macro_rules! peek {
                ($o:expr) => {{
                    let o = $o;
                    if o & 2 != 0 {
                        *self.consts.get_unchecked((o >> 2) as usize)
                    } else {
                        let v = *bp.add((o >> 2) as usize);
                        debug_assert!(is_imm(v) || h(v).rc != 0);
                        v
                    }
                }};
            }
            macro_rules! take {
                ($o:expr) => {{
                    let o = $o;
                    let v = peek!(o);
                    if o & 1 != 0 {
                        inc(v)
                    } else {
                        v
                    }
                }};
            }
            macro_rules! done {
                ($o:expr, $v:expr) => {
                    if $o & 3 == 0 {
                        dec($v)
                    }
                };
            }
            macro_rules! goto {
                ($i:expr, $k:expr) => {
                    pc = (*fun).code.add(*(*fun).ops.add($i.c as usize + $k) as usize)
                };
            }
            macro_rules! ret {
                ($v:expr) => {{
                    let v = $v;
                    let back = *bp.sub(3) as *const Ins;
                    if back.is_null() {
                        return v;
                    }
                    fun = *bp.sub(2) as *const Fun;
                    std::ptr::write_volatile(&raw mut NOW, fun);
                    bp = *bp.sub(1) as *mut V;
                    pc = back;
                    *bp.add((*back.sub(1)).d as usize) = v;
                }};
            }
            macro_rules! test { ($i:expr, $op:tt) => {{ let (a, b) = (peek!($i.a), peek!($i.b));
            if a & b & 1 == 1 { goto!($i, ((a as i64) $op (b as i64)) as usize) }
            else { let r = prim::run($i.p, a, b, 1); if is_imm(r) { goto!($i, val(r) as usize) } else { *bp.add($i.d as usize) = r; goto!($i, 2) } } }} }
            start!(f);
            loop {
                let i = &*pc;
                pc = pc.add(1);
                let d = bp.add(i.d as usize);
                match i.op {
                    Op::Mov => *d = take!(i.a),
                    Op::Drop => dec(*bp.add(i.a as usize)),
                    Op::Ret => ret!(take!(i.a)),
                    Op::Jump => pc = (*fun).code.add(i.a as usize),
                    Op::Make => {
                        let n = i.n as usize;
                        let (v, l) = (cell(CTOR, i.a as u16, n as u8, n), (*fun).ops.add(i.b as usize));
                        for j in 0..n {
                            *w(v, j) = take!(*l.add(j));
                        }
                        *d = v
                    }
                    Op::Field => {
                        let s = peek!(i.a);
                        if is(s, CTOR) {
                            debug_assert!(i.n < h(s).n as u16);
                            *d = inc(*w(s, i.n as usize));
                            done!(i.a, s)
                        } else {
                            assert!(is(s, BOT));
                            *d = s
                        }
                    }
                    Op::Look => {
                        let s = peek!(i.a);
                        assert!(is(s, CTOR) && i.n < h(s).n as u16 || is(s, BOT));
                        *d = if is(s, CTOR) { *w(s, i.n as usize) } else { s }
                    }
                    Op::Unpack => {
                        let (s, mut to) = (*bp.add(i.a as usize), d);
                        debug_assert!(is(s, CTOR) && h(s).n as u16 == i.n);
                        if h(s).rc == 1 {
                            for j in 0..i.n as usize {
                                let x = *w(s, j);
                                if i.b >> j & 1 == 1 {
                                    *to = x;
                                    to = to.add(1)
                                } else {
                                    dec(x)
                                }
                            }
                            release(s, i.n as usize)
                        } else {
                            h(s).rc -= 1;
                            let mut m = i.b;
                            while m != 0 {
                                *to = inc(*w(s, m.trailing_zeros() as usize));
                                to = to.add(1);
                                m &= m - 1
                            }
                        }
                    }
                    Op::Switch => {
                        let s = *bp.add(i.a as usize);
                        let k = if is_imm(s) {
                            val(s) as usize
                        } else if h(s).kind == CTOR {
                            h(s).tag as usize
                        } else {
                            usize::MAX
                        };
                        let k = if k < i.n as usize {
                            k
                        } else {
                            assert!(is(s, BOT));
                            i.n as usize
                        };
                        goto!(i, k)
                    }
                    Op::IfZero => {
                        let s = *bp.add(i.a as usize);
                        assert!(is_imm(s) || is(s, BIG) || is(s, BOT));
                        goto!(
                            i,
                            if s == imm(0) {
                                0
                            } else if is(s, BOT) {
                                2
                            } else {
                                1
                            }
                        )
                    }
                    Op::IfNeg => {
                        let s = *bp.add(i.a as usize);
                        goto!(i, if is(s, BOT) { 2 } else { num::is_neg(s) as usize })
                    }
                    Op::IfEq => test!(i, ==),
                    Op::IfLe => test!(i, <=),
                    Op::IfLt => test!(i, <),
                    Op::Call => {
                        let (nb, l) = (bp.add(i.c as usize + 3), (*fun).ops.add(i.b as usize));
                        for j in 0..i.n as usize {
                            *nb.add(j) = take!(*l.add(j));
                        }
                        *nb.sub(3) = pc as usize;
                        *nb.sub(2) = fun as usize;
                        *nb.sub(1) = bp as usize;
                        bp = nb;
                        STEPS += 1;
                        start!(i.a)
                    }
                    Op::Tail => {
                        let (t, l, n) = (bp.add((*fun).frame.max(i.n as usize)), (*fun).ops.add(i.b as usize), i.n as usize);
                        for j in 0..n {
                            *t.add(j) = take!(*l.add(j));
                        }
                        for j in 0..n {
                            *bp.add(j) = *t.add(j);
                        }
                        STEPS += 1;
                        start!(i.a)
                    }
                    Op::Again => {
                        let (t, l, n) = (bp.add((*fun).frame), (*fun).ops.add(i.b as usize), i.n as usize);
                        for j in 0..n {
                            *t.add(j) = take!(*l.add(2 * j + 1));
                        }
                        for j in 0..n {
                            *bp.add(*l.add(2 * j) as usize) = *t.add(j);
                        }
                        pc = (*fun).code
                    }
                    Op::Apply | Op::TailApply => {
                        let (l, n) = ((*fun).ops.add(i.b as usize), i.n as usize);
                        let t = bp.add((*fun).frame);
                        STEPS += 1;
                        for j in 0..=n {
                            *t.add(j) = take!(*l.add(j));
                        }
                        let f = *t.add(n);
                        if is(f, CLOS) && self.funs.get_unchecked(*w(f, 0)).arity == h(f).tag as usize + n {
                            let (kept, id) = (h(f).tag as usize, *w(f, 0));
                            let nb = if i.op == Op::Apply { t.add(n + 4) } else { bp };
                            std::ptr::copy(t, nb.add(kept), n);
                            if h(f).rc == 1 {
                                for j in 0..kept {
                                    *nb.add(j) = *w(f, 1 + j);
                                }
                                release(f, 1 + kept)
                            } else {
                                for j in 0..kept {
                                    *nb.add(j) = inc(*w(f, 1 + j));
                                }
                                h(f).rc -= 1
                            }
                            if i.op == Op::Apply {
                                *nb.sub(3) = pc as usize;
                                *nb.sub(2) = fun as usize;
                                *nb.sub(1) = bp as usize;
                                bp = nb;
                            }
                            start!(id as u32)
                        } else {
                            let v = self.apply(f, std::slice::from_raw_parts(t, n), t.add(n + 1));
                            if i.op == Op::Apply {
                                *d = v
                            } else {
                                ret!(v)
                            }
                        }
                    }
                    Op::Close | Op::Delay => {
                        let n = i.n as usize;
                        let (v, l) = (cell(if i.op == Op::Close { CLOS } else { THUNK }, i.n, 0, 1 + n), (*fun).ops.add(i.b as usize));
                        *w(v, 0) = i.a as usize;
                        for j in 0..n {
                            *w(v, 1 + j) = take!(*l.add(j));
                        }
                        *d = v
                    }
                    Op::Force => {
                        let t = peek!(i.a);
                        if is(t, THUNK) {
                            self.force(t, bp.add(i.c as usize));
                        }
                        if is(t, DONE) {
                            *d = inc(*w(t, 0));
                            done!(i.a, t)
                        } else {
                            *d = take!(i.a)
                        }
                    }
                    Op::Once => {
                        let v = self.funs.get_unchecked(i.a as usize).value;
                        *d = if v != 0 { inc(v) } else { self.once(i.a, bp.add(i.c as usize)) }
                    }
                    Op::Add | Op::Sub | Op::Prim2 => {
                        let (a, b) = (peek!(i.a), peek!(i.b));
                        if a & b & 1 == 1 {
                            let (x, y) = (val(a), val(b));
                            let fits = |r: i64| r >= -(1 << 62) && r < 1 << 62;
                            let r = match i.p {
                                prim::ADD | prim::IADD => x + y,
                                prim::SUB => (x - y).max(0),
                                prim::ISUB => x - y,
                                prim::LAND => x & y,
                                prim::LOR => x | y,
                                prim::XOR => x ^ y,
                                prim::BEQ | prim::IEQ => (x == y) as i64,
                                prim::BLE | prim::ILE => (x <= y) as i64,
                                prim::BLT | prim::ILT => (x < y) as i64,
                                prim::SHR if y < 63 => x >> y,
                                prim::LOW if y < 62 => x & ((1 << y) - 1),
                                prim::MUL | prim::IMUL => x.checked_mul(y).unwrap_or(i64::MAX),
                                prim::DIV if y > 0 => x / y,
                                prim::MOD if y > 0 => x % y,
                                _ => i64::MAX,
                            };
                            if fits(r) {
                                *d = imm(r);
                                continue;
                            }
                        }
                        let r = prim::run(i.p, a, b, 1);
                        done!(i.a, a);
                        done!(i.b, b);
                        *d = r
                    }
                    Op::Get => {
                        let (a, b) = (peek!(i.a), peek!(i.b));
                        let r = if is(a, ARR) && is_imm(b) { inc(items(a)[val(b) as usize]) } else { prim::run(i.p, a, b, 1) };
                        done!(i.a, a);
                        *d = r
                    }
                    Op::Prim => {
                        let get = |o: u32, j: u32| if i.n >> j & 1 == 1 { take!(o) } else { peek!(o) };
                        let (a, b, c) = (get(i.a, 0), get(i.b, 1), get(i.c, 2));
                        let r = prim::run(i.p, a, b, c);
                        if i.n & 1 == 0 {
                            done!(i.a, a)
                        }
                        if i.n & 2 == 0 {
                            done!(i.b, b)
                        }
                        if i.n & 4 == 0 {
                            done!(i.c, c)
                        }
                        *d = r
                    }
                }
            }
        }
    }
}
fn body(tm: &Terms, c: u32) -> O {
    match tm.source[c as usize] {
        Source::Closed(e) => e,
        Source::Named(o) => fld(fld(o, 0), 1),
    }
}
/// At most n nodes, all of them applications, constants and literals.
fn plain(e: O, n: usize) -> bool {
    fn go(e: O, n: &mut usize) -> bool {
        if *n == 0 {
            return false;
        }
        *n -= 1;
        match tag(e) {
            5 => go(fld(e, 0), n) && go(fld(e, 1), n),
            4 | 9 => true,
            _ => false,
        }
    }
    go(e, &mut { n })
}
/// A large constant that begins with a constructor.
pub fn is_data(s: &mut Simp, c: u32) -> bool {
    if let Some(&b) = s.data.get(&c) {
        return b;
    }
    let ok = match s.tm.source[c as usize] {
        Source::Named(o) => tag(o) == 1,
        _ => true,
    } && {
        let e = body(&s.tm, c);
        let (f, a) = spine(e);
        fn count(e: O, n: &mut usize) {
            if *n > 0 {
                *n -= 1;
                if tag(e) == 5 {
                    count(fld(e, 0), n);
                    count(fld(e, 1), n)
                }
            }
        }
        let mut n = 300;
        count(e, &mut n);
        n == 0 && tag(f) == 4 && {
            let k = s.tm.id(fld(f, 0));
            a.len() == s.tm.sig_of(k, &[]).gone.len() && (tag(s.tm.info(k)) == 6 || ["List.append", "List.toArray"].contains(&&*s.tm.name_of(k)))
        }
    };
    s.data.insert(c, ok);
    ok
}
