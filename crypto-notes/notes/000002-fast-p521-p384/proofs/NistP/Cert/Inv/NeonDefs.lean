import NistP.Arith.Lanes
import NistP.Arith.Spec
import NistP.Word.Norm
/-!
# The inversion in NEON lanes, as word functions

The program in its parts, one lane a word.  Word functions read from assembly are compared
with `main` (`Word.sameFn`), whatever the order of their instructions.  A state is `F, x, y`, the waiting matrix
(`u, q` low and high, `v, r` low and high), and `f, g, d, e` in `n` limbs of 30 bits.
-/
namespace NistP.Cert.Inv.Neon
open Isa NistP.Arith

structure Shape where
  m : Nat
  bits : Nat
  passes : Nat
  deriving Repr

def Shape.n (p : Shape) : Nat := p.bits / 30 + 1
def Shape.w (p : Shape) : Nat := (p.bits + 63) / 64
def Shape.k (p : Shape) : Nat := 11 + 4 * p.n
def Shape.last (p : Shape) : Nat := (p.n + 1) / 2
def Shape.full (p : Shape) : Nat := p.bits / 64 + 1
def Shape.cut (p : Shape) : Nat := p.bits - 60 * (p.last - 1)
def Shape.delta (p : Shape) : Nat := 2 ^ p.bits - p.m

def sparse : Nat → Int → List Int
  | 0, _ => []
  | n + 1, x => let d := (x + 2 ^ 29) % 2 ^ 30 - 2 ^ 29; d :: sparse n ((x - d) / 2 ^ 30)

/-- The modulus in limbs near zero. -/
def Shape.digits (p : Shape) : List Int :=
  (sparse p.n (p.m - 2 ^ p.bits)).modify (p.n - 1) (· + 2 ^ (p.bits - 30 * (p.n - 1)))

/-- `-1 / m` modulo `2 ^ k`, `k ≤ 64`. -/
def negInv (m k : Nat) : Nat := (2 ^ k - Nat.repeat (fun x => x * (2 ^ 64 + 2 - m * x % 2 ^ 64) % 2 ^ 64) 6 1 % 2 ^ k) % 2 ^ k

/-! ## Writing functions -/

abbrev B := StateM (Nat × List Stmt)

def put (s : Stmt) : B Nat := fun (i, l) => (i, (i + s.width, s :: l))
def op (o : Op) (a b : Atom) (c : Atom := .c 0) : B Atom := .n <$> put (.op o a b c)
def cat (l : List Slice) : B Atom := .n <$> put (.cat l)
def nodes (i k : Nat) : List Atom := (List.range k).map fun j => .n (i + j)
def mk (k : Nat) (m : (Nat → Atom) → B (List Atom)) : Fn := let r := m .n (k, []); ⟨k, r.2.2.reverse, r.1⟩

def num (x : Int) : Atom := .c (BitVec.ofInt 64 x)
def bits (a : Atom) (lo len : Nat) : B Atom := cat [⟨a, lo, len⟩]
def up (a : Atom) (k len : Nat) : B Atom := cat [⟨.c 0, 0, k⟩, ⟨a, 0, len⟩]
def t32 (a : Atom) : B Atom := bits a 0 32
def s32 (a : Atom) : B Atom := op (.sext 32) a (.c 0)
def asr (a : Atom) (k : Nat) : B Atom := do op (.sext (64 - k)) (← bits a k (64 - k)) (.c 0)
def isZero (a : Atom) : B Atom := op .ltu a (.c 1)
def bit (a : Atom) (k : Nat) : B Atom := do isZero (← op .eqz (← cat [⟨.c 0, 0, k⟩, ⟨a, k, 1⟩]) (.c 0))
def mul32 (a b : Atom) : B Atom := do op .mul (← t32 a) (← t32 b)
def dot (a x b y : Atom) : B Atom := do op .add (← op .mul a x) (← op .mul b y)

/-! ## Steps -/

/-- Step `k` on `F, G, y` and the counter before; `kind` 0 is the first of a group, 2 the last. -/
def step (k kind : Nat) : Fn := mk 4 fun x => do
  let (F, G, y) := (x 0, x 1, x 2)
  let o := if k % 3 = 2 then Op.add else .sub
  let t ← bit G (if k % 2 = 1 then 1 else 2)
  let H ← if kind = 0 then cat [⟨G, 2, 30⟩, ⟨.c 0x80000000, 0, 32⟩] else if kind = 2 then do op .add (← op .sar G (.c 1)) (.c 0x40000000)
    else asr G (if k % 2 = 1 then 1 else 2)
  let P ← if k % 2 = 1 then do op o G (← up F 1 63) else op o H F
  let F ← if kind = 2 then op .add F (.c 0x40000000) else pure F
  let G' ← op .mux t P (if k % 2 = 1 then G else H)
  let N ← op .mux t (← bits y 63 1) (.c (if k % 3 = 0 then 0 else 1))
  let V ← op .mux t (← op (.ovfSub 64) y (.c 0)) (.c 0)
  let ge ← isZero (← op .xor N V)
  let swap ← if k % 3 = 0 then do isZero (← op .and (← isZero (← op .mux t (← op .eqz y (.c 0)) (.c 0))) ge) else pure ge
  let F' ← op .mux swap H F
  let y' ← if k % 3 = 0 then do op .mux swap y (← op .sub (.c 0) y) else if k % 3 = 1 then do op .mux swap (x 3) (← op .add y (.c 1))
    else do op .mux swap y (← op .xor y (.c (-1)))
  pure [F', G', y', y]

def chained (k : Nat) : List Nat → Nat → List Atom → List Stmt
  | [], _, _ => []
  | id :: r, i, cur => .app id cur k :: chained k r (i + k) (nodes i k)

def groupIds : List Nat := (List.range 30).map fun k => if k = 0 then 6 else if k = 29 then 7 else k % 6

def group : Fn := ⟨3, chained 4 groupIds 3 [.n 0, .n 1, .n 2, .c 0], nodes (3 + 4 * 29) 3⟩

/-! ## Between the groups -/

def ratio : Fn := mk 2 fun x => do
  let j ← op .xor (← cat [⟨← mul32 (x 0) (.c 3), 0, 32⟩, ⟨← mul32 (x 1) (.c 3), 0, 32⟩]) (.c 0x200000002)
  let newton := fun (t : Atom × Atom) => do
    let a ← op .sub (.c 2) (← t32 t.1)
    pure (← mul32 t.1 a, ← mul32 t.2 a)
  let t ← newton (← newton (← newton (← mul32 (x 0) j, ← mul32 (x 1) j)))
  pure [← t32 t.2]

def correction : Fn := mk 3 fun x => do pure [← op .sub (← t32 (x 1)) (← mul32 (x 0) (x 2))]

def joint : Fn := mk 3 fun x => do
  let (F, G, c) := (x 0, x 1, x 2)
  let r ← asr (← op .add G (.c 0x100000000)) 33
  let v ← asr F 31
  let g ← op .add (← op .mul (← t32 r) (← up c 2 30)) (← t32 G)
  let u ← op .add (← mul32 v c) (← t32 F)
  pure [← bits u 0 30, ← t32 g, v, r]

/-- `F, G, v, r, f0` and the ratio. -/
def column : Fn := mk 6 fun x => do
  let one := fun (a b : Atom) (k : Nat) => do op .sub (← t32 (← op .mul (← t32 a) (← up (x 4) k (32 - k)))) (← mul32 b (x 5))
  pure [← one (x 0) (x 2) 30, ← one (x 1) (x 3) 28]

/-- `f0, g0, u, q, v, r, f1, g1, f2, g2` -/
def middle : Fn := mk 10 fun x => do
  let one := fun (a b : Atom) => do
    let (s, t) := (← s32 a, ← s32 b)
    let e ← op .add (← dot s (x 6) t (x 7)) (← op .sar (← dot s (x 0) t (x 1)) (.c 30))
    op .add (← mul32 b (x 9)) (← t32 (← op .add (← mul32 a (x 8)) (← bits e 30 32)))
  pure [← one (x 2) (x 4), ← one (x 3) (x 5)]

/-- `u, q, v, r` of the first group and of the second. -/
def matrix : Fn := mk 8 fun x => do
  let one := fun (a b : Atom) => do
    let s ← dot (← s32 (x 4)) (← s32 a) (← s32 (x 6)) (← s32 b)
    let t ← dot (← s32 (x 5)) (← s32 a) (← s32 (x 7)) (← s32 b)
    pure [← bits s 0 30, ← bits t 0 30, ← s32 (← bits s 30 32), ← s32 (← bits t 30 32)]
  pure ((← one (x 0) (x 1)) ++ (← one (x 2) (x 3)))

/-- `F, x, y`, words that end in limb 1 of `f` and `g`, and their limbs 1 and 2. -/
def short : Fn where
  nIn := 9
  body := [.cat [⟨.n 1, 2, 30⟩], .app 8 [.n 0, .n 1, .n 2] 3, .app 9 [.n 0, .n 9] 1, .app 10 [.n 3, .n 4, .n 13] 1,
    .app 11 [.n 10, .n 11, .n 14] 4, .app 8 [.n 15, .n 16, .n 12] 3, .app 12 [.n 10, .n 11, .n 17, .n 18, .n 0, .n 13] 2,
    .cat [⟨.n 16, 2, 30⟩], .app 9 [.n 15, .n 24] 1, .app 13 [.n 0, .n 9, .n 22, .n 23, .n 17, .n 18, .n 5, .n 6, .n 7, .n 8] 2,
    .app 10 [.n 26, .n 27, .n 25] 1, .app 11 [.n 19, .n 20, .n 28] 4, .app 12 [.n 19, .n 20, .n 31, .n 32, .n 15, .n 25] 2,
    .app 14 [.n 22, .n 23, .n 17, .n 18, .n 33, .n 34, .n 31, .n 32] 8]
  outs := [.n 29, .n 30, .n 21] ++ nodes 35 8

/-! ## Long numbers -/

def total : List (Atom × Atom) → Option Atom → B Atom
  | [], acc => pure (acc.getD (.c 0))
  | (a, b) :: r, acc => do
    let t ← op .mul a b
    total r (some (← match acc with | some s => op .add s t | none => pure t))

/-- The sums `S[p]` of one row, and the multipliers of the modulus. -/
def sums (n : Nat) (ds : List Int) (inv : Nat) (lo hi : Atom × Atom) (X Y : Nat → Atom) : Nat → B (List Atom × List Atom)
  | 0 => pure ([], [])
  | p + 1 => do
    let (S, t) ← sums n ds inv lo hi X Y p
    let terms := (if p < n then [(lo.1, X p), (lo.2, Y p)] else []) ++ (if p > 0 then [(hi.1, X (p - 1)), (hi.2, Y (p - 1))] else []) ++
      t.zipIdx.filterMap fun (a, j) => let d := ds.getD (p - j) 0; if d = 0 then none else some (a, num d)
    let acc ← total terms none
    let acc ← match S.getLast? with | some s => do op .add acc (← op .sar s (.c 30)) | none => pure acc
    if ds ≠ [] ∧ p < 2 then
      if inv = 1 then pure (S ++ [acc], t ++ [← bits acc 0 30]) else
      let a ← bits (← mul32 acc (num inv)) 0 30
      pure (S ++ [← op .add acc (← op .mul a (num (ds.headD 0)))], t ++ [a])
    else pure (S ++ [acc], t)

/-- The matrix times two numbers, over 2^60: the new limbs; then for each row `S[3]`, what is dropped, and the multipliers. -/
def update (n : Nat) (ds : List Int) (inv : Nat) : Fn := mk (8 + 2 * n) fun x => do
  let (a, b) := (← s32 (x (7 + n)), ← s32 (x (7 + 2 * n)))
  let X := fun p => if p + 1 = n then a else x (8 + p)
  let Y := fun p => if p + 1 = n then b else x (8 + n + p)
  let row := fun (i : Nat) => do
    let (S, t) ← sums n ds inv (x i, x (4 + i)) (x (2 + i), x (6 + i)) X Y (n + 1)
    let l ← (S.drop 2).mapM (bits · 0 30)
    let z ← if ds ≠ [] ∧ inv = 1 then pure [.c 0, .c 0] else (S.take 2).mapM (bits · 0 30)
    pure (l ++ [← op .sar (S.getLastD (.c 0)) (.c 30)], S.getD 3 (.c 0) :: z ++ [t.getD 0 (.c 0), t.getD 1 (.c 0)])
  let (r, s) := (← row 0, ← row 1)
  pure (r.1 ++ s.1 ++ r.2 ++ s.2)

def pass (n : Nat) : Fn where
  nIn := 11 + 4 * n
  body := [.app 16 (nodes 3 8 ++ nodes 11 (2 * n)) (2 * n + 10), .app 17 (nodes 3 8 ++ nodes (11 + 2 * n) (2 * n)) (2 * n + 10),
    .app 15 (nodes 0 3 ++ [2 * n, 2 * n + 5, 1, n + 1, 2, n + 2].map fun j => .n (11 + 4 * n + j)) 11]
  outs := nodes (31 + 8 * n) 11 ++ nodes (11 + 4 * n) (2 * n) ++ nodes (21 + 6 * n) (2 * n)

/-- The limbs of the input, and four times its low bits. -/
def enter (p : Shape) : Fn := mk p.w fun x => do
  let l ← (List.range p.n).mapM fun i =>
    let (q, s) := (30 * i / 64, 30 * i % 64)
    if s + 30 ≤ 64 ∨ q + 1 = p.w then bits (x q) s (min 30 (64 - s)) else cat [⟨x q, s, 64 - s⟩, ⟨x (q + 1), 0, s - 34⟩]
  pure (l ++ [← up (x 0) 2 30])

def Shape.shift (p : Shape) (j : Nat) : Int :=
  if j = 0 ∨ p.last < j then 0 else
  (32 * p.m / 2 ^ (60 * (j - 1)) : Nat) % 2 ^ (if j = p.last then 120 else 60) + (if j < p.last then 2 ^ 62 else 0) - (if j > 1 then 4 else 0)

def sign : Fn := mk 1 fun x => do pure [← op .or (← op (.sext 1) (← bits (x 0) 1 1) (.c 0)) (.c 1)]

/-- The first row times `d, e` with a sign, in words at bits `60 j`; then what is dropped, and the multipliers.
Inputs: the sign, `u` and `v` low and high, `d`, `e`. -/
def lastRow (p : Shape) : Fn := mk (5 + 2 * p.n) fun x => do
  let n := p.n
  let l ← (List.range (2 * n)).mapM fun i => do s32 (← mul32 (x (5 + i)) (x 0))
  let X := fun (w i : Nat) => l.getD (w * n + i) (.c 0)
  let R ← (List.range (2 * p.last + 2)).mapM fun i =>
    total ((if i < n then [(X 0 i, x 1), (X 1 i, x 3)] else []) ++ if 0 < i ∧ i ≤ n then [(X 0 (i - 1), x 2), (X 1 (i - 1), x 4)] else [])
      (if i % 2 = 0 then some (num (p.shift (i / 2))) else none)
  let c ← op .add (R.getD 0 (.c 0)) (← up (R.getD 1 (.c 0)) 30 34)
  let t ← if negInv p.m 60 = 1 then pure c else op .mul c (num (negInv p.m 60))
  let (t0, t1) := (← bits t 0 30, ← bits t 30 30)
  let R ← R.zipIdx.mapM fun (r, i) =>
    total ([(num (p.digits.getD i 0), t0)] ++ if i > 0 then [(num (p.digits.getD (i - 1) 0), t1)] else []) (some r)
  let L ← (List.range (p.last + 1)).mapM fun j => do
    let u ← if j = 0 then pure (R.getD 0 (.c 0)) else do op .add (R.getD (2 * j) (.c 0)) (← op .sar (R.getD (2 * j - 1) (.c 0)) (.c 30))
    op .add u (← up (R.getD (2 * j + 1) (.c 0)) 30 30)
  let first ← op .add (L.getD 1 (.c 0)) (← asr (L.getD 0 (.c 0)) 60)
  pure (first :: L.drop 2 ++ [← bits (L.getD 0 (.c 0)) 0 60, t0, t1])

def chain : List (Atom × Atom) → Option Atom → B (List Atom)
  | [], _ => pure []
  | (a, b) :: r, c => do
    let s ← match c with | some c => op .adc a b c | none => op .add a b
    let k ← op (.carry 64) a b (c.getD (.c 0))
    pure (s :: (← chain r (some k)))

def Shape.deltas (p : Shape) : List Nat := ((List.range p.w).filter fun i => p.delta / 2 ^ (64 * i) ≠ 0).map fun i => p.delta / 2 ^ (64 * i) % 2 ^ 64

/-- Words of 64 bits, with the part above `2 ^ bits` folded in. -/
def fold (p : Shape) : Fn := mk p.last fun x => do
  let T ← bits (x (p.last - 1)) p.cut (64 - p.cut)
  let top ← bits (x (p.last - 1)) 0 p.cut
  let L := fun k => if k + 1 = p.last then top else x k
  let w ← chain (← (List.range p.full).mapM fun k => do
    let a ← if k = 0 then pure (L 0) else if k < p.last ∧ (k + 1 < p.last ∨ p.cut > 4 * k) then bits (L k) (4 * k) (64 - 4 * k) else pure (.c 0)
    let b ← if k + 1 < p.last then up (L (k + 1)) (60 - 4 * k) (4 + 4 * k) else pure (.c 0)
    pure (a, b)) none
  let lo ← p.deltas.mapM fun (c : Nat) => if c = 1 then pure T else op .mul T (num c)
  let hi ← p.deltas.mapM fun (c : Nat) => if c / 2 ^ 57 = 0 then pure (.c 0) else op .umulh T (num c)
  let add ← if lo.length > 1 then chain ((lo.tail ++ [Atom.c 0]).zip hi) none else pure []
  chain (w.zipIdx.map fun (a, i) => (a, (lo.take 1 ++ add).getD i (.c 0))) none

def plus (p : Shape) : Fn := mk p.full fun x => chain ((List.range p.full).map fun i => (x i, num (p.deltas.getD i 0))) none

/-- The second number without its bit `bits` if that is set, else the first. -/
def choose (b : Nat) : Fn := mk (2 * (b / 64 + 1)) fun x => do
  let full := b / 64 + 1
  let t ← bit (x (2 * full - 1)) (b % 64)
  let top ← bits (x (2 * full - 1)) 0 (b % 64)
  (List.range ((b + 63) / 64)).mapM fun i => op .mux t (if i + 1 = full then top else x (full + i)) (x i)

def limbsOf (x n : Nat) : List Atom := (List.range n).map fun i => num (x / 2 ^ (30 * i) % 2 ^ 30 : Nat)

def Shape.first (p : Shape) : List Atom :=
  [num (p.m % 2 ^ 30 : Nat), .n (p.w + p.n), .c 0, .c 0, .c 0, num (2 ^ 30), .c 0, .c 0, .c 0, .c 0, num (2 ^ 30)] ++
    limbsOf p.m p.n ++ nodes p.w p.n ++ limbsOf 0 p.n ++ limbsOf 1 p.n

/-- Where the last state lies, and what follows it. -/
def Shape.at (p : Shape) : Nat := p.w + p.n + 1 + p.k * (p.passes - 1)
def Shape.after (p : Shape) : Nat := p.at + p.k

def tail (p : Shape) : List Stmt :=
  let a := p.after
  [.app 24 [.n p.at] 1, .app 20 ([.n a, .n (p.at + 3), .n (p.at + 5), .n (p.at + 7), .n (p.at + 9)] ++ nodes (p.at + 11 + 2 * p.n) (2 * p.n)) (p.last + 3),
   .app 21 (nodes (a + 1) p.last) p.full, .app 22 (nodes (a + 4 + p.last) p.full) p.full,
   .app 23 (nodes (a + 4 + p.last) (2 * p.full)) p.w]

def main (p : Shape) : Fn where
  nIn := p.w
  body := .app 19 (nodes 0 p.w) (p.n + 1) :: chained p.k (List.replicate p.passes 18) (p.w + p.n + 1) p.first ++ tail p
  outs := nodes (p.after + 4 + p.last + 2 * p.full) p.w

def table (p : Shape) : List (Option Fn) :=
  ([step 0 1, step 1 1, step 2 1, step 3 1, step 4 1, step 5 1, step 0 0, step 5 2, group, ratio, correction, joint, column, middle, matrix, short,
    update p.n [] 1, update p.n p.digits (negInv p.m 30), pass p.n, enter p, lastRow p, fold p, plus p, choose p.bits, sign, main p]).map some

/-- The results from `s` on of the function `f` are those of `main` at its inputs from `s` on. -/
def same (p : Shape) (f : Fn) (s : Nat) : Bool :=
  Word.sameFn (Word.pickTable (fun _ => true) (table p) 0) 5 (f.pick (List.range' s p.w)) ⟨f.nIn, [.app 25 (nodes s p.w) p.w], nodes f.nIn p.w⟩

end NistP.Cert.Inv.Neon
