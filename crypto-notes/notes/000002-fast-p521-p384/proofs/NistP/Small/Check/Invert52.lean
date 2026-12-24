import NistP.Small.Check.X86Inv
import NistP.Small.Check.Refs
import NistP.Cert.Inv.ByteDefs
/-!
# INVERT with IFMA (gen/invert52.go) in parts, one lane a word

The code is compared with these functions whatever the order of its instructions.  A pass is a batch of divsteps, made of two groups (inner batches).  The state between passes has 71 words: A, G, H, the counter and its rest,
the first words of the group to come, then four lanes each of na, nb, (u, q), (v, r) and the last words of the group before, then f, g, d, e limb by limb.
-/
namespace NistP.Small.X86.Inv52
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word NistP.Small.Inv
open NistP.Cert.Inv.Neon (B op cat mk bits up t32 negInv put)
open NistP.Cert.Inv.Byte (next first steps bzhi)

def app (f : Nat) (args : List Atom) (k : Nat) : B (Nat → Atom) := do let i ← put (.app f args k); pure fun j => .n (i + j)
def mad (o : Op) (s a b : Atom) : B Atom := do op .add s (← op o a b)

/-! ## Between the groups -/

/-- The last step with the cut, as Byte.last but for the order of the comparison -/
def ending : Fn := mk 4 fun x => do
  let h ← op .sar (x 1) (.c 1)
  let swap ← op (.borrow 8) (x 2) (x 1)
  let y ← op (.sext 8) (x 2) (.c 0)
  let n ← op .sar y (.c 63)
  let z ← op .add (x 3) (← op .xor y n)
  let c ← op .mux (← op .xor (← op (.ovfSub 64) (.c 64) z) (← bits (← op .sub (.c 64) z) 63 1)) z (.c 64)
  pure [← op .mux swap h (x 0), ← op .add (← bzhi (x 0) (x 1)) h, ← op .xor (← op .xor n (← op .sbb (.c 0) (.c 0) swap)) c, ← op .sub z c]

/-- na and nb from the first words. -/
def ratio : Fn := mk 2 fun x => do
  let f ← bits (x 0) 6 58
  let i ← op .xor (← op .add (← bits (x 0) 5 59) f) (k (-4))
  let e ← mad .mul52lo (.c 1) i f
  let e2 ← op .mul32u e e
  let i ← mad .mul52lo i i e
  let i ← mad .mul52lo i i e2
  let i ← mad .mul52lo i i (← op .mul32u e2 e2)
  pure [← up i 20 44, ← op .mul32u i (← bits (x 1) 6 58)]

/-- nb and the bits of f and g above the group. -/
def gamma : Fn := mk 3 fun x => do pure [← up (← mad .mul52lo (x 2) (x 0) (x 1)) 6 26]

/-- A, G and γ to the next A, index word and H, and the last words. -/
def joint (second : Bool) : Fn := mk 3 fun x => do
  let g ← op .add (x 1) (k (2 ^ 33))
  let a ← op .add (x 0) (k (2 ^ 32))
  let h ← op .sar g (.c 1)
  let v ← op .mul (← cat [⟨a, 33, 31⟩, ⟨a, 0, 1⟩]) (x 2)
  let r ← op .mul (← cat [⟨g, 34, 30⟩, ⟨g, 0, 2⟩]) (x 2)
  if second then
    pure [← t32 (← op .add (← t32 (← op .sub (.c 0) (← t32 a))) (← t32 v)), ← t32 (← op .add (← up r 1 32) (← t32 (← op .add h h))),
      ← t32 (← op .sub (← t32 r) (← t32 h)), a, h]
  else pure [← t32 (← op .add (← t32 a) (← t32 v)), ← t32 (← op .add g (← up r 1 32)), ← t32 (← op .add (← t32 r) (← t32 h)), a, h]

/-- A row of the matrix of a group, from na, nb and a last word. -/
def column (second : Bool) : Fn := mk 3 fun x => do
  let v ← op .sar (x 2) (.c 33)
  pure [← op (if second then .add else .sub) (← op .mul32u (x 1) v) (← op .mul32u (x 0) (x 2)), v]

/-- A last word, its row, and the bits of f and g above the first group, to those above the second. -/
def middle : Fn := mk 5 fun x => do
  let s ← mad .mul52lo (← op .sub (← op .sar (x 0) (.c 6)) (k (2 ^ 26))) (x 2) (x 4)
  pure [← bits (← mad .mul52lo s (← op .mul32s (x 1) (.c 1)) (x 3)) 26 38]

/-- A row of the product from na, nb, a last word and the columns of the first matrix: the entries for the number of the lane and for its neighbour,
in 52 bits and a sign each, and what the bias of the top limbs adds. -/
def product : Fn := mk 7 fun x => do
  let c ← app 13 [x 0, x 1, x 2] 2
  let d0 ← mad .mul32s (← op .mul32s (x 3) (c 0)) (x 4) (c 1)
  let d1 ← mad .mul32s (← op .mul32s (x 5) (c 0)) (x 6) (c 1)
  pure [← bits d0 0 52, ← bits d0 63 1, ← bits d1 0 52, ← bits d1 63 1, ← op .sub (← op .sar (← op .add d0 d1) (.c 1)) (k (2 ^ 51))]

/-! ## Long numbers -/

/-- The lowest halves of a·d0 + b·d1, rounded up. -/
def lowest (a d0 b d1 : Atom) : B Atom := do mad .mul52lo (← mad .mul52lo (k (2 ^ 52 - 1)) a d0) b d1

/-- The multiple of m that clears them, from a, d0, b, d1 and −1/m. -/
def factor : Fn := mk 5 fun x => do pure [← bits (← mad .mul52lo (x 4) (x 4) (← lowest (x 0) (x 1) (x 2) (x 3))) 0 52]

/-- One lane of the update: the five words of product, the multiple t, and a, b, m.  After the new limbs: the first two sums, and what is dropped.
Of n limbs, with zeros above. -/
def update (n : Nat := 11) : Fn := mk 39 fun x => do
  let (a, b, m) := (fun j => x (6 + j), fun j => x (17 + j), fun j => x (28 + j))
  let (low, t) := (← lowest (a 0) (x 0) (b 0) (x 2), x 5)
  let mut (carry, out, sums) := (← bits low 52 12, [], [])
  for j in List.range n do
    let u ← mad .mul52hi (← mad .mul52hi (← op .mux (x 1) (← op .sub (.c 0) (a j)) (.c 0)) (a j) (x 0)) (b j) (x 2)
    let u ← op .mux (x 3) (← op .sub u (b j)) u
    let u ← if j + 1 < n then do mad .mul52lo (← mad .mul52lo u (a (j + 1)) (x 0)) (b (j + 1)) (x 2) else op .sub u (x 4)
    let u ← if j = 0 then op .add u carry else pure u
    if j < 2 then sums := sums ++ [u]
    let u ← mad .mul52hi u (m j) t
    let u ← if j + 1 < n then mad .mul52lo u (m (j + 1)) t else pure u
    let u ← if j = 0 then pure u else op .add u carry
    if j + 1 < n then
      carry ← op .sar u (.c 52)
      out := out ++ [← bits u 0 52]
    else out := out ++ [u]
  pure (out ++ .replicate (11 - n) (.c 0) ++ sums ++ [← bits low 0 52, ← op .mul52lo (m 0) t])

/-- The two groups of a pass, from the first seven words of the state and the bits of f and g from 26 on, in 26 bits and in 52.  The words of the state, each once. -/
def front : Fn := mk 11 fun x => do
  let n ← app 8 [x 5, x 6] 2
  let s ← app 6 (nodes 0 4) 4
  let j ← app 10 [s 0, s 1, (← app 9 [n 1, x 7, x 8] 1) 0] 5
  let (u, q) := (← app 12 [n 0, n 1, j 3] 2, ← app 12 [n 0, n 1, j 4] 2)
  let (f, g) := (← app 14 [j 3, u 0, u 1, x 9, x 10] 1, ← app 14 [j 4, q 0, q 1, x 9, x 10] 1)
  let n ← app 8 [j 0, j 2] 2
  let s ← app 7 [j 0, j 1, ← op .add (j 2) (k (-2 ^ 59)), s 2] 4
  let s ← app 5 [s 0, s 1, s 2, x 4] 4
  let i ← app 11 [s 0, s 1, (← app 9 [n 1, f 0, g 0] 1) 0] 5
  pure [i 0, i 1, ← op .add (i 2) (k (2 ^ 59)), s 2, s 3, i 0, i 2, n 0, n 1, u 0, q 0, u 1, q 1, i 3, i 4]

def lane (l : Nat) : List Atom := (List.range 11).map fun j => .n (27 + 4 * j + l)

/-- The state, then −1/m and the limbs of m, twice each. -/
def pass (u : Nat := 16) : Fn := mk 95 fun x => do
  let row (l : Nat) : B (Nat → Atom) := do
    let (p, h) := (l % 2, l / 2 * 2)
    let d ← app 15 [x (7 + l), x (11 + l), x (23 + l), x (15 + 4 * p + h), x (16 + 4 * p + h), x (19 - 4 * p + h), x (20 - 4 * p + h)] 5
    let m ← (List.range 11).mapM fun j => if l < 2 then pure (.c 0) else bits (x (71 + 2 * j + l)) 0 52
    let t ← if l < 2 then pure (.c 0) else (· 0) <$> app 17 [x (27 + l), d 0, x (28 + h - p), d 2, x (69 + l)] 1
    app u ((List.range 5).map d ++ t :: lane l ++ lane (h + 1 - p) ++ m) 15
  let (f, g, d, e) := (← row 0, ← row 1, ← row 2, ← row 3)
  let (fh, gh) := (← op .sar (f 11) (.c 26), ← op .sar (g 11) (.c 26))
  let s ← app 18 (nodes 0 7 ++ [fh, gh, ← op .add fh (← up (f 12) 26 38), ← op .add (← op .sub gh (k (2 ^ 27))) (← up (g 12) 26 38)]) 15
  pure ([0, 1, 2, 3, 4, 5, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 10, 9, 10, 11, 12, 11, 12, 13, 14, 13, 14].map s ++ (List.range 11).flatMap fun j => [f j, g j, d j, e j])

/-- Zero unless g is. -/
def test : Fn := mk 71 fun x => do
  let z ← (List.range 5).foldlM (fun z j => op (.tern 254) z (x (32 + 8 * j)) (x (28 + 8 * j))) (← op .xor (x 68) (k (2 ^ 51)))
  pure [← op .eqz (← op .eqz (← up (← op .eqz z (.c 0)) 1 1) (.c 0)) (.c 0)]

/-! ## The ends -/

/-- Twice the number, in limbs with the bias. -/
def enter : Fn := mk 9 fun x => (List.range 11).mapM fun j =>
  let (q, s) := ((52 * j - 1) / 64, (52 * j - 1) % 64)
  if j = 0 then up (x 0) 1 51 else if j = 10 then cat [⟨x 8, 7, 51⟩, ⟨.c 1, 0, 1⟩] else if s ≤ 12 then bits (x q) s 52 else cat [⟨x q, s, 64 - s⟩, ⟨x (q + 1), 0, s - 12⟩]

def limbs52 (v bias : Nat) : List W := (List.range 11).map fun j => .ofNat 64 (if j < 10 then v / 2 ^ (52 * j) % 2 ^ 52 else v / 2 ^ 520 + bias)

/-- The state before the first pass, with the limbs e of twice the start -/
def begin (m : Nat) (x e : Nat → Atom) : B (List Atom) := do
  let g ← app 21 (nodes 0 9) 11
  let h ← up (x 0) 6 26
  let a := k (64 * (m % 2 ^ 26))
  let c (v j : Nat) := Atom.c ((limbs52 v (2 ^ 51)).getD j 0)
  pure ([a, ← op .add h h, ← op .add h (k (2 ^ 59)), k 128, k 0, a, h] ++ [1, 1, 1, 1, 0, 0, 0, 0, 2 ^ 26, 0, 2 ^ 26, 0, 0, 2 ^ 26, 0, 2 ^ 26, 2 ^ 25, 2 ^ 58, 2 ^ 25, 2 ^ 58].map k ++
    (List.range 11).flatMap fun j => [c (2 * m) j, g j, c 0 j, e j])
def start (m scale : Nat) : Fn := mk 9 fun x => begin m x fun j => .c ((limbs52 (2 * (64 * scale % m)) (2 ^ 51)).getD j 0)

/-- 64 times the number is s + q·2^size; then twice s + q·(2^size − p), in limbs with the bias, q and s. -/
def raise (size : Nat) : Fn := mk 9 fun x => do
  let n := (size + 63) / 64
  let q ← bits (x (n - 1)) ((size - 6) % 64) (64 - (size - 6) % 64)
  let s ← (List.range 9).mapM fun i => if n ≤ i then pure (.c 0) else if i = 0 then up (x 0) 6 58 else cat [⟨x (i - 1), 58, 6⟩, ⟨x i, 0, if i = 8 then 3 else 58⟩]
  let mut (c, o, w) := (Atom.c 0, Atom.c 0, s)
  if size = 521 then
    w := w.set 0 (← op .or (w.getD 0 (.c 0)) q)
  else
    for i in List.range 7 do
      let r := Atom.c ([0xffffffff00000001, 0xffffffff, 1].getD i 0)
      if 3 < i then
        let a := w.getD i (.c 0)
        w := w.set i (← op .adc a (.c 0) o)
        o ← op (.carry 64) a (.c 0) o
      let (a, lo) := (w.getD i (.c 0), ← if i < 3 then op .mul r q else pure (.c 0))
      w := w.set i (← op .adc a lo c)
      c ← op (.carry 64) a lo c
      if i < 3 then
        let (a, hi) := (w.getD (i + 1) (.c 0), ← op .umulh r q)
        w := w.set (i + 1) (← op .adc a hi o)
        o ← op (.carry 64) a hi o
  let l ← (List.range 9).mapM fun i => if i = 0 then bits (w.getD 0 (.c 0)) 0 60 else cat [⟨w.getD (i - 1) (.c 0), 64 - 4 * i, 4 * i⟩, ⟨w.getD i (.c 0), 0, (if i = 8 then 64 else 60) - 4 * i⟩]
  let e ← (List.range 11).mapM fun j => do
    let (i, r) := ((52 * j - 1) / 60, (52 * j - 1) % 60)
    let low ← bits (l.getD i (.c 0)) r (64 - r)
    let y ← if j = 0 then up (l.getD 0 (.c 0)) 1 63 else if 8 < r ∧ i < 8 then do op .or low (← up (l.getD (i + 1) (.c 0)) (60 - r) (4 + r)) else pure low
    let y ← bits y 0 52
    if j = 10 then op .or y (k (2 ^ 51)) else pure y
  pure (e ++ q :: s)
/-- The state before the first pass of a division, from divisor and dividend -/
def opening (m : Nat) : Fn := mk 18 fun x => do begin m x (← app 42 (nodes 9 9) 21)

/-- −1/m and the limbs of m, with the bits above them that a load of eight bytes brings. -/
def modulus (m : Nat) : List W := .ofNat 64 (negInv m 64) :: (List.range 11).map fun j => .ofNat 64 (m / 2 ^ (52 * j) % 2 ^ (64 + 8 * min (52 * j / 8) 64 - 52 * j))
def passOf (m : Nat) : Fn := ⟨71, [.app 19 (nodes 0 71 ++ (modulus m).flatMap fun w => [.c w, .c w]) 71], nodes 71 71⟩

/-- The limbs in words, without the bias, negated under the mask. -/
def signed : Fn := mk 12 fun x => do
  let w ← (List.range 9).mapM fun q => do
    let l ← ((List.range 11).filter fun j => 64 * q / 52 ≤ j ∧ 52 * j < 64 * q + 64).mapM fun j =>
      if 64 * q < 52 * j then up (x (1 + j)) (52 * j - 64 * q) (64 + 64 * q - 52 * j) else if 52 * j < 64 * q then bits (x (1 + j)) (64 * q - 52 * j) (64 + 52 * j - 64 * q) else pure (x (1 + j))
    let w ← l.tail.foldlM (op .or · ·) (l.headD (.c 0))
    op .xor (← if q = 8 then op .sub w (k (2 ^ 59)) else pure w) (x 0)
  let mut (c, out) := (← op (.borrow 64) (.c 0) (x 0), [])
  for a in w do
    out := out ++ [← op .adc a (.c 0) c]
    c ← op (.carry 64) a (.c 0) c
  pure out

/-- The multiple in [32, 96), from −1/m and the lowest word. -/
def multiple : Fn := mk 2 fun x => do pure [← t32 (← op .add (← bits (← op .sub (← t32 (← op .mul (x 0) (x 1))) (.c 32)) 0 6) (.c 32))]

/-- (w + t·m)/64 from t, w and m, and what is dropped. -/
def sixth : Fn := mk 19 fun x => do
  let mut (c, o, w, out) := (Atom.c 0, Atom.c 0, x 1, [])
  for q in List.range 9 do
    let (lo, hi) := (← op .mul (x (10 + q)) (x 0), ← op .umulh (x (10 + q)) (x 0))
    out := out ++ [← op .adc w lo c]
    c ← op (.carry 64) w lo c
    w ← op .adc (x (2 + q)) hi o
    o ← op (.carry 64) (x (2 + q)) hi o
  let at' (q : Nat) := out.getD q (.c 0)
  pure ((← (List.range 9).mapM fun q => if q < 8 then cat [⟨at' q, 6, 58⟩, ⟨at' (q + 1), 0, 6⟩] else bits (at' 8) 6 58) ++ [← bits (at' 0) 0 6])

def sign : Fn := mk 1 fun x => do pure [← op .sar (← up (x 0) 62 2) (.c 63)]

def tail (m reduce : Nat) : Fn := mk 71 fun x => do
  let w ← app 23 ((← app 22 [x 27] 1) 0 :: lane 2) 9
  let t ← app 24 [.c (.ofNat 64 (negInv m 64)), w 0] 1
  let z ← app 25 (t 0 :: (List.range 9).map w ++ (wordsOf m).map .c) 10
  pure ((List.range 9).map (← app reduce ((List.range 9).map z) 9))

/-! ## In 128 bits: two lanes hold what four repeat -/

def thin : List Nat := List.range 7 ++ (List.range 5).flatMap (fun r => [7 + 4 * r, 8 + 4 * r]) ++ (List.range 11).flatMap (fun j => [27 + 4 * j, 28 + 4 * j]) ++ (List.range 11).flatMap fun j => [29 + 4 * j, 30 + 4 * j]
def thick : List Nat := List.range 7 ++ (List.range 5).flatMap (fun r => [7 + 2 * r, 8 + 2 * r, 7 + 2 * r, 8 + 2 * r]) ++ (List.range 11).flatMap fun j => [17 + 2 * j, 18 + 2 * j, 39 + 2 * j, 40 + 2 * j]
def from' (s : Nat) (l : List Nat) : List Atom := l.map fun i => if i < 999 then .n (s + i) else .c 0
def twice (m : Nat) : List Atom := (modulus m).flatMap fun w => [.c w, .c w]
def narrowPass : Fn := ⟨85, [.app 19 (from' 0 thick ++ nodes 61 24) 71], from' 85 thin⟩
def passIn (narrow : Bool) (m : Nat) : Fn := if narrow then ⟨71, [.app 27 (from' 0 thin ++ twice m) 61], from' 71 thick⟩ else passOf m

/-- Number 26 stands for the high limbs, of which the test needs none. -/
def parts : List Fn := [next 0, next 1, next 2, first 0, first 2, ending, steps 3 1 25, steps 4 27 23, ratio, gamma, joint false, joint true, column false, column true,
  middle, product, update, factor, front, pass, test, enter, sign, signed, multiple, sixth, ⟨9, [], []⟩, narrowPass]
/-- From b on: reduce, start, pass, passes, tail, the rest, inverse. -/
def partsOf (narrow : Bool) (N b m s : Nat) : List Fn :=
  [reduceRef (wordsOf m), start m s, passIn narrow m, repeatFn (b + 2) 71 N, tail m b, thenFn (b + 3) (b + 4) 71 71 9, thenFn (b + 1) (b + 5) 9 71 9]
/-- From eleven limbs to eight, for numbers from 0 on -/
def shorten : Fn := mk 71 fun x => (List.range 71).mapM fun i => if 59 ≤ i then pure (.c 0) else if 55 ≤ i then op .or (x i) (k (2 ^ 51)) else pure (x i)
/-- What tail reads, from the states before and after a last pass without steps: f from the word that began them, and d in eleven limbs -/
def closing (short : Bool) : Fn := mk 142 fun x => do
  let top ← op .sub (x 128) (k (2 ^ 51))
  let s ← op .sar top (.c 63)
  (List.range 71).mapM fun i => if i = 27 then bits (x 0) 6 58 else if short ∧ i = 57 then bits top 0 52 else if short ∧ i = 69 then op .add s (k (2 ^ 51)) else if short ∧ 57 < i then bits s 0 52 else pure (x (71 + i))
/-- From 42 on -/
def more (p : Nat) : List Fn := [raise (p.log2 + 1), opening p, thenFn 43 33 18 71 9, update 8, pass 45, shorten, closing false, closing true]
def table (narrow : Bool) (N p q scale : Nat) : Table := (parts ++ partsOf narrow N 28 p 1 ++ partsOf narrow N 35 q scale ++ more p).map some

/-! ## Jobs -/

def label (p : Program) (narrow : Bool) (s : String) : Nat := (p.labels.lookup ((if narrow then "Lu_invert128" else "Lu_invert52") ++ s)).getD 0
def lanesOf (regs : List Nat) (l k : Nat) : List Place := regs.flatMap fun r => (List.range' l k).map fun i => .reg (Loc.v r i)
/-- Two cells of each line of −1/m and the limbs of m -/
def beside (B o : Nat) (first : Nat := 0) : List Place := (List.range' first (12 - first)).flatMap fun j => [.cell B (368 + 8 * j + o), .cell B (369 + 8 * j + o)]
def numbered (l : List Place) : List (Place × Val) := l.zipIdx.map fun e => (e.1, .inp e.2)
def state (narrow : Bool) (B : Nat) : List Place :=
  [8, 9, 11, 10, 0].map .reg ++ [.cell B 350, .cell B 351] ++ if narrow then lanesOf (List.range 16) 0 2 ++ beside B 4 1 else lanesOf (List.range 16) 0 4
def use (narrow : Bool) (c : Contract) : Use := if narrow then ⟨27, c, 85, 61⟩ else ⟨19, c, 95, 71⟩

/-- One pass, up to the test. -/
def passJob (p : Program) (narrow : Bool) : Job :=
  let B := p.data.length
  { entry := label p narrow "_pass", regions := [⟨B, 2432, 3712, true⟩], aligns := []
    pre := [(.reg Loc.mxcsr, .c 0x1fbf), (.reg 14, .ptr B 0), (.reg 6, .ptr (B + 1) 0), (.reg 5, .c 1), (.reg 3, .c (-1)), (.reg (Loc.k 3), .c (if narrow then 2 else 10))] ++
      (if narrow then [] else (beside B 0).map (·, .c 0)) ++ numbered (state narrow B ++ beside B 2)
    nArg := (use narrow default).nArg, pub := [], outs := state narrow B, steps := 0, uses := [] }

def given (B at' : Nat) (m : List Nat) : List (Place × Val) := m.zipIdx.map fun e => (.cell B (at' + e.2), .c (.ofNat 64 e.1))

/-- The unit for the instruction w, whose modulus has the 40 words m. -/
def job (p : Program) (narrow : Bool) (w : Nat) (m : List Nat) : Job :=
  let nD := p.data.length
  let i := decode w
  let d := i.d % 2048
  { entry := label p narrow ""
    regions := (if narrow then [] else [⟨nD, 0, 8, true⟩]) ++ [⟨nD, 8, 16, false⟩, ⟨nD + 1, 8 * i.b, 8 * i.b + 320, false⟩, ⟨nD + 1, 8 * i.a, 8 * i.a + 80, false⟩, ⟨nD + 1, 2432, 3712, true⟩, ⟨nD + 1, 8 * d, 8 * d + 72, true⟩]
    aligns := []
    pre := [(.reg 4, .ptr nD 8), (.reg Loc.mxcsr, .c 0x1fbf), (.reg 14, .ptr (nD + 1) 0), (.reg 8, .ptr (nD + 1) 2432), (.reg 6, .ptr (nD + 1) (.ofNat 64 (8 * i.a))), (.reg 2, .ptr (nD + 1) (.ofNat 64 (8 * i.b))),
      (.reg 1, .c (.ofNat 64 i.n)), (.reg 11, .c (.ofNat 64 w)), (.cell nD 1, .inp 10)] ++ given (nD + 1) i.b m ++ numbered ((List.range 10).map fun k => .cell (nD + 1) (i.a + k))
    nArg := 10, pub := if i.n / 16 = 0 then [] else List.range 10, outs := (List.range 9).map fun k => .cell (nD + 1) (d + k), steps := 0, uses := [] }

def passes (w : Nat) : Nat := (4 * ((decode w).d / 2048) + 4) / 3
def base (w : Nat) : Nat := if (decode w).b = 0 then 28 else 35
def ids (b : Nat) : Ids := ⟨71, 0, b + 1, b + 2, b + 4, b + 4, 26, 20, false⟩
def stop (p : Program) (narrow : Bool) : Nat := label p narrow "_pass" + (p.code.drop (label p narrow "_pass")).findIdx (·.mn == .v .kortestw)

/-- c is the contract of one pass. -/
def passOk (p : Program) (narrow : Bool) (t : Table) (c : Contract) : Bool := along p (passJob p narrow) [] (some (stop p narrow)) fun r =>
  r.1 == c && SmallBase.Asm.noAsserts r.2 && r.2.nIn == (use narrow c).nArg && alike (but t []) 8 r.2 (if narrow then narrowPass else pass)

def agrees (C : Params) (N : Nat) (consts : List Nat) (w : Nat) : Bool := X86.modulus consts w == (if (decode w).b = 0 then C.p else C.n) && passes w == N

/-- With the contract c of a pass: the contract in x is that of the unit, and modulus and passes are those of the table. -/
def invertOk (p : Program) (narrow : Bool) (t : Table) (C : Params) (N : Nat) (c : Contract) (x : Inverts) : Bool :=
  let i := decode x.1.2
  let j := job p narrow x.1.2 ((x.1.1.drop i.b).take 40)
  agrees C N x.1.1 x.1.2 && if i.n / 16 = 0 then whole p t (base x.1.2 + 6) j x.2 [use narrow c] else early p t (ids (base x.1.2)) N j none x.2 [use narrow c]

/-- The contracts (searches). -/
def passFound (p : Program) (narrow : Bool) : Contract := common p (passJob p narrow) [[]] (some (stop p narrow))
def invertFound (p : Program) (narrow : Bool) (c : Contract) (x : List Nat × Nat) : Inverts :=
  let i := decode x.2
  (x, common p (job p narrow x.2 ((x.1.drop i.b).take 40)) (if i.n / 16 = 0 then [[]] else earlyPaths (ids 0) (passes x.2)) none [use narrow c])

/-! ## Divisions -/

def slots (B : Nat) (at' n : Nat) : List Place := (List.range n).map fun k => .cell B (at' + k)
def divideAt (p : Program) (C : Params) : Nat := (p.labels.lookup s!"Lu_ifma{C.p.log2 + 1}divide").getD 0
def named (B : Nat) (i : Ins) (pair : Nat) : List (Place × Val) := [(.reg 3, .c (.ofNat 64 pair)), (.reg 7, .ptr B (.ofNat 64 (8 * i.d))), (.reg 6, .ptr B (.ofNat 64 (8 * i.a))), (.reg 2, .ptr B (.ofNat 64 (8 * i.b)))]

/-- The unit for DIVIDE -/
def divideJob (p : Program) (C : Params) (consts : List Nat) (w : Nat) : Job :=
  let nD := p.data.length
  let i := decode w
  { entry := divideAt p C
    regions := [⟨nD, 0, 8, true⟩, ⟨nD, 8, 16, false⟩, ⟨nD + 1, 0, 320, false⟩, ⟨nD + 1, 8 * i.a, 8 * i.a + 80, false⟩, ⟨nD + 1, 8 * i.b, 8 * i.b + 72, false⟩, ⟨nD + 1, 2432, 3816, true⟩, ⟨nD + 1, 8 * i.d, 8 * i.d + 72, true⟩]
    aligns := []
    pre := [(.reg 4, .ptr nD 8), (.reg Loc.mxcsr, .c 0x1fbf), (.reg 14, .ptr (nD + 1) 0), (.cell nD 1, .inp 19)] ++ named (nD + 1) i 0 ++ given (nD + 1) 0 (consts.take 40) ++ numbered (slots (nD + 1) i.a 10 ++ slots (nD + 1) i.b 9)
    nArg := 19, pub := [], outs := slots (nD + 1) i.d 9, steps := 0, uses := [] }
def divideFn : Fn := ⟨19, [.app 44 (nodes 0 9 ++ nodes 10 9) 9], nodes 19 9⟩
def divideReady (x : Inverts) : Ready := ⟨x.2, 19, 9, [{ name := "divide", ins := [.data 0 (List.range 9), .data 0 (List.range' 10 9)], outs := [.data 0 (List.range 9) 0] }]⟩
/-- With the contract c of a pass -/
def divideOk (p : Program) (t : Table) (C : Params) (c : Contract) (x : Inverts) : Bool := along p (divideJob p C x.1.1 x.1.2) [] none (us := [use false c]) fun r =>
  r.1 == x.2 && r.2.body.all (fun | .assert _ => false | _ => true) && r.2.nIn == 19 && sameFn (but t [use false c]) 8 r.2 divideFn
def divideFound (p : Program) (C : Params) (c : Contract) (x : List Nat × Nat) : Inverts := (x, common p (divideJob p C x.1 x.2) [[]] none [use false c])

/-! ## Two at once: in 512 bits each lane has its copy of the first words, and in 256 bits each half is as in 128, with eight limbs if short -/

structure Form where (wide short : Bool)
def Form.of (C : Params) (wide : Bool) : Form := ⟨wide, !wide && C.p < 2 ^ 384⟩
namespace Form
variable (o : Form)
def limbs : Nat := if o.short then 8 else 11
def spread : List Nat := if o.wide then List.range 5 ++ [5, 5, 5, 5, 6, 6, 6, 6] ++ List.range' 7 64 else thin.filter (· < 27 + 4 * o.limbs)
def size : Nat := o.spread.length
/-- The state from which a pass goes on -/
def back : List Nat := (List.range 71).map fun i => if 27 + 4 * o.limbs ≤ i then 999 else if !o.wide ∧ 7 ≤ i ∧ i < 27 then i - (i - 7) % 4 / 2 * 2 else i
def gather : List Nat := o.back.map fun i => if i < 999 then o.spread.idxOf i else i
def pass : Nat := if o.short then 46 else 19
def state (B : Nat) : List Place := [([8, 9, 11, 10], 0), ([0, 2, 6, 7], 1)].flatMap fun x => x.1.map .reg ++ .reg (Loc.v 30 x.2) ::
  if o.wide then lanesOf (29 :: 28 :: List.range 16) (4 * x.2) 4 else [.cell B (350 + 8 * x.2), .cell B (351 + 8 * x.2)] ++ lanesOf (List.range (5 + o.limbs)) (2 * x.2) 2 ++ (beside B (4 + 2 * x.2) 1).take (2 * o.limbs)
def entry (p : Program) : Nat := (p.labels.lookup (if o.wide then "Lu_pair8_pass" else if o.short then "Lu_pair384_pass" else "Lu_pair4_pass")).getD 0
def stop (p : Program) : Nat := o.entry p + (p.code.drop (o.entry p)).findIdx fun x => x.mn == .s .add && x.ops.head? == some (.r 1 64)
def use (c : Contract) : Use := ⟨50, c, 2 * o.size + 49, 2 * o.size⟩

/-- One pass of both.  The count in rcx is public: requests for lines of the stack go by it. -/
def job (p : Program) : Job :=
  let B := p.data.length
  let h := if o.wide then 4 else 2
  { entry := o.entry p, regions := [if o.wide then ⟨B, 2944, 3712, false⟩ else ⟨B, 2432, 3712, true⟩], aligns := []
    pre := [(.reg Loc.mxcsr, .c 0x1fbf), (.reg 14, .ptr B 0), (.reg 4, .ptr (B + 1) 0), (.reg 5, .c 1), (.reg 3, .c (-1)), (.reg (Loc.k 3), .c 10), (.reg (Loc.k 4), .c (if o.wide then 0x50 else 4)),
      (.reg (Loc.k 5), .c (if o.wide then 0xa0 else 8)), (.reg (Loc.k 6), .c (if o.wide then 0xf0 else 12))] ++ (if o.wide then beside B 0 ++ beside B 4 else lanesOf [31] 0 4).map (·, .c 0) ++
      numbered (o.state B ++ beside B (h - 2) ++ beside B (2 * h - 2) ++ [.reg 1])
    nArg := 2 * o.size + 49, pub := [2 * o.size + 48], outs := o.state B, steps := 0, uses := [] }

/-- The function of the code (number 50) on two states, and two passes -/
def spreadIn : Fn := ⟨191, [.app 50 (from' 0 o.spread ++ from' 71 o.spread ++ nodes 142 49) (2 * o.size)], nodes 191 (2 * o.size)⟩
def spreadOut : Fn := ⟨191, [.app o.pass (from' 0 o.back ++ nodes 142 24) 71, .app o.pass (from' 71 o.back ++ nodes 166 24) 71], from' 191 o.spread ++ from' 262 o.spread⟩
end Form

/-- c and f are the contract and the function of a pass of both. -/
def pairPassOk (p : Program) (o : Form) (t : Table) (k : Contract × Fn) : Bool :=
  tableOk (t ++ [some k.2]) && t.length == 50 && k.2.nIn == 2 * o.size + 49 && k.2.outs.length == 2 * o.size && alike (but (t ++ [some k.2]) []) 8 o.spreadIn o.spreadOut &&
    along p (o.job p) [] (some (o.stop p)) fun r => r.1 == k.1 && r.2 = k.2
def pairPassFound (p : Program) (o : Form) : Contract × Fn := (check p { o.job p with steps := o.stop p - o.entry p }).getD default

/-- The passes on w words, with the count from −96·N on -/
def pairRounds (w m m' : Nat) : Nat → Nat → List Stmt
  | 0, _ => []
  | n + 1, s => .app 50 (nodes s w ++ twice m ++ twice m' ++ [.c (.ofInt 64 (-96 * (n + 1)))]) w :: pairRounds w m m' n (s + w)
def pairPasses (w m m' N : Nat) : Fn := ⟨w, pairRounds w m m' N 0, nodes (N * w) w⟩

/-- Two instructions INVERT, or PAIR, whose second half is the INVERT w' of the next slots modulo n -/
def divides (w : Nat) : Bool := w % 256 == 34
/-- Number 51 is pairPasses.  Input 20 is PACE, whose bit 7 tells the width. -/
def pairFn (o : Form) (div : Bool) (b b' m m' : Nat) : Fn :=
  let f := mk (if div then 30 else 21) fun _ => do
    let list (v : Nat → Atom) := (List.range 71).map v
    let first (v : Nat → Atom) := if o.short then app 47 (list v) 71 else pure v
    let y ← first (← if div then app 43 (nodes 0 9 ++ nodes 21 9) 71 else app (b + 1) (nodes 0 9) 71)
    let z ← first (← app (b' + 1) (nodes 10 9) 71)
    let s ← app 51 (o.spread.map y ++ o.spread.map z) (2 * o.size)
    let last (h b m : Nat) := do
      let v := o.gather.map fun i => if i < 999 then s (h + i) else .c 0
      let u ← app o.pass (v ++ twice m) 71
      let u ← if o.wide then pure u else app (if o.short then 49 else 48) (v ++ list u) 71
      (List.range 9).map <$> app (b + 4) (list u) 9
    pure ((← last 0 b m) ++ (← last o.size b' m'))
  let e := f.nIn + (f.body.map (·.width)).sum
  { f with body := f.body ++ [.op .and (.n 20) (.c 128) (.c 0), .op .eqz (.n e) (.c 0) (.c 0), .op .eqz (.n (e + 1)) (.c 0) (.c 0), .op .eqz (.n (e + 2)) (.c 0) (.c 0), .assert (.n (if o.wide then e + 2 else e + 3))] }

def pairJob (p : Program) (C : Params) (consts : List Nat) (w w' : Nat) : Job :=
  let nD := p.data.length
  let (i, i') := (decode w, decode w')
  let (div, B) := (divides w, nD + 1)
  let both {α} (f : Ins → List α) := f i ++ f i'
  let m (i : Ins) := if i.code = 34 then 0 else i.b
  { entry := if div then divideAt p C else (p.labels.lookup "Lu_invertpair").getD 0
    regions := [⟨nD, 0, 8, true⟩, ⟨nD, 8, 16, false⟩, ⟨B, 2432, 3816, true⟩, if div then ⟨B, 8 * i.b, 8 * i.b + 72, false⟩ else ⟨nD + 2, 0, 8, false⟩] ++
      both fun i => [⟨B, 8 * m i, 8 * m i + 320, false⟩, ⟨B, 8 * i.a, 8 * i.a + 80, false⟩, ⟨B, 8 * (i.d % 2048), 8 * (i.d % 2048) + 72, true⟩]
    aligns := []
    pre := [(.reg 4, .ptr nD 8), (.reg Loc.mxcsr, .c 0x1fbf), (.reg 14, .ptr B 0), (.reg 15, .ptr (nD + 2) 0), (.cell nD 1, .inp (if div then 30 else 21))] ++
      (if div then named B i 1 else (.reg 11, .c (.ofNat 64 w)) :: (.reg 1, .c (.ofNat 64 i.n)) :: (named B i 0).drop 2 ++ given (nD + 2) 0 [w']) ++
      (both fun i => given B (m i) ((consts.drop (m i)).take 40)).eraseDups ++ numbered ((both fun i => slots B i.a 10) ++ .reg (Loc.k 0) :: if div then slots B i.b 9 else [])
    nArg := if div then 30 else 21, pub := [20], outs := both fun i => slots B (i.d % 2048) 9, steps := 0, uses := [] }
/-- The second half of PAIR as an instruction -/
def second (N w : Nat) : Nat := let i := decode w; 7 + 2 ^ 16 * (i.d + 10 + 2048 * (3 * N / 4 - if N % 4 = 0 then 1 else 0)) + 2 ^ 32 * (i.b + 10) + 2 ^ 48 * 40

/-- Two instructions with the constants, and a contract -/
abbrev Pair := (List Nat × Nat × Nat) × Contract

def Pair.ready (x : Pair) : Ready :=
  if divides x.1.2.1 then ⟨x.2, 30, 18, [{ name := "pair", ins := [.data 0 (List.range 9), .data 0 (List.range' 21 9), .data 0 (List.range' 10 9)], outs := [.data 0 (List.range 9) 0, .data 0 (List.range' 9 9) 1] }]⟩ else
  ⟨x.2, 21, 18, [{ name := "inverse", ins := [.const (X86.modulus x.1.1 x.1.2.1), .data 0 (List.range 9)], outs := [.data 0 (List.range 9) 0] },
    { name := "inverse", ins := [.const (X86.modulus x.1.1 x.1.2.2), .data 0 (List.range' 10 9)], outs := [.data 0 (List.range' 9 9) 0] }]⟩

/-- With the passes k in both widths -/
def pairOk (p : Program) (t : Table) (C : Params) (N : Nat) (k : Bool → Contract × Fn) (x : Pair) : Bool :=
  let (consts, w, w') := x.1
  let (div, m') := (divides w, X86.modulus consts w')
  let m := if div then C.p else X86.modulus consts w
  (if div then (decode w').b != 0 else agrees C N consts w) && agrees C N consts w' && x.2.pub == [20] && [true, false].all fun wide =>
    let o := Form.of C wide
    let t := t ++ [some (k wide).2, some (pairPasses (2 * o.size) m m' (N - 1))]
    tableOk t && along p (pairJob p C consts w w') [wide] none (us := [o.use (k wide).1]) fun r =>
      { r.1 with post := x.2.post } == x.2 && r.1.coarser x.2.post &&
      let g := pairFn o div (if div then 28 else base w) (base w') m m'
      alike (but t [o.use (k wide).1]) 8 g r.2 && covers (but t [o.use (k wide).1]) 8 { g with outs := [] } { r.2 with outs := [] }
def pairFound (p : Program) (C : Params) (k : Bool → Contract × Fn) (x : List Nat × Nat × Nat) : Pair :=
  let l := [true, false].map fun wide => common p (pairJob p C x.1 x.2.1 x.2.2) [[wide]] none [(Form.of C wide).use (k wide).1]
  let c := l.headD default
  (x, { c with post := ((l.flatMap (·.post)).map (·.1)).eraseDups.map fun pl => (pl, match c.post.lookup pl with | some v => if l.all (·.post.lookup pl == some v) then v else .any | none => .any) })

/-- As the machine pairs them, if PACE has PAIRED: the same code, n and passes, and secret -/
def paired (w w' : Nat) : Bool := w % 256 == 7 && (w ^^^ w') &&& 0xf800ffff == 0 && (decode w).n / 16 % 2 == 0

end NistP.Small.X86.Inv52
