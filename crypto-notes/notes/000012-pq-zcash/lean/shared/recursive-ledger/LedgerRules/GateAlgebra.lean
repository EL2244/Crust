import LedgerRules.LimbTerms
import LedgerRules.GateAlgebraLemmas
/-! The gate algebra on limb terms, and checks as terms that vanish. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits
def cs (k : K) : Tm := .app (.cst k) .nil
def x2 : Tm → Tm → Tm
  | .app (.cst a) .nil, .app (.cst b) .nil => cs (a ^^^ b)
  | .app (.cst a) .nil, y => if a = 0 then y else ap .xor [cs a, y]
  | x, .app (.cst b) .nil => if b = 0 then x else ap .xor [x, cs b]
  | x, y => ap .xor [x, y]
def nt : Tm → Tm
  | .app (.cst a) .nil => cs (bitK (a ≠ 1))
  | b => ap .not [b]
/-- if b = 1 then x else 0 -/
def gt : Tm → Tm → Tm
  | x, .app (.cst b) .nil => if b = 1 then x else cs 0
  | .app (.cst a) .nil, b => if a = 0 then cs 0 else if a = 1 then nt (nt b) else ap (.sc a) [nt (nt b)]
  | x, b => ap .gate [x, b]
def mux (b x y : Tm) : Tm := x2 y (gt (x2 x y) b)
def zip (f : α → β → γ) (x : D α) (y : D β) : D γ := ⟨f x.a y.a, f x.b y.b, f x.c y.c, f x.d y.d⟩
def mapD (f : α → β) (x : D α) : D β := ⟨f x.a, f x.b, f x.c, f x.d⟩
def outs (t : Tm) : D Tm := ⟨.out 0 t, .out 1 t, .out 2 t, .out 3 t⟩
/-- plain BLAKE3 after the tag block, one chunk: f length flags cv m0 m1; flags 10 = CHUNK_END + ROOT -/
def chain (f : Nat → Nat → α → α → α → α) (z : α) : α → List α → α
  | k, [] => k
  | k, [a] => f 32 10 k a z
  | k, [a, b] => f 64 10 k a b
  | k, a :: b :: l => chain f z (f 64 0 k a b) l
def callT (n fl : Nat) (k p q : D Tm) : D Tm := outs (ap (.call n fl false) (cs 0 :: (k.l ++ p.l ++ q.l)))
def short (xs : List α) : Bool := 0 < xs.length && xs.length ≤ 30
def alu (x y c : Tm) : Tm := ap .alu [x, y, c]
/-- x - y and the carry x >= y, with carry in c -/
def sbc (x y c : Tm) : Tm := alu x (x2 y (cs (.allOnes 64))) c
def bitsT : Nat → List Tm → List Tm
  | _, [] => []
  | i, b :: l => gt (cs (.twoPow 64 i)) b :: bitsT (i + 1) l
variable (cv : Nat → Dg)
/-- the tag whose function is a chaining value: one full block (a, 0) after cv mid -/
def mid : Nat := 67
def std (t : Nat) : Bool := cv t != Z && t != mid
def HT (t : Nat) (xs : List (D Tm)) : D Tm := if short xs && std cv t then chain callT (mapD cs Z) (mapD cs (cv t)) xs
  else if xs.length = 1 ∧ t = mid ∧ cv t ≠ Z then callT 64 0 (mapD cs (cv t)) (xs.headD (mapD cs Z)) (mapD cs Z) else outs (ap (.ext t) (xs.flatMap D.l))
/-- cv t = chaining value after the tag block of t; 0 marks a tag that is no BLAKE3 (refused) -/
def tmAlg : Alg (D Tm) Tm Tm where
  H := HT cv
  Hb b s t xs := if short xs && std cv s && std cv t then chain callT (mapD cs Z) (zip (mux b) (mapD cs (cv s)) (mapD cs (cv t))) xs else zip (mux b) (HT cv s xs) (HT cv t xs)
  nd t b c s := if std cv t then outs (ap (.node 10) (cs 0 :: ((mapD cs (cv t)).l ++ b :: (c.l ++ s.l)))) else zip (mux b) (HT cv t [s, c]) (HT cv t [c, s])
  pk a b c d := ⟨a, b, c, d⟩
  cN x := cs x.toBitVec
  cB b := cs (bitK b)
  sel b := zip (mux b)
  selN := mux
  ltW x y := nt (.out 1 (sbc x.d y.d (.out 1 (sbc x.c y.c (.out 1 (sbc x.b y.b (.out 1 (sbc x.a y.a (cs 1)))))))))
  lt x y := nt (.out 1 (sbc x y (cs 1)))
  add x y := .out 0 (alu x y (cs 0))
  sub x y := .out 0 (sbc x y (cs 1))
  bits bs := ap .xor (bitsT 0 bs)
  odd x := ap (.tst 0) [x]
  and := gt
  or p q := nt (gt (nt p) (nt q))
  not := nt
/-- terms that all vanish iff the check holds -/
def zeros : Chk (D Tm) Tm Tm → List Tm
  | .eqW g x y => (zip (fun a b => gt (x2 a b) g) x y).l
  | .eqN g x y => [gt (x2 x y) g]
  | .isT g b => [gt (nt b) g]
/-- variables: word i, number i, bit i -/
def vars : Fn Nat Nat Nat (D Tm) Tm Tm := ⟨fun i => ⟨ap (.var (6 * i)) [], ap (.var (6 * i + 1)) [], ap (.var (6 * i + 2)) [], ap (.var (6 * i + 3)) []⟩, fun i => ap (.var (6 * i + 4)) [], fun i => ap (.bit (6 * i + 5)) []⟩
/-! What the model's words must be for this algebra: 4 limbs, H = the chain of c from cv t on 1 to 30 words. -/
def cmpC (c : Cf) (n fl : Nat) (k p q : Dg) : Dg := (c 0 (n64 (n + 2 ^ 32 * fl)) k p q).1
def nat (x : Dg) : Nat := limbs ⟨x.a⟩ ⟨x.b⟩ ⟨x.c⟩ ⟨x.d⟩
structure Real (o : LedgerRules.Ops W) (c : Cf) (cv : Nat → Dg) (dec : Dg → W) (enc : W → Dg) : Prop where
  de : ∀ y, dec (enc y) = y
  ed : ∀ x, enc (dec x) = x
  H : ∀ t xs, short xs → o.H t (xs.map dec) = dec (chain (cmpC c) Z (cv t) xs)
  num : ∀ x, o.num (nat x) = dec x
  lt : ∀ x y, o.lt (dec x) (dec y) = decide (nat x < nat y)
/-- the same, on the tags with cv t != 0 only -/
structure RealOn (o : LedgerRules.Ops W) (c : Cf) (cv : Nat → Dg) (dec : Dg → W) (enc : W → Dg) : Prop where
  de : ∀ y, dec (enc y) = y
  ed : ∀ x, enc (dec x) = x
  H : ∀ t xs, short xs → std cv t → o.H t (xs.map dec) = dec (chain (cmpC c) Z (cv t) xs)
  M : ∀ a, cv mid ≠ Z → o.H mid [dec a] = dec (cmpC c 64 0 (cv mid) a Z)
  num : ∀ x, o.num (nat x) = dec x
  lt : ∀ x y, o.lt (dec x) (dec y) = decide (nat x < nat y)
theorem Real.on {o : LedgerRules.Ops W} {c cv dec enc} (h : Real o c cv dec enc) : RealOn o c (fun t => if t = mid then Z else cv t) dec enc :=
  ⟨h.1, h.2, fun t x s u => by rw [if_neg (bne_iff_ne.1 (Bool.and_eq_true_iff.1 u).2)]; exact h.3 t x s, fun _ n => (n (if_pos rfl)).elim, h.4, h.5⟩
def grp : List K → List Dg
  | a :: b :: c :: d :: l => ⟨a, b, c, d⟩ :: grp l
  | _ => []
def extH (o : LedgerRules.Ops W) (dec : Dg → W) (enc : W → Dg) (t : Nat) (x : List K) : List K := (enc (o.H t ((grp x).map dec))).l
/-- values of wires -/
def evF (ρ : Env) (dec : Dg → W) : Fn (D Tm) Tm Tm W UInt64 Bool := ⟨fun x => dec (mapD (·.v ρ) x), fun t => ⟨t.v ρ⟩, fun t => t.v ρ = 1⟩
end CompiledCircuits
