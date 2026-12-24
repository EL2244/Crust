import MoulinProg.Layout
import Prog.Proof.Arith
/-! Values modulo p in arrays and byte strings, for p = P and p = q. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Lean.Grind Classical
noncomputable section
attribute [local instance] Semiring.natCast Ring.intCast

/-- p is P or q. -/
def Md (p : Nat) : Prop := p = 16291530649 ∨ p = 8380417
theorem Md.P : Md Fields.P := .inl rfl
theorem Md.q : Md Fields.q := .inr rfl
variable {p : Nat} [FermatPrime p]
/-- The scale: 2^44 modulo P, 1 modulo q. -/
def sc (p : Nat) [FermatPrime p] : Zp p := if p = 8380417 then 1 else 2 ^ 44
/-- The array a holds the n values f; IsP and IsQ are the cases P and q. -/
def IsV (a : Vec) (n : Nat) (f : Nat → Zp p) : Prop := Is a n fun i => (f i).val
/-- The same, with entries below 2^42 that are not reduced. -/
def IsL (a : Vec) (n : Nat) (f : Nat → FP) : Prop := a.size = n ∧ Bnd a (2 ^ 42) ∧ ∀ i, i < n → (nat (rd a i) : FP) = f i
/-- n words of s bytes from place o on; W8 and W4 are the cases (8, P) and (4, q). -/
def Wd (s : Nat) (a : Vec) (o n : Nat) (f : Nat → Zp p) : Prop := o + s * n ≤ a.size ∧ ∀ i, i < n → Num.le a.toList (o + s * i) s = (f i).val
/-- encP and encQ in one. -/
def encN (p : Nat) : List Nat → Bytes
  | a :: b :: l => if p = 8380417 then le 3 a ++ encN p (b :: l) else le 9 (a + 2 ^ 34 * b) ++ encN p l
  | [a] => le (if p = 8380417 then 3 else 5) a
  | [] => []
def encZ (l : List (Zp p)) : Bytes := encN p (l.map (·.val))
def lenZ (p n : Nat) : Nat := if p = 8380417 then 3 * n else lenP n
/-- The point of a place, and an element of an extension as its coefficients. -/
abbrev ptZ (p : Nat) [FermatPrime p] : Place → Zp p := placePt
def IsE {E : Type} [Lean.Grind.Field E] (X : Ext (Zp p) E) (a : Vec) (e : E) : Prop := IsV a X.dim (X.coord e)
/-- X is one of the extensions in use: degree 2^k, at most 16 for P and 32 for q, and Z^d = 17 or 5. -/
structure ExtOk {E : Type} [Lean.Grind.Field E] (X : Ext (Zp p) E) : Prop where
  pow : ∃ k, X.dim = 2 ^ k
  le : X.dim ≤ if p = 8380417 then 32 else 16
  root : X.Z ^ X.dim = X.emb (if p = 8380417 then 5 else 17)
/-- st is the stream of values of the call c under the key k. -/
def Src (o : Ops) (k : Bytes) (c : KCall K) (st : Nat → Zp p) : Prop :=
  Wf (.key k c) ∧ use (.key k c) = (if p = 8380417 then .modQ else .modP) ∧
    ∀ n, (st n).val = if p = 8380417 then (valQ o k c n).val else (valP o k c n).val
/-- The streams of the pad of place i over G under the label l. -/
def PadSrc (o : Ops) (i : Place) (G : List Place) (l : E2E.Lab) (rid : Y) (ks : Vec) (st : E2E.Lab → Place → Place → Nat → Zp p) : Prop :=
  ∀ j ∈ G, j ≠ i → if l = .late then Src o (pkAt ks j) (.late rid (lo i j) (hi i j) (decide (p = 8380417))) (st l (lo i j) (hi i j))
    else Src o (rkAt ks j) (.strm l (lo i j) (hi i j) (decide (p = 8380417))) (st l (lo i j) (hi i j))
/-- Outside the places lo to hi - 1, b is a. -/
def Keeps (a b : Vec) (lo hi : Nat) : Prop := b.size = a.size ∧ ∀ n, n < lo ∨ hi ≤ n → rd b n = rd a n
/-- The entries e of the places G stand in inp: that of number k at ix[base + place] + s1 if k < c, and + s2 if not. If own
is 1, the entry of i is v. -/
def Rows (i : Place) (G : List Place) (e : Place → List (Zp p)) (len : Nat) (v inp ix : Vec) (base c s1 s2 own : Nat) : Prop :=
  ∀ k (h : k < G.length), len ≤ (e G[k]).length ∧ if own = 1 ∧ G[k] = i then len ≤ v.size ∧ ∀ t, t < len → rd v t = ((e i).getD t 0).val
    else Has inp (rd ix (base + G[k].val) + if k < c then s1 else s2) (encZ (e G[k]))
end
end Threshold.JPf
