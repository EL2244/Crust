/-! Computable K = GF(2^64) on 64-bit words and F = K[y]/(y^3+y+1) on triples; meaning of glue rows. -/
namespace TowerField
abbrev K := BitVec 64
def xt (a : K) : K := (a <<< 1) ^^^ (if a.getLsbD 63 then 0x1b#64 else 0#64)
def go (b : K) : Nat → K → Nat → K
  | 0, _, _ => 0#64
  | n+1, a, i => (if b.getLsbD i then a else 0#64) ^^^ go b n (xt a) (i+1)
@[irreducible] def kmul (a b : K) : K := go b 64 a 0
def ksq : Nat → K → K
  | 0, a => a
  | n+1, a => ksq n (kmul a a)
@[ext] structure T where (c0 c1 c2 : K) deriving DecidableEq
def T.zero : T := ⟨0#64, 0#64, 0#64⟩
def fadd (a b : T) : T := ⟨a.c0 ^^^ b.c0, a.c1 ^^^ b.c1, a.c2 ^^^ b.c2⟩
/-- schoolbook product reduced by y^3 = y+1, y^4 = y^2+y -/
def fmul (a b : T) : T :=
  let p3 := kmul a.c1 b.c2 ^^^ kmul a.c2 b.c1
  let p4 := kmul a.c2 b.c2
  ⟨kmul a.c0 b.c0 ^^^ p3, kmul a.c0 b.c1 ^^^ kmul a.c1 b.c0 ^^^ p3 ^^^ p4, kmul a.c0 b.c2 ^^^ kmul a.c1 b.c1 ^^^ kmul a.c2 b.c0 ^^^ p4⟩
/-- a linear combination: (column = block*256+word, coefficient in F) -/
abbrev Lc := List (Nat × T)
def lcv (w : Nat → K) : Lc → T
  | [] => T.zero
  | e :: l => fadd (fmul e.2 ⟨w e.1, 0#64, 0#64⟩) (lcv w l)
structure Glue where
  mul : List (Lc × Lc × Lc)
  lin : List Lc
  dot : List (List (Lc × Lc) × Lc)
def dotv (w : Nat → K) : List (Lc × Lc) → T
  | [] => T.zero
  | e :: l => fadd (fmul (lcv w e.1) (lcv w e.2)) (dotv w l)
def Glue.Sat (g : Glue) (w : Nat → K) : Prop :=
  (∀ r ∈ g.mul, fmul (lcv w r.1) (lcv w r.2.1) = lcv w r.2.2) ∧ (∀ r ∈ g.lin, lcv w r = T.zero) ∧ (∀ r ∈ g.dot, dotv w r.1 = lcv w r.2)
instance (g : Glue) (w) : Decidable (g.Sat w) := by unfold Glue.Sat; infer_instance
end TowerField
