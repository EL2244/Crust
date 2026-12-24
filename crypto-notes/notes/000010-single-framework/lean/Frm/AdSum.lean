import Frm.AdDef
namespace Frm.Ad.Sum
open Skel Classical Lean.Grind
variable {Pt L N X O M A C : Type} [IntModule N] [IntModule X] [IntModule O] [IntModule M]

/-- The share of i is base i x + sh ω i. The weighted images of the shares of W l add up to φ l x. -/
structure Par (Pt L N X O : Type) [IntModule N] [IntModule X] [IntModule O] where
  W : L → List Pt
  z : L → Pt
  φ : L → X → O
  ψ : L → Pt → X → O
  base : Pt → X → X
  sh : N → Pt → X
  nodup : ∀ l, (W l).Nodup
  mem : ∀ l, z l ∈ W l
  add : ∀ l i a b, ψ l i (a + b) = ψ l i a + ψ l i b
  shAdd : ∀ a b i, sh (a + b) i = sh a i + sh b i
  recover : ∀ l ω x, (W l).foldr (fun i a => ψ l i (sh ω i + base i x) + a) 0 = φ l x

def net (W : List Pt) (Q : Pt → Pt → M) (i : Pt) : M := W.foldr (fun j a => (Q i j - Q j i) + a) 0
/-- The coins: those of the dealer, and one pad in O for each context and ordered pair. -/
abbrev U (Pt L N O : Type) := N × (L → Pt → Pt → O)
def U.add (u v : U Pt L N O) : U Pt L N O := (u.1 + v.1, fun l i j => u.2 l i j + v.2 l i j)

variable (P : Par Pt L N X O)
def share (ω : U Pt L N O) (x : X) (i : Pt) : X := P.sh ω.1 i + P.base i x
/-- The corrupted parties are unqualified (each value has a sharing that vanishes on them), and each set keeps an honest member. -/
def Safe (c : List Pt) : Prop := (∀ x, ∃ κ, ∀ j ∈ c, P.sh κ j + P.base j x = 0) ∧ ∀ l, ∃ j ∈ P.W l, j ∉ c
/-- The message of i reads its share and the pads that it holds. -/
def msg (ω : U Pt L N O) (x : X) (i : Pt) (l : L) : O := P.ψ l i (share P ω x i) + net (P.W l) (ω.2 l) i

/-- All parties of W l that are not corrupted asked on l, and there is one. -/
def Done (c : List Pt) (K : List (Pt × L)) (l : L) : Prop := (∀ j ∈ P.W l, j ∉ c → (j, l) ∈ K) ∧ ∃ j ∈ P.W l, j ∉ c
inductive IA (L : Type) | log | look (l : L)
inductive IC (Pt L O : Type) | log (K : List (Pt × L)) | val (o : Option O)

/-- The first party that is not corrupted, and the first such party that has not asked on l, if there is one. -/
noncomputable def hd (c : List Pt) (l : L) : Pt := ((P.W l).find? fun j => j ∉ c).getD (P.z l)
noncomputable def last (c : List Pt) (K : List (Pt × L)) (l : L) : Pt := ((P.W l).find? fun j => j ∉ c ∧ (j, l) ∉ K).getD (hd P c l)
/-- y at the ordered pair (a, b), and 0 elsewhere. -/
noncomputable def one (a b : Pt) (y : M) : Pt → Pt → M := fun i j => if i = a ∧ j = b then y else 0
abbrev IP (Pt L O A C α : Type) := Prog ((IA L ⊕ A) ⊕ Unit) ((IC Pt L O ⊕ C) ⊕ List Pt) α
/-- The value on a label, if it is revealed. -/
def peek : Option L → IP Pt L O A C (Option O)
  | some l => .ask (.inl (.inl (.look l))) fun a => match a with | .inl (.inl (.val o)) => .ret o | _ => Prog.fail
  | none => .ret none

end Frm.Ad.Sum
