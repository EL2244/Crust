import LowerBounds.Votes.Proof.Cert.Greedy
/-! The three steps of the proof, as statements. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

namespace Adv
variable {Party S P Y C : Type}

def ofAlg : Alg P Y C → Adv Party S P Y C
  | .ret c => out c
  | .ask p k => call p fun y => ofAlg (k y)
end Adv

variable {Ω Party S X Pub O Y : Type} [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] {m : ℕ}

variable {W : World Ω Party S X Pub m} {s QV QE : ℕ}


def gOf (W : World Ω Party S X Pub m) (ω : Ω) (p : Fin m → Y) (F : Pt m X O → Y) : Pt m X O → Y
  | .inl (a, v) => if W.x a ω = v then p a else F (.inl (a, v))
  | .inr o => F (.inr o)

namespace World
def cell (W : World Ω Party S X Pub m) (ω : Ω) : Finset Ω := univ.filter fun ω' => W.pub ω' = W.pub ω

def lc (W : World Ω Party S X Pub m) (θ : ℝ) (ω : Ω) : List (Pt m X O) → Finset Ω → ℕ
  | [], _ => 0
  | .inl (a, v) :: L, K =>
      if W.Det K a then lc W θ ω L K
      else if W.x a ω = v then lc W θ ω L (W.clo θ (W.addSt K (W.own a) ω) ω) + 1
      else lc W θ ω L K
  | .inr _ :: L, K => lc W θ ω L K

def delta (W : World Ω Party S X Pub m) (θ : ℝ) (g : ℕ) : ℝ :=
  ∑ ω, W.w ω * if (W.greedy θ (W.cell ω) ω).2 ≤ g then 1 else 0
end World

def PL (Sc : Scheme W O Y s QV QE) (θ : ℝ) (r : ℕ) : ℝ :=
  ∑ ω, W.w ω * ((univ.filter fun t : (Fin m → Y) × (Pt m X O → Y) × Cert s =>
    r ≤ W.lc θ ω ((Sc.V (W.pub ω) t.1 t.2.2).asked (gOf W ω t.1 t.2.1)) (W.clo θ (W.cell ω) ω)).card /
      ((Fintype.card (Fin m → Y) : ℝ) * Fintype.card (Pt m X O → Y) * 2 ^ s))

def HopA (θ : ℝ) (g : ℕ) : Prop := W.delta θ g ≤ 5 / 6 + 1 / 2 ^ 9
def HopB (Sc : Scheme W O Y s QV QE) (θ : ℝ) (g : ℕ) : Prop :=
  PL Sc θ (g + 1) ≤ (QV.choose (g + 1) : ℝ) * (θ / (1 - QV * θ)) ^ (g + 1)
def HopC (Sc : Scheme W O Y s QV QE) (θ : ℝ) (g : ℕ) : Prop :=
  (1 - W.delta θ g) / 2 ^ s ≤ PL Sc θ (g + 1)

end
end LowerBounds.Votes.Cert
