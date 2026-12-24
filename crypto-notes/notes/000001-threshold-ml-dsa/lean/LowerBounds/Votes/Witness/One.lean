import LowerBounds.Votes.Proof.Cert.HopA
/-! One secret, shown whole. -/

namespace LowerBounds.Votes.Cert.One
open Finset LowerBounds.Votes.Cert
open scoped BigOperators Classical

noncomputable section

abbrev Bs (s : ℕ) := Fin s → Bool

variable (s : ℕ)

def W1 : World (Bs s) Unit (Bs s) (Bs s) Unit 1 where
  w := fun _ => 1 / 2 ^ s
  w_nonneg := fun _ => by positivity
  w_sum := by simp [Fintype.card_bool, Fintype.card_fin]
  st := fun _ ω => ω
  own := fun _ => ()
  x := fun _ ω => ω
  own_det := fun _ _ _ h => h
  pub := fun _ => ()

def Sc1 : Scheme (W1 s) Empty (Bs s) s 1 0 where
  V := fun _ π ξ => .ask (.inl (0, ξ)) fun y => .ret (decide (y = π 0))
  enc := fun _ xs => .ret (xs 0)
  V_bnd := fun _ _ _ => Alg.bound_ask_succ fun _ => Alg.bound_ret _ _
  enc_bnd := fun _ _ => Alg.bound_ret _ _
  honest := by
    intro ω G
    refine ⟨by simp [pinsOf, W1], ?_, ?_⟩
    · intro a; fin_cases a; simp [W1]
    · intro b a hba; exact absurd hba (by fin_cases b; fin_cases a; simp)

end
end LowerBounds.Votes.Cert.One
