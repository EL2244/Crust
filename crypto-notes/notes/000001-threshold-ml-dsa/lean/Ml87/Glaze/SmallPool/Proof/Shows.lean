import Ml87.Glaze.SmallPool.Proof.Gives
-- At the constants of ML-DSA-87.
/-! # What a further opened square and a mask that serves twice show -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Function
open Finset hiding image
open Moulin (Fp)
variable {r : Request} {x : Shape} {v : Atoms Fp} {z : ℕ → Bool}

/-- An And of two bits in round 1 opens their sum less its mask. -/
theorem first_round (h₁ : 4 ≤ r.n) (h₂ : r.n ≤ 23) (hc : ¬ x.c) (tr : v.Exact r x ∧ v.Signs r z ∧ v.Opened r x) {j a} (g : (gates r.n r.w x 1)[j]? = some (.and (entry a) (entry (a + 1)) (entry (a + 1))))
    (k : known r.n r.w x 0 (entry a) = some (2 ^ a) ∧ known r.n r.w x 0 (entry (a + 1)) = some (2 ^ (a + 1))) : v.t 0 j = (z a).toNat + (z (a + 1)).toNat - v.x (mask j) := by
  obtain ⟨b, ha, -⟩ := wired r.w h₁ h₂ fun q => hc q.1
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 g
  have := opened_iff.1 tr.2.2 0 (by omega) j lt
  have kn := known_value b tr.1 tr.2.1 tr.2.2 0 (Nat.zero_le _)
  rw [List.getD_eq_getElem _ _ lt, e, Gate.sum, kn _ _ k.1, kn _ _ k.2, ind_pow, ind_pow, show served r.n r.w x 0 + j = j from zero_add j] at this
  rw [this]; cases z a <;> cases z (a + 1) <;> simp
theorem first_gates : ∀ n ∈ Icc 4 23, ∀ w l h t, let x := flags false l h t; let a := half n
    ((gates n w x 1)[0]? = some (.and (entry 0) (entry 1) (entry 1)) ∧ known n w x 0 (entry 0) = some (2 ^ 0) ∧ known n w x 0 (entry 1) = some (2 ^ 1)) ∧
    (t = false → (gates n w x 1)[1]? = some (.and (entry a) (entry (a + 1)) (entry (a + 1))) ∧ known n w x 0 (entry a) = some (2 ^ a) ∧ known n w x 0 (entry (a + 1)) = some (2 ^ (a + 1))) := by
  decide +kernel
theorem squareShows : SquareShows := fun r x v v' z z' h₁ h₂ hc ⟨a, b, t⟩ q hm => by
  have g := (first_gates _ (mem_Icc.2 ⟨h₁, h₂⟩) r.w x.l x.h x.t).1
  rw [← (Bool.not_eq_true _).mp hc] at g
  have e := (first_round h₁ h₂ hc a g.1 g.2).symm.trans (t ▸ first_round h₁ h₂ hc b g.1 g.2)
  have m : 0 < masks r.n r.w x := served_lt (s := 0) (j := 0) (lt_max_of_lt_right (by have := Bool.toNat_le (x.l && x.h); omega)) (List.getElem?_eq_some_iff.1 g.1).1
  rw [a.1 _ _ (.inl ⟨0, m, rfl, rfl⟩), b.1 _ _ (.inl ⟨0, m, rfl, rfl⟩), mul_self_eq_mul_self_iff] at q
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, zero_add] at hm e
  rcases q with q | q
  · rw [q, sub_left_inj] at e
    revert e; cases z 0 <;> cases z 1 <;> cases z' 0 <;> cases z' 1 <;> decide
  · rw [show 2 * v.x (mask 0) = (z 0).toNat + (z 1).toNat - ((z' 0).toNat + (z' 1).toNat) by linear_combination q - e] at hm
    revert hm; cases z 0 <;> cases z 1 <;> cases z' 0 <;> cases z' 1 <;> decide
theorem twiceShows : TwiceShows := fun r x v v' z z' h₁ h₂ hc ht ⟨a, b, t⟩ q q' => by
  obtain ⟨g, g'⟩ := first_gates _ (mem_Icc.2 ⟨h₁, h₂⟩) r.w x.l x.h x.t
  replace g' := g' ((Bool.not_eq_true _).mp ht)
  rw [← (Bool.not_eq_true _).mp hc] at g g'
  have e := (first_round h₁ h₂ hc a g.1 g.2).symm.trans (t ▸ first_round h₁ h₂ hc b g.1 g.2)
  have e' := (first_round h₁ h₂ hc a g'.1 g'.2).symm.trans (t ▸ first_round h₁ h₂ hc b g'.1 g'.2)
  intro h
  have : ((z 0).toNat + (z (0 + 1)).toNat + ((z' h).toNat + (z' (h + 1)).toNat) : Fp) = (z' 0).toNat + (z' (0 + 1)).toNat + ((z h).toNat + (z (h + 1)).toNat) := by
    linear_combination e - e' + q - q'
  revert this; rw [zero_add]
  cases z 0 <;> cases z 1 <;> cases z' 0 <;> cases z' 1 <;> cases z h <;> cases z (h + 1) <;> cases z' h <;> cases z' (h + 1) <;> decide

end Glaze.Game.Joined.OnEngine.Squares
