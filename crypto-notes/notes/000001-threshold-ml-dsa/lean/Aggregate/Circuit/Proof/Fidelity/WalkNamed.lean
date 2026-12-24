import Aggregate.Circuit.Proof.Fidelity.Run
import Aggregate.Circuit.Proof.Fidelity.WalkRules
import Aggregate.Circuit.Statement.Fidelity.Distributions

open Classical Finset

namespace Aggregate.Iop.Fidelity.Walk

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fields

theorem named_of {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4)
    (hw : X.wd = word) (hb : X.band = pinned.band) (hy : ∀ i, φ (X.O.y i) = Y ^ i) : Named X φ := by
  obtain ⟨-, -, -, -, inj, sur, band⟩ := limb_words
  have e : ∀ v : Fin 4 → K, φ (elem X (List.ofFn v)) =
      ∑ p ∈ range 4, algebraMap K E4 ((List.ofFn v).getD p 0) * Y ^ p := fun v => by
    simp only [elem, map_sum, map_mul, AlgHom.commutes, hy]
  refine ⟨⟨fun a b h => Fin.ext (inj a.2 b.2 (by rw [hw] at h; exact h)), fun k => ?_⟩,
    ⟨fun a b h => ?_, fun z => ?_⟩, fun g hg n h => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := sur k
    exact ⟨⟨n, hn⟩, by rw [hw]; rfl⟩
  · have := powers_free (fun p => (List.ofFn a).getD p 0 - (List.ofFn b).getD p 0) (by
      simp only [map_sub, sub_mul, sum_sub_distrib]; rw [← e, ← e]; exact sub_eq_zero.2 h)
    funext i
    have h1 := sub_eq_zero.1 (this i i.2)
    rwa [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn,
      List.getElem_ofFn] at h1
  · refine ⟨fun i => limb4 z i, ?_⟩
    dsimp only
    rw [e]; conv_rhs => rw [limbs4 z]
    simp [sum_range_succ, List.ofFn_succ]
  · rw [hw, hb] at h
    have h0 : limbs.wd (n &&& (2 ^ g - 1)) = limbs.wd 0 := (band _ _).symm.trans (h.trans (by
      simp [limbs, word]))
    have h1 := inj (lt_of_le_of_lt Nat.and_le_left n.2) (Nat.two_pow_pos 64) h0
    rw [Nat.and_two_pow_sub_one_eq_mod] at h1
    unfold passes
    rw [Nat.mod_eq_of_lt hg, Nat.div_eq_of_lt hg]
    exact ⟨h1, Nat.mod_lt _ (by norm_num)⟩

theorem named_limbs (u : (ℕ → K) → ℕ → K) : Named { limbs with U := u } embAlg :=
  named_of _ _ rfl rfl emb_yPow

end Aggregate.Iop.Fidelity.Walk
