import MoulinHelped.Proof.Blame.LoadLined
import MoulinHelped.Proof.Packed.ShapeAll
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Call
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {f : ℕ}

theorem held_on_curve {x : Affine} {n m' : ℕ} (hx : KeptOnly t n x) (le : n ≤ place t true 11) {j : Party G} {o : PartyState G} {c : ℕ → Vals}
    (hc : cut (place t true 11, m') (points t j o true) = curve f c (G.point j)) : eval t j o x = ∑ m ∈ range (f + 1), (G.point j : Fp) ^ m *
      (x.linear (fun b n => if b then (c m n).1 else 0) + if m = 0 then x 0 else 0) := by
  have e : eval t j o x = x (∑ m ∈ range (f + 1), (G.point j : Fp) ^ m • fun (b : Bool) n => if b then (c m n).1 else 0) := by
    refine hx _ _ fun k hk _ => ?_
    have := congrArg (fun v => (v k).1) hc
    simp only [cut, if_pos (hk.trans_le le), vals_curve_fst] at this
    simp [this, Finset.sum_apply]
  rw [e, congrFun (AffineMap.decomp x)]
  simp [map_sum, mul_add, sum_add_distrib]
theorem lined_ended (ok : Ok t) (h3 : Test t γ 3) {o : Party G → PartyState G}
    (h : ∃ c, ∀ j ∈ t.holders \ G.corrupt, cut (place t true 11, (count t true).2 - 16) (points t j (o j) true) = curve t.f c (G.point j))
    (pad : Party G → Vals) (u : ℕ → Vals) : Lined t.afterCommit fun j =>
      Function.update ((ended t γ).out j (o j) + Pi.single .pad (pad j)) .key (curve t.f u (G.point j)) := by
  obtain ⟨c, hc⟩ := h
  have sh := shapes G t ok γ h3
  unfold Lined
  rw [Task.after_old, Task.after_f]
  refine lined_pi fun x => ?_
  by_cases h1 : x = .pad
  · exact ⟨0, fun j _ => by simp [h1, curve]⟩
  by_cases h2 : x = .key
  · exact ⟨u, fun j _ => by subst h2; simp⟩
  simp only [Function.update_of_ne h1, Function.update_of_ne h2, Pi.add_apply, Pi.single_eq_of_ne h1, add_zero]
  refine lined_pi fun k => ?_
  have zero (j : Party G) : (0 : Fq) = ∑ m ∈ range (t.f + 1), (G.point j : Fq) ^ m * 0 := by simp
  have low (j) (hj : j ∈ t.holders \ G.corrupt) := held_on_curve (sh.outs x k) (place_mono t true (by omega)) (hc j hj)
  cases x
  case nonce τ =>
    refine lined_twin (β := fun m => if (coinOf t γ τ).isSome ∧ k < 2816 then (c m (2816 * candidateOf t (γ 3) τ + k)).2 else 0) low fun j hj => ?_
    dsimp only
    split_ifs with p
    · have := congrArg (fun v => (v (2816 * candidateOf t (γ 3) τ + k)).2) (hc j hj)
      have b := live_lt (t := t) (γ 3) τ (by have := (sized ok).units; unfold Task.candidates; omega)
      simp only [cut, vals_curve_snd] at this
      rwa [if_pos (by simp only [count, if_true]; omega)] at this
    · simp
  case macKeys =>
    refine lined_twin (β := fun m => if k < t.macCount.2 then (c m (2816 * t.candidates + k)).2 else 0) low fun j hj => ?_
    dsimp only
    split_ifs with p
    · have := congrArg (fun v => (v (2816 * t.candidates + k)).2) (hc j hj)
      simp only [cut, vals_curve_snd] at this
      rwa [if_pos (by simp only [count, if_true]; omega)] at this
    · simp
  all_goals exact lined_twin low fun j _ => zero j

end MoulinHelped.Packed.Call
