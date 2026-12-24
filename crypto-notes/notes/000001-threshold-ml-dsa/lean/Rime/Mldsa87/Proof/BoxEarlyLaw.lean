import Rime.Mldsa87.Proof.BoxSpec
import Rime.Proof.Box.GuardRedraw
import Rime.Proof.OpenSessions.RenewLaw
open Common.Hop Rime.Constants Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Mldsa87.Box.Soon
open Classical Function Shared.Games Shared.GamesRime Common Rime.Core.Mix Rime.Sess.Renew
open scoped ENNReal
section
variable (G : Setting)
def Passes (E : Pair) : Prop := G.t < G.n ∨ G.redraw (scaled E)
theorem piece_split (l : List (Fin 64)) : ∃ w : Fin 64 → ℝ≥0∞, ∀ r E,
    pieceLaw G l (some (r, E)) = w r * if Passes G E then tryLaw G (some E) else 0 := by
  induction l with
  | nil => exact ⟨0, fun r E => by simp [pieceLaw, pure_at]⟩
  | cons a l ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨fun r => (if r = a then 1 else 0) + chance (tryLaw G) (∃ E ∈ ·, ¬ Passes G E) * w r, fun r E => ?_⟩
    rw [pieceLaw, PMF.bind_apply, add_mul, mul_assoc, ← hw, ← avg_event, mul_comm (Common.avg _ _), ← avg_mul]
    have one : (if r = a then (1 : ℝ≥0∞) else 0) * (if Passes G E then tryLaw G (some E) else 0) =
        Common.avg (tryLaw G) fun x => if x = some E ∧ r = a ∧ Passes G E then 1 else 0 := by
      rw [Common.avg, tsum_eq_single (some E) fun x hx => by simp [hx]]
      by_cases h : r = a <;> by_cases h' : Passes G E <;> simp [h, h']
    rw [one, ← avg_add]
    refine tsum_congr fun x => congrArg _ ?_
    rcases x with _ | E'
    · simp [pure_at]
    · by_cases h : Passes G E'
      · have h' : G.t < G.n ∨ G.redraw (scaled E') := h
        simp only [h', if_true, Option.mem_def, Option.some.injEq, exists_eq_left', h, not_true, if_false, mul_zero, add_zero]
        by_cases e : E' = E
        · subst e; by_cases e : r = a <;> simp [e, h, pure_at]
        · simp [e, Ne.symm e, pure_at]
      · have h' : ¬ (G.t < G.n ∨ G.redraw (scaled E')) := h
        have e : ¬ (E' = E ∧ r = a ∧ Passes G E) := fun ⟨a, _, c⟩ => h (a ▸ c)
        simp only [h', if_false, Option.mem_def, Option.some.injEq, exists_eq_left', h, not_false_eq_true, if_true, e, mul_one,
          zero_add]
theorem weight_le {w : Fin 64 → ℝ≥0∞} (hw : ∀ r E, pieceLaw G (List.finRange 64) (some (r, E)) =
    w r * if Passes G E then tryLaw G (some E) else 0) (r : Fin 64) :
    w r * chance (tryLaw G) (∃ E ∈ ·, Passes G E) ≤ count G r := by
  have e : chance (tryLaw G) (∃ E ∈ ·, Passes G E) = ∑' E, if Passes G E then tryLaw G (some E) else 0 := by
    rw [← avg_event, Common.avg, ← (Option.some_injective _).tsum_eq fun x hx => ?_]
    · exact tsum_congr fun E => by by_cases h : Passes G E <;> simp [h]
    · rcases x with _ | E
      · simp at hx
      · exact ⟨E, rfl⟩
  rw [e, ← ENNReal.tsum_mul_left, count, PMF.map_apply]
  refine le_trans (ENNReal.tsum_le_tsum fun E => ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun E => some (r, E)) (fun a b h => by simpa using h) _)
  rw [← hw, if_pos (by simp)]
  exact (given_mul (E := (·.isSome)) rfl).trans (mul_le_of_le_one_left zero_le (Core.Mix.chance_le_one ..))
theorem try_le (E : Pair) : tryLaw G (some E) ≤
    chance (tryLaw G) (·.isSome) * G.dist.given E :=
  (given_mul (E := (·.isSome)) rfl).trans (mul_le_mul_right (le_map _ (·.getD 0) (some E)) _)
theorem piece_le (r : Fin 64) (E : Pair) : pieceLaw G (List.finRange 64) (some (r, E)) ≤
    .ofReal (1 / passRate G) * (count G r * G.dist.given E) := by
  obtain ⟨w, hw⟩ := piece_split G (List.finRange 64)
  have c := weight_le G hw r
  rw [hw]
  split_ifs with p
  swap
  · simp
  by_cases z : tryLaw G (some E) = 0
  · simp [z]
  refine (mul_le_mul_right (try_le G E) _).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  by_cases h : G.t < G.n ∨ ∀ x, G.redraw x
  · have e : (fun x : Option Pair => ∃ E ∈ x, Passes G E) = fun x => x.isSome = true :=
      funext fun x => by have := fun y => h.imp_right (· (scaled y)); cases x <;> simp [Passes, this]
    rw [e] at c
    rw [passRate, if_pos h]; simpa using c
  · have e : (fun x : Option Pair => ∃ E ∈ x, Passes G E) = fun x => ∃ E ∈ x, G.redraw (scaled E) = true :=
      funext fun x => by simp [Passes, (not_or.1 h).1]
    rw [e] at c
    rw [passRate, if_neg h]
    generalize hx : chance (tryLaw G) (fun x => ∃ E ∈ x, G.redraw (scaled E) = true) = x at c ⊢
    have x1 : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hx ▸ chance_le_one ..)
    by_cases x0 : x = 0
    · have : tryLaw G (some E) ≤ x := by
        rw [← hx, ← avg_event]
        exact le_trans (by simp [p.resolve_left (not_or.1 h).1]) (ENNReal.le_tsum (some E))
      exact (z (le_antisymm (x0 ▸ this) zero_le)).elim
    · rw [one_div, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos x0 x1), ENNReal.ofReal_toReal x1]
      refine (mul_le_of_le_one_right zero_le (Core.Mix.chance_le_one ..)).trans ?_
      rw [← one_mul (w r), ← ENNReal.inv_mul_cancel x0 x1, mul_assoc, mul_comm x]
      exact mul_le_mul_right c _
theorem avg_piece (F : Option (Fin 64 × Pair) → ℝ≥0∞) (h : F none ≤ 0) : Common.avg (pieceLaw G (List.finRange 64)) F ≤
    .ofReal (1 / passRate G) * Common.avg (count G) fun r => Common.avg G.dist.given fun E => F (some (r, E)) := by
  rw [Common.avg, ← (Option.some_injective _).tsum_eq fun x hx => ?_, ENNReal.tsum_prod', Common.avg, ← ENNReal.tsum_mul_left]
  · refine ENNReal.tsum_le_tsum fun r => ?_
    rw [Common.avg, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun E => (mul_le_mul_left (piece_le G r E) _).trans (by simp only [mul_assoc, le_refl])
  · rcases x with _ | E
    · simp [le_antisymm h zero_le] at hx
    · exact ⟨E, rfl⟩
theorem passRate_nonneg : 0 ≤ 1 / passRate G := by
  unfold passRate; split_ifs
  · norm_num
  · exact one_div_nonneg.2 ENNReal.toReal_nonneg
end
variable {α β : Type} {n : ℕ} {ρ : Row}
theorem mean_each_some (d : α) (p : Fin n → PMF (Option α)) (G : (Fin n → α) → ℝ≥0∞) :
    mean (each n p) (fun x => if ∀ j, (x j).isSome then G (fun j => (x j).getD d) else 0) =
      (∏ j, rate (p j) (·.isSome)) * mean (each n fun j => (given (p j) (·.isSome)).map (·.getD d)) G := by
  induction n with
  | zero => simp [each, Subsingleton.elim _ (Fin.elim0 : Fin 0 → α)]
  | succ n ih =>
    rw [mean_succ, mean_succ, Fin.prod_univ_succ, mul_assoc, ← mean_mul, mean_map, ← mean_given]
    refine congrArg _ (funext fun a => ?_)
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    by_cases t : a.isSome
    · simp only [t, true_and, if_true]
      refine Eq.trans (congrArg _ (funext fun w => if_congr Iff.rfl (congrArg G (funext fun j => ?_)) rfl))
        (ih (fun j => p j.succ) fun w => G (Fin.cons (a.getD d) w))
      cases j using Fin.cases <;> rfl
    · simp [t]
theorem each_map' (p : Fin n → PMF α) (f : Fin n → α → β) :
    (each n p).map (fun v k => f k (v k)) = each n fun k => (p k).map (f k) := by
  induction n with
  | zero => exact (PMF.pure_map _ _).trans (congrArg _ (Subsingleton.elim _ _))
  | succ n ih =>
    show ((p 0).bind fun a => (each n fun j => p j.succ).bind fun w => PMF.pure (Fin.cons a w : Fin (n + 1) → α)).map _ =
      ((p 0).map (f 0)).bind fun a => (each n fun j => (p j.succ).map (f j.succ)).bind fun w => PMF.pure (Fin.cons a w : Fin (n + 1) → β)
    rw [PMF.bind_map, PMF.map_bind, ← ih (fun j => p j.succ) fun j => f j.succ]
    refine congrArg _ (funext fun a => ?_)
    rw [comp_apply, PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext fun w => (PMF.pure_map _ _).trans (congrArg _ (funext fun j => ?_)))
    cases j using Fin.cases <;> rfl
theorem each_support {f : Fin n → PMF β} {x : Fin n → β} (h : x ∈ (each n f).support) (k : Fin n) : x k ∈ (f k).support := by
  rw [PMF.mem_support_iff, each_apply] at h
  exact fun z => h (Finset.prod_eq_zero (Finset.mem_univ k) z)
theorem avg_body (F : Option (Body ρ) → ℝ≥0∞) : Common.avg (bodyLaw ρ) F =
    Common.avg (voidLaw ρ) fun v => if v then F none else Common.avg (bodies ρ false) fun b => F (some b) := by
  let p (j : Fin ρ.slots) := (unif Strings).map (ρ.draw j)
  let mk (v : Fin ρ.slots → Pair) : Body ρ :=
    ⟨fun k => v ((k.castAdd _).castAdd _), fun k => v ((k.natAdd _).castAdd _), fun a => v (a.natAdd _)⟩
  have e (G : Option (Body ρ) → ℝ≥0∞) : Common.avg (bodyLaw ρ) G = (Common.avg (each ρ.slots p) fun x => if ∀ j, (x j).isSome then 0 else G none) +
      (∏ j, rate (p j) (·.isSome)) * Common.avg (bodies ρ false) fun b => G (some b) := by
    have := mean_each_some 0 p fun v => G (some (mk v))
    rw [bodyLaw, ← each_unif, avg_map', bodies, avg_map']
    refine Eq.trans ?_ (congrArg _ this)
    rw [← avg_eq_mean, ← avg_add, ← each_map' _ fun j => ρ.draw j, avg_map']
    refine congrArg _ (funext fun X => ?_)
    unfold Body.of
    split_ifs <;> simp [mk]
  rw [voidLaw, avg_map', e, e]
  simp [avg_const]
theorem cores_support {b : Body ρ} (h : b ∈ (bodies ρ false).support) (k : Fin ρ.K) :
    b.x k ∈ (sampLaw (32 * ρ.V, 1) (ρ.V, 1)).support := by
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have := each_support hv ((k.castAdd _).castAdd _)
  simpa [Row.width] using this
theorem flags_eq (c : Fin ρ.K → Option Challenge) (N : Pair) (x : Cores ρ)
    (cut : ∀ k, ∀ y ∈ c k, ∀ u, Constants.acceptCut ρ.Z ρ.L ρ.lnMZ y N (x k) u = accept ρ.Z ρ.L ρ.lnMZ y N (x k) u) :
    flags c N x = (unif (Fin ρ.K → Fin 64 → B 8)).map fun r k => (c k).any fun y => accept ρ.Z ρ.L ρ.lnMZ y N (x k) (r k) := by
  rw [← each_unif, each_map' _ fun k u => (c k).any fun y => accept ρ.Z ρ.L ρ.lnMZ y N (x k) u, flags]
  refine congrArg _ (funext fun k => ?_)
  cases e : c k with
  | none => exact (PMF.map_const _ _).symm
  | some y =>
    have : Constants.acceptCut ρ.Z ρ.L ρ.lnMZ y N (x k) = accept ρ.Z ρ.L ρ.lnMZ y N (x k) := funext (cut k y e)
    simp only [Option.elim, Option.any, Constants.flagLaw, this]
end Rime.Mldsa87.Box.Soon
