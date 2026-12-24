import Common.Hops.Proof.Basic
import Rime.Mldsa87.Masked.Proof.Box.Base
import Rime.Mldsa87.Masked.Proof.Box.FlipStep
open Rime.Constants
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Flip
open Classical Function Shared.Games Common
open scoped ENNReal
variable {F : Frame} {G : Bytes → Out} {φ : Figures}
def Bad (L : List (Option Pick)) : Prop :=
  (∃ (m n : ℕ) (p p' : Pick), m ≠ n ∧ L[m]? = some (some p) ∧ L[n]? = some (some p') ∧ p.point = p'.point) ∨
    ∃ p, some p ∈ L ∧ p.ctilde = List.replicate 64 0
theorem bad_append {L : List (Option Pick)} {q : Option Pick} (h : Bad (L ++ [q])) :
    Bad L ∨ ∃ p, q = some p ∧ ((∃ p', some p' ∈ L ∧ p.point = p'.point) ∨ p.ctilde = List.replicate 64 0) := by
  have at' {m : ℕ} {x} (hm : (L ++ [q])[m]? = some x) : L[m]? = some x ∨ m = L.length ∧ q = x := by
    rcases lt_trichotomy m L.length with k | rfl | k
    · exact .inl (by rwa [List.getElem?_append_left k] at hm)
    · exact .inr ⟨rfl, by simpa using hm⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at hm; cases hm
  rcases h with ⟨m, n, p, p', ne, hm, hn, e⟩ | ⟨p, hp, e⟩
  · rcases at' hm with hm | ⟨em, hm⟩ <;> rcases at' hn with hn | ⟨en, hn⟩
    · exact .inl (.inl ⟨m, n, p, p', ne, hm, hn, e⟩)
    · exact .inr ⟨p', hn, .inl ⟨p, List.mem_of_getElem? hm, e.symm⟩⟩
    · exact .inr ⟨p, hm, .inl ⟨p', List.mem_of_getElem? hn, e⟩⟩
    · exact (ne (em.trans en.symm)).elim
  · rcases List.mem_append.1 hp with hp | hp
    · exact .inl (.inr ⟨p, hp, e⟩)
    · exact .inr ⟨p, (List.mem_singleton.1 hp).symm, .inr e⟩
theorem chance_mean {β : Type} (p : PMF β) (E : β → Prop) : chance p E = mean p fun x => ind (E x) := by
  rw [chance, PMF.toOuterMeasure_apply]
  exact tsum_congr fun x => by by_cases h : E x <;> simp [Set.indicator, h]
theorem point_le (fit : F.Fit φ) (A : Mat) (a : Try F.t) (y : Bytes) :
    mean (unif (Vec 8 Fq)) (fun w => ind (∃ j, points a.mu (a.cells F A w) j = y)) ≤ .ofReal φ.cell := by
  by_cases h : ∃ w j, points a.mu (a.cells F A w) j = y
  · obtain ⟨w₀, j₀, rfl⟩ := h
    refine le_trans (mean_mono _ fun w _ => ind_mono fun ⟨j, e⟩ => ?_) ((chance_mean _ _).ge.trans
      (fit.1.cell A a.off ((a.cells F A w₀).w1 j₀)))
    exact ⟨j, (points_eq e).2⟩
  · exact (mean_le _ fun w _ => le_of_eq (if_neg fun k => h ⟨w, k⟩)).trans zero_le
theorem points_le (fit : F.Fit φ) (A : Mat) (a : Try F.t) (L : List (Option Pick)) :
    mean (unif (Vec 8 Fq)) (fun w => ind (∃ p, some p ∈ L ∧ ∃ j, points a.mu (a.cells F A w) j = p.point)) ≤
      L.length * .ofReal φ.cell := by
  induction L with
  | nil => exact mean_le _ fun w _ => by simp
  | cons q L ih =>
    refine le_trans (mean_mono _ fun w _ => (ind_mono fun ⟨p, hp, e⟩ => ?_).trans (ind_or_le
      (∃ j, points a.mu (a.cells F A w) j = (q.map (·.point)).getD [])
      (∃ p, some p ∈ L ∧ ∃ j, points a.mu (a.cells F A w) j = p.point))) ?_
    · rw [mean_add, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact add_le_add ih (point_le fit A a _)
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact .inl e
      · exact .inr ⟨p, hp, e⟩
theorem zero_le_eight (z : Bytes) : mean (unif (Fin 8 → Out)) (fun o => ind (∃ j, take 64 (o j) = z)) ≤ 8 / 2 ^ 512 := by
  have one (j : Fin 8) : mean (unif (Fin 8 → Out)) (fun o => ind (take 64 (o j) = z)) ≤ 1 / 2 ^ 512 := by
    rw [← mean_unif_congr (Equiv.funSplitAt j Out).symm, mean_unif_prod]
    simpa using mean_take_set 64 (by norm_num) {z} 1 (by simp)
  calc _ ≤ mean (unif (Fin 8 → Out)) fun o => ∑ j, ind (take 64 (o j) = z) := mean_mono _ fun o _ => by
        by_cases h : ∃ j, take 64 (o j) = z
        · obtain ⟨j, e⟩ := h
          exact (ind_le_one _).trans ((ind_mono (p := True) fun _ => e).trans' ind_true.ge |>.trans
            (Finset.single_le_sum (f := fun j => ind (take 64 (o j) = z)) (fun _ _ => zero_le) (Finset.mem_univ j)))
        · simp [h]
    _ ≤ ∑ _j : Fin 8, 1 / 2 ^ 512 := by rw [mean_sum]; exact Finset.sum_le_sum fun j _ => one j
    _ = _ := by simp [div_eq_mul_inv]
theorem picks_seen {l : List Att} {n i : ℕ} {b : Att} (h : l[n]? = some b) :
    (l.set n { b with seen := insert i b.seen }).map (·.pick) = l.map (·.pick) := by
  refine List.ext_getElem? fun m => ?_
  by_cases e : n = m
  · subst e; obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.1 h; simp [k]
  · simp [List.getElem?_set_ne e]
def risk (F : Frame) (φ : Figures) (s : State) : ℝ≥0∞ := ind (Bad (s.atts.map (·.pick))) +
  (F.na - s.atts.length : ℕ) * (F.na * .ofReal φ.cell + 8 / 2 ^ 512)
theorem risk_falls (fit : F.Fit φ) (x : Call F.t) (s : State) : Common.avg (law F G x s) (fun r => risk F φ r.2) ≤ risk F φ s := by
  rw [Hop.avg_eq_mean]
  rcases x with y | r | a | ⟨n, i⟩
  · rw [law_f, mean_map]; exact (mean_const _ (risk F φ s)).le
  · rw [law_deal, mean_pure]; split_ifs <;> rfl
  · by_cases k : s.dealt = none ∨ ¬ Ready F a s
    · rw [law_idle k, mean_pure]
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (not_or.1 k).1
    have r := not_not.1 (not_or.1 k).2
    have lt := r.2.1
    rw [law_draw hd r]
    refine mean_le _ fun cs _ => ?_
    set L := s.atts.map (·.pick) with hL
    set c : ℝ≥0∞ := F.na * .ofReal φ.cell + 8 / 2 ^ 512
    calc _ ≤ mean (unif (Vec 8 Fq)) fun w => mean (unif (Fin 8 → Out)) fun o =>
          (ind (Bad L) + (F.na - (s.atts.length + 1) : ℕ) * c) +
            (ind (∃ p, some p ∈ L ∧ ∃ j, points a.mu (a.cells F s.A w) j = p.point) +
              ind (∃ j, take 64 (o j) = List.replicate 64 0)) := by
          refine mean_mono _ fun w _ => mean_mono _ fun o _ => mean_le _ fun ch _ => mean_le _ fun Z _ => ?_
          simp only [risk, grown, List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
          rw [add_right_comm]
          refine add_le_add ((ind_mono fun h => ?_).trans ((ind_or_le _ _).trans (add_le_add le_rfl (ind_or_le _ _)))) le_rfl
          refine (bad_append h).imp_right fun ⟨p, hp, e⟩ => ?_
          obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hp
          exact e.imp (fun ⟨p', h', e⟩ => ⟨p', h', j, e⟩) fun e => ⟨j, e⟩
      _ ≤ (ind (Bad L) + (F.na - (s.atts.length + 1) : ℕ) * c) + c := by
          simp only [mean_add, mean_const]
          refine add_le_add le_rfl (add_le_add ((points_le fit _ a L).trans (mul_le_mul_left ?_ _)) (zero_le_eight _))
          simpa [hL] using lt.le
      _ = _ := by
          rw [risk, add_assoc, show F.na - s.atts.length = F.na - (s.atts.length + 1) + 1 by omega, Nat.cast_succ, add_mul, one_mul]
  · rw [law_peek, mean_pure]
    unfold peeked; split
    · split_ifs
      · simp only [risk, picks_seen ‹_›, List.length_set]; rfl
      · rfl
    · rfl
end Rime.Mldsa87.MaskedForm.Core.Flip
