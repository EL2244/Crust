import MoulinMajority.Proof.AlgJudge
import MoulinMajority.Proof.Selection.SmallJudge
import MoulinMajority.Proof.Selection.SureJudge
import MoulinMajority.Witness.Controls.JudgeRost
open Moulin
noncomputable section
namespace MoulinMajority.Ablation.Judge
open Classical Finset Moulin.Proof

abbrev xC : Party (rost 5 5) → Vals := pts _ [6, 2]
abbrev SC : List (Party (rost 5 5)) := [0, 1, 2, 3, 4]
def AC : ℕ → Twin := fun m => if m = 0 then 12 else if m = 1 then -7 else if m = 2 then 1 else 0

theorem xC_zero (i : Party (rost 5 5)) : xC i 0 = (((([6, 2] : List ℕ).getD i.val 0 : ℕ)) : Twin) := by
  simp [pts]
theorem xC_ne {k : ℕ} (hk : k ≠ 0) (i : Party (rost 5 5)) : xC i k = 0 := by
  simp [pts, hk]
theorem curve_AC (e : ℕ) : curve 2 AC e = 12 - 7 * (e : Twin) + (e : Twin) ^ 2 := by
  simp [curve, Finset.sum_range_succ, AC]; ring
theorem two_quad (c : ℕ → Twin) (e : ℕ) : curve 2 c e = c 0 + (e : Twin) * c 1 + (e : Twin) ^ 2 * c 2 := by
  simp [curve, Finset.sum_range_succ, smul_eq_mul]

theorem fp_ne {m : ℕ} (h0 : 0 < m) (h : m ≤ 128) : ((m : ℕ) : Twin) ≠ 0 := by
  intro e
  have e1 := congrArg Prod.fst e
  simp only [Prod.fst_natCast, Prod.fst_zero] at e1
  have := Judge.natCast_injOn (p := P) (by norm_num [P]) (Set.mem_Iic.2 h) (Set.mem_Iic.2 (Nat.zero_le 128))
    (by rw [e1]; simp)
  omega

theorem quad_one (c : ℕ → Twin) (h3 : curve 2 c 3 = 0) (h4 : curve 2 c 4 = 0) (h5 : curve 2 c 5 = 0) :
    curve 2 c 1 = 0 ∧ curve 2 c 2 = 0 := by
  rw [two_quad] at h3 h4 h5 ⊢; rw [two_quad]
  push_cast at h3 h4 h5 ⊢
  constructor
  · linear_combination 6 * h3 - 8 * h4 + 3 * h5
  · linear_combination 3 * h3 - 3 * h4 + h5

theorem no_fit_at0 (c : ℕ → Twin) (h : ∀ j ∈ ([0, 2, 3, 4] : List (Party (rost 5 5))),
    xC j 0 = curve 2 c ((rost 5 5).point j)) : False := by
  have h1 := h 0 (by simp); have h3 := h 2 (by simp); have h4 := h 3 (by simp); have h5 := h 4 (by simp)
  simp [xC_zero] at h1 h3 h4 h5
  have := (quad_one c h3.symm h4.symm h5.symm).1
  rw [← h1] at this
  exact fp_ne (m := 6) (by norm_num) (by norm_num) (by exact_mod_cast this)
theorem no_fit_at1 (c : ℕ → Twin) (h : ∀ j ∈ ([1, 2, 3, 4] : List (Party (rost 5 5))),
    xC j 0 = curve 2 c ((rost 5 5).point j)) : False := by
  have h2 := h 1 (by simp); have h3 := h 2 (by simp); have h4 := h 3 (by simp); have h5 := h 4 (by simp)
  simp [xC_zero] at h2 h3 h4 h5
  have := (quad_one c h3.symm h4.symm h5.symm).2
  rw [← h2] at this
  exact fp_ne (m := 2) (by norm_num) (by norm_num) (by exact_mod_cast this)

theorem fit_SC : fit (rost 5 5).point SC.toFinset 2 (xC · 0) = none := by
  unfold fit; rw [dif_neg]; rintro ⟨c, hc⟩
  exact no_fit_at0 c fun j hj => hc j (by simp at hj ⊢; omega)
theorem fit_s1 : fit (rost 5 5).point ([1, 2, 3, 4] : List (Party (rost 5 5))).toFinset 2 (xC · 0) = none := by
  unfold fit; rw [dif_neg]; rintro ⟨c, hc⟩
  exact no_fit_at1 c fun j hj => hc j (List.mem_toFinset.2 hj)
theorem fit_SC_vals : fit (rost 5 5).point SC.toFinset 2 xC = none := by
  unfold fit; rw [dif_neg]; rintro ⟨c, hc⟩
  exact no_fit_at0 (fun m => c m 0) fun j hj => by
    rw [← curve_apply]; exact congrFun (hc j (by simp at hj ⊢; omega)) 0
theorem collude_fit_honest : (fit (rost 5 5).point (SC.toFinset \ {0, 1}) 2 xC).isSome := by
  refine fit_isSome.2 ⟨0, fun j hj => ?_⟩
  have hj' : j ≠ 0 ∧ j ≠ 1 := by simp at hj; exact hj.2
  funext k
  by_cases hk : k = 0
  · subst hk; rw [xC_zero]; fin_cases j <;> simp_all [curve]
  · rw [xC_ne hk]; simp [curve]

theorem meets_AC (j : Party (rost 5 5)) (hj : j ≠ 4) : xC j 0 = curve 2 AC ((rost 5 5).point j) := by
  rw [xC_zero, curve_AC]; fin_cases j <;> simp_all <;> norm_num

theorem f55 : (rost 5 5).f 0 = 2 := rfl

theorem misfit_some {s : List (Party (rost 5 5))} (h : fit (rost 5 5).point s.toFinset 2 (xC · 0) = none) :
    misfitValue 0 xC s = some (xC · 0) := by
  unfold misfitValue
  have hex : ∃ k, fit (rost 5 5).point s.toFinset ((rost 5 5).f 0) (xC · k) = none := ⟨0, h⟩
  rw [dif_pos hex, (Nat.find_eq_zero hex).2 h]
theorem collude_misfit_none {s : List (Party (rost 5 5))} (h : ∀ j ∈ s, xC j 0 = curve 2 AC ((rost 5 5).point j)) :
    misfitValue 0 xC s = none := by
  unfold misfitValue
  rw [dif_neg]
  push Not
  intro k
  by_cases hk : k = 0
  · subst hk
    obtain ⟨c', hc'⟩ := fit_of_curve (x := (rost 5 5).point) (s := s.toFinset) (f := (rost 5 5).f 0) (c := AC)
      fun j hj => h j (List.mem_toFinset.1 hj)
    rw [hc']; simp
  · obtain ⟨c', hc'⟩ := fit_of_curve (x := (rost 5 5).point) (s := s.toFinset) (f := (rost 5 5).f 0) (l := (xC · k))
      (c := 0) fun j _ => by rw [xC_ne hk]; simp [curve]
    rw [hc']; simp

theorem decode_SC (hR : Rosters) : ∃ c, decode 0 (xC · 0) SC = some c ∧ ∀ m ≤ 2, c m = AC m := by
  obtain ⟨hG, hon⟩ := hR 5 5 (by norm_num) le_rfl (by norm_num) (by norm_num)
  exact decode_honest (ρ := 0) (L := {4}) hG (by decide) (fun i _ => by rw [hon]; exact mem_univ i)
    (fun j _ hj => meets_AC j (by simpa using hj)) (by simp [f55])

theorem off_congr {v : Party (rost 5 5) → Twin} {c c' : ℕ → Twin} (h : ∀ m ≤ 2, c m = c' m) (l : List (Party (rost 5 5))) :
    off 0 v c l = off 0 v c' l := by
  unfold off; congr 1; funext i; rw [f55, curve_congr h]
theorem off_SC : off 0 (xC · 0) AC SC = [4] := by
  simp only [off, List.filter_cons, List.filter_nil, ]; decide
theorem off_s1 : off 0 (xC · 0) AC [1, 2, 3, 4] = [4] := by
  simp only [off, List.filter_cons, List.filter_nil, ]; decide

theorem judge_named (hR : Rosters) (q : Selector (rost 5 5)) (hq : q.matched = []) :
    judgeC false true 0 q SC xC 6 [0] = ([0, 4], none) := by
  obtain ⟨c, hc, hcA⟩ := decode_SC hR
  have hs1 : SC.filter (· ∉ ([0] : List (Party (rost 5 5)))) = [1, 2, 3, 4] := by decide
  have hs2 : SC.filter (· ∉ ([0, 4] : List (Party (rost 5 5)))) = [1, 2, 3] := by decide
  have hY : SC.filter (fun i => ∀ e ∈ ([] : List (Finset (Party (rost 5 5)))), i ∉ e) = SC := by simp
  rw [judgeC]
  simp only [hs1, hq, List.filter_nil, misfit_some fit_s1, Option.elim, Bool.false_eq_true, if_false, hY, hc]
  rw [off_congr hcA, off_congr hcA, off_SC, off_s1, f55]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append]
  rw [if_neg (by norm_num), judgeC]
  simp only [hs2, collude_misfit_none (s := [1, 2, 3]) (fun j hj => meets_AC j (by rintro rfl; simp at hj)), Option.elim]
theorem judge_untested (hR : Rosters) (q : Selector (rost 5 5)) (hq : q.matched = []) :
    judgeC true false 0 q SC xC 6 [] = ([4], none) := by
  obtain ⟨c, hc, hcA⟩ := decode_SC hR
  have hs1 : SC.filter (· ∉ ([] : List (Party (rost 5 5)))) = SC := by decide
  have hs2 : SC.filter (· ∉ ([4] : List (Party (rost 5 5)))) = [0, 1, 2, 3] := by decide
  have hY : SC.filter (fun i => ∀ e ∈ ([] : List (Finset (Party (rost 5 5)))), i ∉ e) = SC := by simp
  rw [judgeC]
  simp only [hs1, hq, List.filter_nil, misfit_some fit_SC, Option.elim, if_true, hY, hc]
  rw [off_congr hcA, off_SC]
  simp only [Bool.false_eq_true, false_and, if_false, List.nil_append]
  rw [judgeC]
  simp only [hs2, collude_misfit_none (s := [0, 1, 2, 3]) (fun j hj => meets_AC j (by rintro rfl; simp at hj)), Option.elim]

theorem dataCollude : DataCollude := by
  refine ⟨⟨collude_fit_honest, fit_SC_vals⟩, fun q ⟨hn, hqu, hsu, hp, hm, hw, hst⟩ => ⟨?_, ?_⟩⟩
  · simp [noteC, hn, hp, judge_named rosters q hm]
  · simp [noteC, misfitOnly, hn, hp, judge_untested rosters q hm]
end MoulinMajority.Ablation.Judge
