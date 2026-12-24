import Aggregate.Outer.Proof.Chains.Counts
open Compressed

open Classical

namespace Aggregate.Iop.Chains

open Aggregate.Iop.Oracle

variable {C V W : Type} {K : ℕ} [Fintype C] [Fintype V]

omit [Fintype C] in
theorem not_PP_empty {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N) :
    ¬ S.sys.PP fun _ => none := by
  rintro (⟨c, c', u, u', -, h, -⟩ | ⟨-, ch, hb⟩)
  · cases h
  · obtain ⟨h1, -, h2⟩ := hM.inside _ ch hb
    exact h2 _ h1 rfl

omit [Fintype C] in
theorem sum_indicator_le [Nonempty V] {A : Set V} {p : ℚ} (h : chance A ≤ p) :
    ∑ u : V, (if u ∈ A then (1 : ℝ) else 0) ≤ Fintype.card V * (p : ℝ) := by
  rw [sum_ite_mem_eq_ncard, mul_one]
  unfold chance at h
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at h
  have h2 : ((A.ncard : ℕ) : ℝ) ≤ p * Fintype.card V := by exact_mod_cast h
  linarith

omit [Fintype C] in
theorem sum_clean_le [Nonempty V] {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N) {D : DB C V}
    {c : C} (hc : D c = none) {l : ℚ} (hl : S.sys.lastChance D c ≤ l) :
    ∑ u : V, (if S.Str D c u then (0 : ℝ) else if S.sys.PP (D.put c u) then 1 else 0) ≤
      Fintype.card V * ((l : ℝ) + if S.sys.PP D then 1 else 0) := by
  have hl0 : (0 : ℝ) ≤ l := by exact_mod_cast (chance_nonneg _).trans hl
  have hV : (0 : ℝ) ≤ Fintype.card V := by positivity
  by_cases hD : S.sys.PP D
  · rw [if_pos hD]
    have h1 : ∑ u : V, (if S.Str D c u then (0 : ℝ) else if S.sys.PP (D.put c u) then 1 else 0) ≤
        ∑ _u : V, (1 : ℝ) := Finset.sum_le_sum fun u _ => by split_ifs <;> norm_num
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    nlinarith
  · rw [if_neg hD, add_zero]
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) (sum_indicator_le hl)
    by_cases h1 : S.Str D c u
    · rw [if_pos h1]; split_ifs <;> norm_num
    · rw [if_neg h1]
      by_cases h2 : S.sys.PP (D.put c u)
      · rw [if_pos h2, if_pos (show u ∈ {u | ∃ ch, S.sys.Edge D c u ch ∧ S.sys.last ch = c} from
          counts_enters hM D c u hc hD h1 h2)]
      · rw [if_neg h2]; split_ifs <;> norm_num

theorem agree_parts [AddCommGroup V] {D : DB C V} {c : C} (hc : D c = none) :
    ((agree D).card : ℝ) = Fintype.card V * (agree (D.put c 0)).card ∧
    ∀ u, ((agree (D.put c u)).card : ℝ) = (agree (D.put c 0)).card := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hD : ∀ u, ((agree D).card : ℝ) = Fintype.card V * (agree (D.put c u)).card := fun u => by
    exact_mod_cast card_agree_new hc u
  exact ⟨hD 0, fun u => mul_left_cancel₀ hV.ne' ((hD u).symm.trans (hD 0))⟩

variable [Fintype W] [AddCommGroup V]

theorem cleanScore_le {S : SysFR C V} {N : NumsFR} (hM : MeetsFR S N) {luck : DB C V → C → ℚ}
    (hluck : ∀ (D : DB C V) j, D j = none → S.sys.lastChance D j ≤ luck D j) (P : Prog C V W K) :
    ∀ d n ψ D, P.Caps 0 d n → ∑ h ∈ agree D, cleanScore S h P ψ D ≤
      ∑ h ∈ agree D, P.score h (fun _ => 0) (fun D c => luck D c) ψ D +
        (agree D).card * (mass ψ * if S.sys.PP D then 1 else 0) := by
  have hnn : ∀ (Q : Prog C V W K) h ψ D,
      0 ≤ Q.score h (fun _ => 0) (fun D c => (luck D c : ℝ)) ψ D := fun Q h ψ D =>
    (Q.score_zero h ψ D).symm.le.trans (Prog.score_mono h (fun _ => le_rfl)
      (fun D c hc => by exact_mod_cast (chance_nonneg _).trans (hluck D c hc)) Q ψ D)
  induction P with
  | stop =>
    intro d n ψ D _
    simp only [cleanScore, Prog.score, zero_mul, Finset.sum_const, smul_zero, zero_add,
      nsmul_eq_mul]
    split_ifs <;> simp
  | call c next ih =>
    rintro d n ψ D ⟨-, hnext⟩
    simp only [cleanScore, Prog.score]
    cases hc : D c with
    | some v =>
      simp only [reduceCtorEq, false_and, if_false, zero_mul, zero_add]
      have h1 : ∑ h ∈ agree D, cleanScore S h (next (h c)) ψ (D.put c (h c)) =
          ∑ h ∈ agree D, cleanScore S h (next v) ψ D :=
        Finset.sum_congr rfl fun h hh => by rw [mem_agree.mp hh c v hc, DB.put_of_eq hc]
      have h2 : ∑ h ∈ agree D, (next (h c)).score h (fun _ => 0) (fun D c => (luck D c : ℝ)) ψ
          (D.put c (h c)) =
          ∑ h ∈ agree D, (next v).score h (fun _ => 0) (fun D c => (luck D c : ℝ)) ψ D :=
        Finset.sum_congr rfl fun h hh => by rw [mem_agree.mp hh c v hc, DB.put_of_eq hc]
      rw [h1, h2]
      exact ih v d _ ψ D (hnext v)
    | none =>
      simp only [true_and, if_true, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [sum_agree_new hc fun u h =>
          if S.Str D c u then 0 else cleanScore S h (next u) ψ (D.put c u),
        sum_agree_new hc fun u h =>
          (next u).score h (fun _ => 0) (fun D c => (luck D c : ℝ)) ψ (D.put c u)]
      obtain ⟨hD, hu⟩ := agree_parts hc
      set k : ℝ := ((agree (D.put c 0)).card : ℝ) with hk
      have hstep : ∀ u, (∑ h ∈ agree (D.put c u),
          if S.Str D c u then 0 else cleanScore S h (next u) ψ (D.put c u)) ≤
          ∑ h ∈ agree (D.put c u),
            (next u).score h (fun _ => 0) (fun D c => (luck D c : ℝ)) ψ (D.put c u) +
          k * mass ψ * (if S.Str D c u then 0 else if S.sys.PP (D.put c u) then 1 else 0) := by
        intro u
        by_cases hs : S.Str D c u
        · simp only [if_pos hs, Finset.sum_const_zero, mul_zero, add_zero]
          exact Finset.sum_nonneg fun h _ => hnn _ h _ _
        · simp only [if_neg hs]
          have := ih u d _ ψ (D.put c u) (hnext u)
          rw [hu u] at this
          rw [mul_assoc]
          exact this
      refine (Finset.sum_le_sum fun u _ => hstep u).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hD]
      have := mul_le_mul_of_nonneg_left (sum_clean_le hM hc (hluck D c hc))
        (mul_nonneg (show 0 ≤ k by positivity) (mass_nonneg ψ))
      nlinarith
  | layer slots next ih =>
    rintro d n ψ D ⟨hq, -, hnext⟩
    obtain rfl : slots = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hq)
    simp only [cleanScore, Prog.score, Finset.notMem_empty, if_false]
    exact ih _ n ψ D (by simpa using hnext)
  | act m op next ih =>
    rintro d n ψ D ⟨hop, hnext⟩
    simp only [cleanScore, Prog.score]
    rw [Finset.sum_comm, Finset.sum_comm (s := agree D)]
    refine (Finset.sum_le_sum fun o _ => ih o d n _ D (hnext o)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_mass_act op hop]

theorem score_value_le (A : DB C V → C → V → ℝ) (Φ : ℕ → DB C V → ℝ) (h0 : ∀ n D, 0 ≤ Φ n D)
    (hOld : ∀ n D, Φ n D ≤ Φ (n + 1) D)
    (hNew : ∀ n (D : DB C V) c, D c = none →
      ∑ u : V, (A D c u + Φ n (D.put c u)) ≤ Fintype.card V * Φ (n + 1) D)
    (P : Prog C V W K) : ∀ d n ψ D, P.Caps 0 d n →
    ∑ h ∈ agree D, P.score h (fun _ => 0) (fun D c => A D c (h c)) ψ D ≤
      (agree D).card * (mass ψ * Φ n D) := by
  induction P with
  | stop =>
    intro d n ψ D _
    simp only [Prog.score, zero_mul, Finset.sum_const, smul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (mass_nonneg ψ) (h0 n D))
  | call c next ih =>
    rintro d n ψ D ⟨hn, hnext⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hnext
    simp only [Prog.score]
    cases hc : D c with
    | some v =>
      simp only [reduceCtorEq, if_false, zero_mul, zero_add]
      have h1 : ∑ h ∈ agree D, (next (h c)).score h (fun _ => 0) (fun D c => A D c (h c)) ψ
          (D.put c (h c)) =
          ∑ h ∈ agree D, (next v).score h (fun _ => 0) (fun D c => A D c (h c)) ψ D :=
        Finset.sum_congr rfl fun h hh => by rw [mem_agree.mp hh c v hc, DB.put_of_eq hc]
      rw [h1]
      refine (ih v d n ψ D (hnext v)).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hOld n D) (mass_nonneg ψ))
        (by positivity)
    | none =>
      simp only [if_true]
      rw [sum_agree_new hc fun u h => A D c u * mass ψ +
        (next u).score h (fun _ => 0) (fun D c => A D c (h c)) ψ (D.put c u)]
      obtain ⟨hD, hu⟩ := agree_parts hc
      set k : ℝ := ((agree (D.put c 0)).card : ℝ) with hk
      have hstep : ∀ u, ∑ h ∈ agree (D.put c u), (A D c u * mass ψ +
          (next u).score h (fun _ => 0) (fun D c => A D c (h c)) ψ (D.put c u)) ≤
          k * mass ψ * (A D c u + Φ n (D.put c u)) := by
        intro u
        have := ih u d n ψ (D.put c u) (hnext u)
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hu u]
        rw [hu u] at this
        nlinarith
      refine (Finset.sum_le_sum fun u _ => hstep u).trans ?_
      rw [← Finset.mul_sum, hD]
      have := mul_le_mul_of_nonneg_left (hNew n D c hc)
        (mul_nonneg (show 0 ≤ k by positivity) (mass_nonneg ψ))
      nlinarith
  | layer slots next ih =>
    rintro d n ψ D ⟨hq, -, hnext⟩
    obtain rfl : slots = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hq)
    simp only [Prog.score, Finset.notMem_empty, if_false]
    exact ih _ n ψ D (by simpa using hnext)
  | act m op next ih =>
    rintro d n ψ D ⟨hop, hnext⟩
    simp only [Prog.score]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun o _ => ih o d n _ D (hnext o)).trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_mass_act op hop]

omit [Fintype V] [Fintype W] [AddCommGroup V] in
theorem rest_step {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (D : DB C V) (c : C) (u : V) :
    r * D.size + r * (((D.put c u).size : ℝ) * n + n ^ 2 / 2) ≤
      r * (D.size * ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) ^ 2 / 2) := by
  have h1 : ((D.put c u).size : ℝ) ≤ D.size + 1 := by exact_mod_cast D.size_put_le c u
  have hn : (0 : ℝ) ≤ n := by positivity
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hr
  have := mul_le_mul_of_nonneg_right h1 hn
  push_cast
  nlinarith

omit [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V] in
theorem rest_old {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (D : DB C V) :
    r * ((D.size : ℝ) * n + n ^ 2 / 2) ≤
      r * (D.size * ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) ^ 2 / 2) := by
  refine mul_le_mul_of_nonneg_left ?_ hr
  have h1 : (0 : ℝ) ≤ D.size := by positivity
  have h2 : (0 : ℝ) ≤ n := by positivity
  push_cast
  nlinarith

theorem ob_zero : ObZeroStmt := by
  intro C V W _ _ _ _ K S N luck P ψ d h hM hN hluck hP hψ
  have hr : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hN.r2_nonneg
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hF : (0 : ℝ) < Fintype.card (C → V) := by exact_mod_cast Fintype.card_pos
  have h0 : DB.size (fun _ => none : DB C V) = 0 := by simp [DB.size]
  have hstr : ∀ (D : DB C V) c, ∑ u : V, (if S.Str D c u then (1 : ℝ) else 0) ≤
      Fintype.card V * (N.r2 * D.size) := fun D c => by
    have := sum_indicator_le (counts_str hM hN D c D.size D.atMost_size)
    simp only [Set.mem_ofPred_eq] at this
    push_cast at this
    linarith
  have hrest : ∀ (n : ℕ) (D : DB C V) c, Fintype.card V * ((N.r2 : ℝ) * D.size) +
      ∑ u : V, (N.r2 : ℝ) * (((D.put c u).size : ℝ) * n + n ^ 2 / 2) ≤
      Fintype.card V * (N.r2 * (D.size * ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) ^ 2 / 2)) := by
    intro n D c
    have := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset V)) => rest_step hr n D c u
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      nsmul_eq_mul] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · have key := Prog.mean_le_potential (fun D => if S.sys.PP D then 1 else 0)
      (fun D c => luck D c)
      (fun n D => (if S.sys.PP D then 1 else 0) + N.r2 * (D.size * n + n ^ 2 / 2))
      (fun n D => le_add_of_nonneg_right (by positivity))
      (fun n D => add_le_add le_rfl (rest_old hr n D)) ?_ P ψ hP
    · simp only [hψ, one_mul, if_neg (not_PP_empty hM), h0] at key
      unfold Prog.prob Prog.lucky
      refine key.trans (le_of_eq ?_)
      push_cast; ring
    intro n D c hc
    have h1 : ∑ u : V, (if S.sys.PP (D.put c u) then (1 : ℝ) else 0) ≤
        ∑ u : V, ((if S.Str D c u then (0 : ℝ) else if S.sys.PP (D.put c u) then 1 else 0) +
          if S.Str D c u then 1 else 0) :=
      Finset.sum_le_sum fun u _ => by split_ifs <;> norm_num
    rw [Finset.sum_add_distrib] at h1
    have h2 := sum_clean_le hM hc (hluck D c hc)
    have h3 := hstr D c
    have h4 := hrest n D c
    rw [Finset.sum_add_distrib]
    nlinarith
  · have key := cleanScore_le hM hluck P d h ψ (fun _ => none) hP
    rw [agree_empty, if_neg (not_PP_empty hM), mul_zero, mul_zero, add_zero] at key
    unfold Prog.lucky Prog.mean
    exact div_le_div_of_nonneg_right key hF.le
  · have key := score_value_le (fun D c u => if S.Str D c u then 1 else 0)
      (fun n D => N.r2 * (D.size * n + n ^ 2 / 2)) (fun n D => by positivity)
      (fun n D => rest_old hr n D) (fun n D c _ => by
        rw [Finset.sum_add_distrib]
        exact (add_le_add (hstr D c) le_rfl).trans (hrest n D c)) P d h ψ (fun _ => none) hP
    rw [agree_empty, Finset.card_univ, hψ, h0] at key
    rw [div_le_iff₀ hF]
    refine key.trans (le_of_eq ?_)
    push_cast; ring

end Aggregate.Iop.Chains
