import Glaze.Samples.Proof.Lost

/-! # Lost marks by a count, and what a pass or a stop leaves

A message that can both pass and fail either ends in few vectors or takes a digit out of `G`. Pascal's rule then bounds the
number of strings of verdicts that end in an abort. -/

noncomputable section

namespace Glaze.Samples

open Finset
open Glaze.Lasting (chance chance_mono)
open scoped Classical

/-- The number of strings of verdicts that end in an abort, for sets of `μ` digits in all, while `r` more failures end the tests. -/
def beta (μ : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => (μ + r + 1).choose r

theorem beta_pos (μ j : ℕ) : 1 ≤ beta μ (j + 1) := Nat.choose_pos (by omega)
theorem beta_few (μ j : ℕ) : 1 + beta μ j ≤ beta μ (j + 1) := by
  cases j with
  | zero => simp [beta]
  | succ i =>
    show 1 + (μ + i + 1).choose i ≤ (μ + i + 1 + 1).choose (i + 1)
    have := Nat.choose_pos (show i + 1 ≤ μ + i + 1 by omega)
    rw [Nat.choose_succ_succ']; omega
theorem beta_cut {μ' μ : ℕ} (h : μ' < μ) (j : ℕ) : beta μ' (j + 1) + beta μ j ≤ beta μ (j + 1) := by
  cases j with
  | zero => simp [beta]
  | succ i =>
    show (μ' + (i + 1) + 1).choose (i + 1) + (μ + i + 1).choose i ≤ (μ + i + 1 + 1).choose (i + 1)
    have := Nat.choose_le_choose (i + 1) (show μ' + (i + 1) + 1 ≤ μ + i + 1 by omega)
    rw [Nat.choose_succ_succ' (μ + i + 1)]; omega

theorem sharp_count (F : ℕ) (plan : List Bool → Message Unit) (n : ℕ) : ∀ (s : Lossy) (r : ℕ),
    F < s.verdicts.count false + r → ¬ s.abort →
    cnt (fun Δ => ((Lossy.step F plan Δ)^[n] s).abort) s.G ≤ (beta (∑ c, (s.G c).card) r : ℕ) * (2 ^ 120 : ℕ) := by
  induction n with
  | zero => exact fun s r _ na => (cnt_never fun _ => na).trans_le (by positivity)
  | succ n ih =>
    intro s r hr na
    by_cases fr : s.stop ∨ F < s.verdicts.count false
    · exact (cnt_never fun Δ => by rwa [Lossy.frozen F plan Δ fr]).trans_le (by positivity)
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by have := (not_or.1 fr).2; omega⟩
    have stopped : ∀ Δ, ¬ ((Lossy.step F plan Δ)^[n] ⟨s.verdicts, s.G, s.abort, True⟩).abort := fun Δ => by
      rwa [Lossy.frozen F plan Δ (.inl trivial)]
    have failed : cnt (fun Δ => ((Lossy.step F plan Δ)^[n] ⟨false :: s.verdicts, s.G, s.abort, False⟩).abort) s.G ≤
        (beta (∑ c, (s.G c).card) j : ℕ) * (2 ^ 120 : ℕ) := ih ⟨false :: s.verdicts, s.G, s.abort, False⟩ j (by simp; omega) na
    let G := fun c => s.G c ∩ (plan s.verdicts).column c
    have W0 : (0 : ℝ) ≤ (2 ^ 120 : ℕ) := Nat.cast_nonneg _
    have fewcase : ∀ T : Finset (Column → Digit), T.card ≤ 2 ^ 120 → (∀ Δ, (∀ c, Δ c ∈ s.G c) →
        (∀ c, Δ c ∈ (plan s.verdicts).column c) → (∀ C ∈ (plan s.verdicts).claims, Δ ∈ C) → Δ ∈ T) →
        cnt (fun Δ => ((Lossy.step F plan Δ)^[n + 1] s).abort) s.G ≤ (beta (∑ c, (s.G c).card) (j + 1) : ℕ) * (2 ^ 120 : ℕ) :=
      fun T hT inT => by
        refine (cnt_mono (E' := fun Δ => Δ ∈ T ∨
          ((Lossy.step F plan Δ)^[n] ⟨false :: s.verdicts, s.G, s.abort, False⟩).abort) fun Δ hΔ h => ?_).trans
          ((cnt_or _ _ _).trans ?_)
        · rw [Function.iterate_succ_apply] at h
          rcases Lossy.cases F plan Δ fr with ⟨-, e⟩ | ⟨p, -⟩ | ⟨-, e⟩
          · rw [e] at h; exact absurd h (stopped Δ)
          · exact .inl (inT Δ hΔ p.1 p.2)
          · rw [e] at h; exact .inr h
        · have h1 : cnt (fun Δ => Δ ∈ T) s.G ≤ (2 ^ 120 : ℕ) := (cnt_le_card fun _ _ h => h).trans (Nat.cast_le.2 hT)
          have h3 : ((1 + beta (∑ c, (s.G c).card) j : ℕ) : ℝ) ≤ (beta (∑ c, (s.G c).card) (j + 1) : ℕ) :=
            Nat.cast_le.2 (beta_few _ j)
          have h4 := mul_le_mul_of_nonneg_right h3 W0
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h4
          linarith
    by_cases few : ∃ C ∈ (plan s.verdicts).claims, (Fintype.piFinset G ∩ C).card ≤ 2 ^ 120
    · obtain ⟨C, hC, few⟩ := few
      exact fewcase _ few fun Δ a b c => mem_inter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_inter.2 ⟨a i, b i⟩, c C hC⟩
    by_cases thin : ∏ c, (G c).card ≤ 2 ^ 120
    · exact fewcase (Fintype.piFinset G) (by rwa [Fintype.card_piFinset]) fun Δ a b _ =>
        Fintype.mem_piFinset.2 fun i => mem_inter.2 ⟨a i, b i⟩
    let s' : Lossy := ⟨true :: s.verdicts, G, s.abort ∨ ∏ c, (G c).card ≤ 2 ^ 120 ∨ ∃ C ∈ (plan s.verdicts).claims,
      (Fintype.piFinset G ∩ C).card ≤ 2 ^ 120, False⟩
    have passed : cnt (fun Δ => ((Lossy.step F plan Δ)^[n] s').abort) G ≤ (beta (∑ c, (G c).card) (j + 1) : ℕ) * (2 ^ 120 : ℕ) :=
      ih s' (j + 1) (by simpa [s'] using hr) fun h => h.elim na fun h => h.elim thin few
    have fitcase : ∀ Δ, (∀ c, Δ c ∈ G c) → ((Lossy.step F plan Δ)^[n + 1] s).abort → ((Lossy.step F plan Δ)^[n] s').abort :=
      fun Δ hΔ h => by
        rw [Function.iterate_succ_apply] at h
        rcases Lossy.cases F plan Δ fr with ⟨-, e⟩ | ⟨-, e⟩ | ⟨p, -⟩
        · rw [e] at h; exact absurd h (stopped Δ)
        · rwa [e] at h
        · obtain ⟨C, hC, no, h | h⟩ := p fun c => (mem_inter.1 (hΔ c)).2
          · exact absurd ⟨C, hC, h⟩ few
          · exact absurd (h (Fintype.mem_piFinset.2 hΔ)) no
    by_cases same : G = s.G
    · rw [same] at passed fitcase
      exact (cnt_mono fitcase).trans passed
    have less : ∑ c, (G c).card < ∑ c, (s.G c).card := by
      obtain ⟨c, hc⟩ := Function.ne_iff.1 same
      exact sum_lt_sum (fun i _ => card_le_card inter_subset_left)
        ⟨c, mem_univ _, card_lt_card (ssubset_of_ne_of_subset hc inter_subset_left)⟩
    refine (cnt_mono (E' := fun Δ => Δ ∈ (Fintype.piFinset G).filter (fun Δ => ((Lossy.step F plan Δ)^[n] s').abort) ∨
      ((Lossy.step F plan Δ)^[n] ⟨false :: s.verdicts, s.G, s.abort, False⟩).abort) fun Δ hΔ h => ?_).trans
      ((cnt_or _ _ _).trans ?_)
    · by_cases fit : ∀ c, Δ c ∈ (plan s.verdicts).column c
      · have inG : ∀ c, Δ c ∈ G c := fun c => mem_inter.2 ⟨hΔ c, fit c⟩
        exact .inl (mem_filter.2 ⟨Fintype.mem_piFinset.2 inG, fitcase Δ inG h⟩)
      · rw [Function.iterate_succ_apply] at h
        rcases Lossy.cases F plan Δ fr with ⟨p, -⟩ | ⟨p, -⟩ | ⟨-, e⟩
        · exact absurd p fit
        · exact absurd p.1 fit
        · rw [e] at h; exact .inr h
    · have h1 : cnt (fun Δ => Δ ∈ (Fintype.piFinset G).filter (fun Δ => ((Lossy.step F plan Δ)^[n] s').abort)) s.G ≤
          cnt (fun Δ => ((Lossy.step F plan Δ)^[n] s').abort) G := cnt_le_card fun _ _ h => h
      have h3 : ((beta (∑ c, (G c).card) (j + 1) + beta (∑ c, (s.G c).card) j : ℕ) : ℝ) ≤
          (beta (∑ c, (s.G c).card) (j + 1) : ℕ) := Nat.cast_le.2 (beta_cut less j)
      have h4 := mul_le_mul_of_nonneg_right h3 W0
      rw [Nat.cast_add, add_mul] at h4
      linarith

set_option exponentiation.threshold 600 in
theorem sharp (F : ℕ) (plan : List Bool → Message Unit) (n : ℕ) :
    chance (fun Δ : Column → Digit => ((Lossy.step F plan Δ)^[n] Lossy.start).abort) ≤ ((40961 + F).choose F : ℕ) / 2 ^ 100 := by
  have h := sharp_count F plan n Lossy.start (F + 1) (by simp [Lossy.start]) id
  have e : ∑ c, (Lossy.start.G c).card = 40960 := by
    simp only [Lossy.start, card_univ, Fintype.card_fin, sum_const, smul_eq_mul]
  rw [e, beta, show 40960 + F + 1 = 40961 + F by omega] at h
  rw [chance_eq_cnt, div_le_iff₀ (by positivity)]
  refine (le_of_eq_of_le rfl h).trans ?_
  rw [Fintype.card_fin, Fintype.card_fin]
  generalize (40961 + F).choose F = x
  exact le_of_eq (by push_cast; ring)

theorem sharp_ever (F : ℕ) (plan : List Bool → Message Unit) :
    chance (fun Δ : Column → Digit => ∃ t, ((Lossy.step F plan Δ)^[t] Lossy.start).abort) ≤
      ((40961 + F).choose F : ℕ) / 2 ^ 100 := by
  have : ∀ Δ : Column → Digit, ∃ n, (∃ t, ((Lossy.step F plan Δ)^[t] Lossy.start).abort) →
      ((Lossy.step F plan Δ)^[n] Lossy.start).abort := fun Δ => by
    by_cases e : ∃ t, ((Lossy.step F plan Δ)^[t] Lossy.start).abort
    · exact ⟨e.choose, fun _ => e.choose_spec⟩
    · exact ⟨0, fun e' => absurd e' e⟩
  choose n hn using this
  obtain ⟨N, hN⟩ := Finite.exists_le n
  have later : ∀ Δ t k, ((Lossy.step F plan Δ)^[t] Lossy.start).abort → ((Lossy.step F plan Δ)^[k + t] Lossy.start).abort :=
    fun Δ t k h => by
      induction k with
      | zero => rwa [Nat.zero_add]
      | succ k ih => rw [Nat.succ_add, Function.iterate_succ_apply']; exact Lossy.stays F plan Δ ih
  refine (chance_mono fun Δ h => ?_).trans (sharp F plan N)
  have := later Δ _ (N - n Δ) (hn Δ h)
  rwa [Nat.sub_add_cancel (hN Δ)] at this

theorem counted_void (F : ℕ) (h : 8 ≤ F) : 2 ^ 100 < (40961 + F).choose F := by
  induction F, h using Nat.le_induction with
  | base => rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  | succ n _ ih =>
    rw [show 40961 + (n + 1) = (40961 + n) + 1 by omega, Nat.choose_succ_succ]
    omega

set_option exponentiation.threshold 600 in
theorem countedClaim : CountedClaim := by
  refine ⟨sharp_ever, ?_, ?_, counted_void⟩
  · have : (40962 : ℝ) ≤ 2 ^ (15.4 : ℝ) := le_rpow 5 77 (by norm_num) (by norm_num) (by norm_num)
    rw [Nat.choose_one_right, show (-84.6 : ℝ) = 15.4 - (100 : ℕ) by norm_num, Real.rpow_sub two_pos, Real.rpow_natCast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
  · have : (838963203 : ℝ) ≤ 2 ^ (29.7 : ℝ) := le_rpow 10 297 (by norm_num) (by norm_num) (by norm_num)
    rw [Nat.choose_two_right, show (-70.3 : ℝ) = 29.7 - (100 : ℕ) by norm_num, Real.rpow_sub two_pos, Real.rpow_natCast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)

theorem lossy_mem (F : ℕ) (plan : List Bool → Message Unit) (Δ : Column → Digit) (t : ℕ) :
    ∀ c, Δ c ∈ ((Lossy.step F plan Δ)^[t] Lossy.start).G c := by
  induction t with
  | zero => exact fun c => mem_univ _
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set s := (Lossy.step F plan Δ)^[t] Lossy.start
    by_cases fr : s.stop ∨ F < s.verdicts.count false
    · rwa [show Lossy.step F plan Δ s = s from if_pos fr]
    · rcases Lossy.cases F plan Δ fr with ⟨-, e⟩ | ⟨p, e⟩ | ⟨-, e⟩ <;> rw [e]
      exacts [ih, fun c => mem_inter.2 ⟨ih c, p.1 c⟩, ih]

theorem stop_gives (F : ℕ) (plan : List Bool → Message Unit) (Δ : Column → Digit) (s : Lossy) (h : ¬ s.stop)
    (h' : (Lossy.step F plan Δ s).stop) : (∀ c, Δ c ∈ (plan s.verdicts).column c) ∧
      2 ^ 120 < ∏ c, (s.G c ∩ (plan s.verdicts).column c).card := by
  unfold Lossy.step at h'
  dsimp only at h'
  split_ifs at h' with h1 h2 h3
  · exact absurd h' h
  · obtain ⟨fit, C, -, big, -⟩ := h2
    exact ⟨fit, big.trans_le ((card_le_card inter_subset_left).trans_eq (Fintype.card_piFinset _))⟩
  · exact h'.elim
  · exact h'.elim

theorem pass_all (F : ℕ) (plan : List Bool → Message Unit) (Δ : Column → Digit) (s : Lossy)
    (h : ¬ (s.stop ∨ F < s.verdicts.count false)) (hv : (Lossy.step F plan Δ s).verdicts = true :: s.verdicts)
    (na : ¬ (Lossy.step F plan Δ s).abort) : ∀ C ∈ (plan s.verdicts).claims, Fintype.piFinset (Lossy.step F plan Δ s).G ⊆ C := by
  unfold Lossy.step at hv na ⊢
  dsimp only at hv na ⊢
  rw [if_neg h] at hv na ⊢
  split_ifs at hv na ⊢ with h2 h3
  · exact absurd (congrArg List.length hv) (by simp)
  · intro C hC
    by_contra no
    exact h2 ⟨h3.1, C, hC, not_le.1 fun le => na (.inr (.inr ⟨C, hC, le⟩)), no⟩
  · simp at hv

theorem lossy_shrinks (F : ℕ) (plan : List Bool → Message Unit) (Δ : Column → Digit) (s : Lossy) (c : Column) :
    (Lossy.step F plan Δ s).G c ⊆ s.G c := by
  by_cases fr : s.stop ∨ F < s.verdicts.count false
  · rw [show Lossy.step F plan Δ s = s from if_pos fr]
  · rcases Lossy.cases F plan Δ fr with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    exact inter_subset_left

theorem lossy_after_pass (F : ℕ) (plan : List Bool → Message Unit) (Δ : Column → Digit) (s : Lossy)
    (hv : (Lossy.step F plan Δ s).verdicts = true :: s.verdicts) :
    (∀ c, (Lossy.step F plan Δ s).G c ⊆ (plan s.verdicts).column c) ∧
    (¬ (Lossy.step F plan Δ s).abort → 2 ^ 120 < ∏ c, ((Lossy.step F plan Δ s).G c).card) := by
  by_cases fr : s.stop ∨ F < s.verdicts.count false
  · rw [show Lossy.step F plan Δ s = s from if_pos fr] at hv
    exact absurd (congrArg List.length hv) (by simp)
  · rcases Lossy.cases F plan Δ fr with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hv ⊢
    · exact absurd (congrArg List.length hv) (by simp)
    · exact ⟨fun c => inter_subset_right, fun na => not_le.1 fun h => na (.inr (.inl h))⟩
    · simp at hv

theorem lossyPassedClaim : LossyPassedClaim := by
  intro F plan Δ t s m s'
  refine ⟨fun c => ⟨lossy_mem F plan Δ t c, lossy_shrinks F plan Δ s c⟩, stop_gives F plan Δ s, fun hv =>
    ⟨(lossy_after_pass F plan Δ s hv).1, fun na => ⟨(lossy_after_pass F plan Δ s hv).2 na, pass_all F plan Δ s (fun fr => ?_) hv na⟩⟩⟩
  rw [show s' = s from if_pos fr] at hv
  exact absurd (congrArg List.length hv) (by simp)

end Glaze.Samples

end
