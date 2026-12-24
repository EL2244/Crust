import NativeChallenges.MerklePaths
open Finset Classical
noncomputable section
namespace ChallengeRewinding

/-- If no table of at most N runs gives a string that decodes, every used state counts as a failure. -/
theorem Model.ext_of_undec {Ω S C Root Pos Sym : Type} [Fintype Ω] [Fintype C] [Fintype S] [Inhabited Sym]
    (m : Model Ω S C Root Pos Sym) (K N : ℕ) (h : ∀ s ω, m.use s ω → ∀ B : Finset Ω, B.card ≤ N → m.Undec s B) :
    m.ext K N (· ≠ .wit) = Pr m.w (fun ω => ∃ s, m.use s ω) := by
  unfold Model.ext
  have : ∀ z : m.Tabs (fun _ => N), (fun ω => ∃ s, m.use s ω ∧ m.loop K s N ∅ (z s) ≠ .wit) = fun ω => ∃ s, m.use s ω := by
    intro z; funext ω
    refine propext ⟨fun ⟨s, hs, _⟩ => ⟨s, hs⟩, fun ⟨s, hs⟩ => ⟨s, hs, fun hw => ?_⟩⟩
    obtain ⟨B, hB, τ, hτ, ha⟩ := m.loop_wit K s _ _ _ hw
    refine h s ω hs B ((card_le_card hB).trans ?_) τ hτ ha
    rw [empty_union]; exact card_image_le.trans (by simp)
  simp_rw [this]
  rw [← sum_mul, m.W_sum, one_mul]

/-! An instance with two rounds. The first message is a string of n+1 bits and the second is read in full.
The second challenge names t+1 positions of the first message, which must all hold true.
A string decodes if more than half of it is true. The prover commits to a string a0, and its proof is used
if it passes. -/
namespace SpotCheck
variable (n t : ℕ)
abbrev Ch := Fin (t+1) → Fin (n+1)
def u : Ch n t → ℝ := iid fun _ => 1 / (n+1 : ℝ)
lemma u_nonneg (c) : 0 ≤ u n t c := iid_nonneg (fun _ => by positivity) c
lemma u_sum : ∑ c, u n t c = 1 := iid_sum (by simp; field_simp)

def passes : List ((Fin (n+1) → Bool) × Ch n t) → Prop
  | [(a, _), (_, c)] => ∀ j, a (c j) = true
  | _ => False
def decodes (a : Fin (n+1) → Bool) : Prop := n + 1 < 2 * (univ.filter fun p => a p = true).card

lemma decodes_card {a} (hd : decodes n a) (T : Finset (Fin (n+1))) (h : ∀ p, a p = true → p ∈ T) : n + 1 < 2 * T.card :=
  hd.trans_le (Nat.mul_le_mul_left 2 (card_le_card fun p hp => h p (mem_filter.1 hp).2))

lemma pass_prob (a : Fin (n+1) → Bool) : Pr (u n t) (fun c => ∀ j, a (c j) = true)
    = ((univ.filter fun p => a p = true).card / (n+1 : ℝ)) ^ (t+1) := by
  have e : Pr (u n t) (fun c => ∀ j, a (c j) = true)
      = ∏ _j : Fin (t+1), ∑ p, if a p = true then 1 / (n+1 : ℝ) else 0 := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : ∀ j, a (c j) = true
    · rw [if_pos hc]; simp [u, iid, hc]
    · rw [if_neg hc]
      push Not at hc; obtain ⟨j, hj⟩ := hc
      exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm
  rw [e, prod_const, card_univ, Fintype.card_fin, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]

lemma miss (a : Fin (n+1) → Bool) (h : ¬ decodes n a) :
    Pr (u n t) (fun c => ∀ j, a (c j) = true) ≤ (1/2) ^ (t+1) := by
  rw [pass_prob]
  have h2 : (2 * (univ.filter fun p => a p = true).card : ℝ) ≤ n + 1 := by
    exact_mod_cast not_lt.1 h
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [div_le_iff₀ (by positivity)]; linarith

lemma Pr_prod (A B : Ch n t → Prop) :
    Pr (fun ω : Ch n t × Ch n t => u n t ω.1 * u n t ω.2) (fun ω => A ω.1 ∧ B ω.2) = Pr (u n t) A * Pr (u n t) B := by
  unfold Pr
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hA : A a <;> by_cases hB : B b <;> simp [hA, hB]
lemma Pr_true : Pr (u n t) (fun _ => True) = 1 := by simp [Pr, u_sum]

variable (a0 : Fin (n+1) → Bool)
def model : Model (Ch n t × Ch n t) (Option (Ch n t)) (Ch n t) Unit (Fin (n+1)) Bool where
  w ω := u n t ω.1 * u n t ω.2
  hw ω := mul_nonneg (u_nonneg n t _) (u_nonneg n t _)
  w1 := by rw [Fintype.sum_prod_type, ← sum_mul_sum, u_sum, one_mul]
  μ _ := u n t
  r := 2
  rpos := by norm_num
  rd s := if s = none then 0 else 1
  anc s j := if j = 0 then none else s
  ch s _ := s.getD default
  vis s ω := ∀ c, s = some c → ω.1 = c
  rho s ω := if s = none then ω.1 else ω.2
  fresh s B := by
    have h1 := Pr_prod n t B (fun _ => True)
    have h2 := Pr_prod n t (fun _ => True) (fun _ => True)
    cases s with
    | none => simp only [Pr_true, and_true, mul_one] at h1 h2; simpa [h2] using h1
    | some c =>
      have h3 := Pr_prod n t (· = c) B
      have h4 := Pr_prod n t (· = c) (fun _ => True)
      simp only [Pr_true, and_true, mul_one] at h4
      simpa [h4, mul_comm] using h3
  posns i := if i = 0 then univ else {0}
  use s ω := s = none ∧ ∀ j, a0 (ω.2 j) = true
  σ _ ω i := if i = 0 then none else some ω.1
  rt _ _ _ := ()
  opn _ ω i := if i = 0 then univ.image ω.2 else {0}
  sym _ _ i p := if i = 0 then a0 p else true
  σ0 s _ h := by simp [h.1]
  σvis _ ω _ i _ := by by_cases h : i = 0 <;> simp [h]
  σrd _ _ _ i hi := by interval_cases i <;> simp
  σanc _ _ _ i hi j hj := by interval_cases i <;> interval_cases j <;> simp
  σch _ _ _ i hi j hj := by interval_cases i <;> interval_cases j <;> simp
  opn_ne _ _ _ i _ := by by_cases h : i = 0 <;> simp [h]
  opn_sub _ _ _ i _ := by by_cases h : i = 0 <;> simp [h]
  acc _ := passes n t
  alive _ := passes n t
  dec _ := decodes n
  eps i := if i = 0 then 0 else (1/2) ^ (t+1)
  heps i := by split_ifs <;> positivity
  opened_acc _ ω hu a h := by
    simp only [tr, List.range_succ, List.range_zero, List.map, List.nil_append, List.cons_append, passes]
    intro j; exact (h 0 (by norm_num) _ (by simp)).trans (by simpa using hu.2 j)
  rbr1 _ := by simp [passes]
  rbr2 _ _ _ h := h
  rbr3 _ i a c hi hd _ := by
    interval_cases i
    · simp [tr, passes, Pr]
    · simpa [tr, passes] using miss n t (a 0) hd

lemma no_coll (s A) : ¬ (model n t a0).Coll 1 s A := by
  rintro (h | ⟨a, _, b, _, _, _, _, p, _, _, h⟩)
  · refine absurd h (not_lt.2 (card_le_one.2 fun x hx y hy => ?_))
    simp only [Model.Tups, mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, rfl⟩ := hy
    rfl
  · exact h rfl

lemma loop_ne_coll (s) : ∀ N A x, (model n t a0).loop 1 s N A x ≠ .coll := by
  intro N
  induction N with
  | zero => intro A x; unfold Model.loop; rw [if_neg (no_coll n t a0 s A)]; split_ifs <;> simp
  | succ N ih => intro A x; unfold Model.loop; rw [if_neg (no_coll n t a0 s A)]; split_ifs; exacts [ih _ _, by simp]

lemma use_prob : Pr (model n t a0).w (fun ω => ∃ s, (model n t a0).use s ω)
    = ((univ.filter fun p => a0 p = true).card / (n+1 : ℝ)) ^ (t+1) := by
  have := Pr_prod n t (fun _ => True) (fun c => ∀ j, a0 (c j) = true)
  rw [Pr_true, one_mul, pass_prob] at this
  simpa [model] using this

lemma look_true {B τ p} (h : (model n t a0).look none B τ p = true) : a0 p = true ∧ ∃ ω ∈ B, p ∈ univ.image ω.2 := by
  rcases (model n t a0).look_cases none B τ p with e | ⟨ω, h1, _, h2, e⟩
  · rw [e] at h; cases h
  · rw [e] at h
    exact ⟨by simpa [Model.sy, model] using h, ω, h1, by simpa [Model.op, model] using h2⟩

/-- The bound of extraction_prob' for this instance. -/
theorem bound (N : ℕ) (hN : 4 * (n+1) ≤ N) :
    (model n t a0).ext 1 N (· ≠ .wit) ≤ 4 * (1/2) ^ (t+1) + Real.exp (-(N:ℝ) / 8) := by
  have h := (model n t a0).extraction_prob' 1 N (fun _ => 7) (by simpa [model] using hN)
    (fun i hi => by have : i ≠ 0 := by have := (mem_Ico.1 hi).1; omega
                    simp [model, this])
  have hc : (model n t a0).ext 1 N (· = .coll) = 0 :=
    sum_eq_zero fun z _ => by simp [Pr, loop_ne_coll]
  have hl : (model n t a0).late_pair_mass 1 (fun _ => 7) = 0 :=
    sum_eq_zero fun z _ => by simp [Pr, Model.Late, no_coll]
  have hv : ∑ s, (model n t a0).eps ((model n t a0).rd s) * Pr (model n t a0).w ((model n t a0).vis s) = (1/2) ^ (t+1) := by
    have : ∀ c, Pr (model n t a0).w ((model n t a0).vis (some c)) = u n t c := fun c => by
      have h4 := Pr_prod n t (· = c) (fun _ => True)
      simp only [Pr_true, and_true, mul_one] at h4
      have : Pr (u n t) (· = c) = u n t c := by
        unfold Pr; rw [sum_eq_single c] <;> simp +contextual
      simpa [model, this] using h4
    rw [Fintype.sum_option]
    simp only [this]
    simp [model, ← mul_sum, u_sum]
  have hu : ∑ s, Pr (model n t a0).w ((model n t a0).use s) ≤ 1 := by
    have := (Pr_mono (model n t a0).hw (A := (model n t a0).use none) (B := fun _ => True) fun _ _ => trivial).trans_eq
      (by simpa [Pr] using (model n t a0).w1)
    rw [Fintype.sum_option, sum_eq_zero fun c _ => by simp [Pr, model], add_zero]
    exact this
  rw [hc, hl, hv] at h
  have := mul_le_of_le_one_left (Real.exp_pos (-(N:ℝ) / 8)).le hu
  simp only [Nat.cast_one, one_mul] at h
  linarith

/-- At the length of the prototype's first message, with a round error of 2^-130 and 4·204800 samples. -/
theorem bound_at_parameters (a0) :
    (model 204799 129 a0).ext 1 819200 (· ≠ .wit) ≤ (1/2) ^ 128 + Real.exp (-102400) := by
  have := bound 204799 129 a0 819200 (by norm_num)
  norm_num at this ⊢
  exact this

/-- The honest prover's proof is used in every run. -/
theorem always_used : Pr (model n t fun _ => true).w (fun ω => ∃ s, (model n t fun _ => true).use s ω) = 1 := by
  rw [use_prob]; simp; rw [div_self (by positivity), one_pow]

/-- A prover whose string is exactly half true defeats the extractor with probability 2^-(t+1), for every number of
samples. So the first term of the bound is needed, and is within a factor of 4 of the truth. -/
theorem half_true (h : 2 * (univ.filter fun p => a0 p = true).card = n + 1) (N : ℕ) :
    (model n t a0).ext 1 N (· ≠ .wit) = (1/2) ^ (t+1) := by
  rw [Model.ext_of_undec, use_prob]
  · have : (n + 1 : ℝ) = 2 * (univ.filter fun p => a0 p = true).card := by exact_mod_cast h.symm
    have p : (0:ℝ) < (univ.filter fun p => a0 p = true).card := by
      have : (0:ℝ) < n + 1 := by positivity
      linarith
    rw [this]; congr 1; field_simp
  · rintro s ω ⟨rfl, -⟩ B - τ - hd
    have := decodes_card n hd (univ.filter fun p => a0 p = true)
      fun p hp => mem_filter.2 ⟨mem_univ _, (look_true n t a0 hp).1⟩
    omega

/-- The extractor knows only what its samples open: with too few of them it always fails. -/
theorem few_samples (N : ℕ) (h : 2 * (N * (t+1)) ≤ n + 1) :
    (model n t fun _ => true).ext 1 N (· ≠ .wit) = 1 := by
  rw [Model.ext_of_undec, always_used]
  rintro s ω ⟨rfl, -⟩ B hB τ - hd
  have h1 := decodes_card n hd (B.biUnion fun ω => univ.image ω.2) fun p hp => mem_biUnion.2 (look_true n t _ hp).2
  have h2 := (card_biUnion_le_card_mul B (fun ω => univ.image ω.2) (t+1) fun ω _ =>
    card_image_le.trans (by simp)).trans (Nat.mul_le_mul_right _ hB)
  exact absurd (h1.trans_le ((Nat.mul_le_mul_left 2 (by convert h2)).trans h)) (lt_irrefl _)
end SpotCheck
#print axioms SpotCheck.bound_at_parameters
#print axioms SpotCheck.half_true
#print axioms SpotCheck.few_samples
end ChallengeRewinding
