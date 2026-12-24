import Quantum.Lift.Statement.TwoStep
/-! # The distributions of the cells -/
noncomputable section
namespace Quantum.TwoStep
open Classical Common Function
open scoped ENNReal
variable {X Y U O M C : Type}

theorem map_ne_zero {μ : PMF O} {f : O → C} {o : O} (h : μ o ≠ 0) : μ.map f (f o) ≠ 0 :=
  (PMF.mem_support_map_iff f μ _).2 ⟨o, h, rfl⟩
theorem given_apply {μ : PMF O} {f : O → C} {c : C} (h : μ.map f c ≠ 0) (o : O) :
    given μ (f · = c) o = (if f o = c then μ o else 0) * (μ.map f c)⁻¹ := by
  obtain ⟨o', ho, e⟩ := (PMF.mem_support_map_iff f μ c).1 h
  rw [given, dif_pos ⟨o', e, ho⟩, PMF.filter_apply, PMF.map_apply]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, eq_comm (a := c)]
theorem given_support {μ : PMF O} {f : O → C} {c : C} (h : μ.map f c ≠ 0) {o : O} (ho : o ∈ (given μ (f · = c)).support) :
    f o = c := by
  by_contra e
  exact ho (by rw [given_apply h, if_neg e, zero_mul])
/-- A challenge from κ, and then an answer with that challenge. -/
theorem bind_given {μ : PMF O} {f : O → C} {κ : PMF C} (h : ∀ c, κ c ≠ 0 → μ.map f c ≠ 0) (o : O) :
    ((κ.bind fun c => given μ (f · = c)) o).toReal = (κ (f o)).toReal / (μ.map f (f o)).toReal * (μ o).toReal := by
  rw [PMF.bind_apply, tsum_eq_single (f o) fun c hc => ?_]
  · by_cases z : κ (f o) = 0
    · simp [z]
    · rw [given_apply (h _ z), if_pos rfl, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]; ring
  · by_cases z : κ c = 0
    · simp [z]
    · rw [given_apply (h _ z), if_neg hc.symm]; simp
variable [Fintype Y] [Nonempty Y] [Fintype O] [Nonempty O] (T : TwoStep X Y U O M C)
theorem unif_ne (o : O) : unif O o ≠ 0 := by simp
theorem map_head : (unif O).map T.head = unif Y := by
  let : Fintype U := Fintype.ofInjective (fun u => T.split.symm (Classical.arbitrary Y, u)) fun u u' e => by simpa using e
  have : Nonempty U := ⟨(T.split (Classical.arbitrary O)).2⟩
  ext y
  rw [PMF.map_apply, ← T.split.symm.tsum_eq, tsum_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single y (fun y' _ n => by simp [head, n.symm]) (by simp)]
  simp only [head, Equiv.apply_symm_apply, if_true, PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_congr T.split, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp), mul_left_comm, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
theorem map_label : (unif O).map (fun o => T.label (T.head o)) = (unif Y).map T.label := by
  rw [← T.map_head, PMF.map_comp]; rfl
/-- The answer with its short string moved by σ. -/
def move (σ : Equiv.Perm Y) : Equiv.Perm O := T.split.trans ((σ.prodCongr (Equiv.refl U)).trans T.split.symm)
omit [Fintype Y] [Nonempty Y] [Fintype O] [Nonempty O] in
theorem head_move (σ : Equiv.Perm Y) (o : O) : T.head (T.move σ o) = σ (T.head o) := by simp [head, move]
omit [Fintype O] [Nonempty O] in
theorem map_equiv (p : PMF O) (e : Equiv.Perm O) (o : O) : p.map e o = p (e.symm o) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm o) fun o' n => if_neg fun u => n (by rw [u]; simp)]; simp

/-- The value at a short point with the label of y, and else a uniform value. -/
def labelled (x : X) (y : Y) : PMF O := if x ∈ Set.range T.short then given (unif O) (T.ball · = T.label y) else unif O
/-- The value at a short point with a challenge from κ. -/
def balled (κ : PMF C) (x : X) : PMF O :=
  if x ∈ Set.range T.short then κ.bind fun c => given (unif O) (T.ball · = c) else unif O
/-- The values that the reduction gives. -/
def merged (κ : PMF C) (π : Equiv.Perm Y) (x : X) : PMF O := if (T.name x).isSome then
    (κ.bind fun c => given (unif O) fun o => T.label (T.head o) = c).map (T.move π.symm)
  else T.labelled x (π (invFun T.short x))
variable {T} {κ : PMF C} {ε δ : ℝ} (N : T.Near κ ε δ)
include N
theorem Near.ball_ne {c : C} (h : κ c ≠ 0) : (unif O).map T.ball c ≠ 0 := fun z => by
  have := N.ball c
  rw [z] at this
  exact absurd this (not_le.2 (mul_pos (by linarith [N.ε1]) (ENNReal.toReal_pos h (κ.apply_ne_top c))))
theorem Near.zero_iff (c : C) : (unif Y).map T.label c = 0 ↔ κ c = 0 := by
  have := N.label c
  have r (p : PMF C) : p c = 0 ↔ (p c).toReal = 0 := by simp [ENNReal.toReal_eq_zero_iff, p.apply_ne_top c]
  rw [r, r]
  have a := ENNReal.toReal_nonneg (a := (unif Y).map T.label c)
  have b := ENNReal.toReal_nonneg (a := κ c)
  dsimp only at this
  generalize ((unif Y).map T.label c).toReal = k at *
  constructor <;> intro z <;> rw [z] at this
  · rw [min_eq_left b] at this; exact le_antisymm (by simpa using this) b
  · rw [min_eq_right a] at this; simpa using this
theorem Near.label_ne {c : C} (h : κ c ≠ 0) : (unif O).map (fun o => T.label (T.head o)) c ≠ 0 := by
  rw [map_label]; exact fun z => h ((N.zero_iff c).1 z)
theorem Near.label_ball (y : Y) : (unif O).map T.ball (T.label y) ≠ 0 :=
  N.ball_ne fun z => map_ne_zero (μ := unif Y) (by simp) ((N.zero_iff _).2 z)
theorem Near.mix (x : X) (o : O) : (1 - ε) * (T.balled κ x o).toReal ≤ (unif O o).toReal := by
  unfold balled
  split
  · have pos : 0 < ((unif O).map T.ball (T.ball o)).toReal := ENNReal.toReal_pos (map_ne_zero (unif_ne o)) (PMF.apply_ne_top _ _)
    rw [bind_given fun _ => N.ball_ne, ← mul_assoc, ← mul_div_assoc]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg ((div_le_one pos).2 (N.ball _))
  · exact mul_le_of_le_one_left ENNReal.toReal_nonneg (by linarith [N.ε0])
theorem Near.tilt_short (x : X) (o : O) :
    |((unif Y).bind (T.labelled x) o).toReal - (T.balled κ x o).toReal| ≤ δ * (T.balled κ x o).toReal := by
  unfold balled labelled
  split
  · have e : ((unif Y).bind fun y => given (unif O) (T.ball · = T.label y)) =
        ((unif Y).map T.label).bind fun c => given (unif O) (T.ball · = c) := (PMF.bind_map (unif Y) T.label fun c => given (unif O) (T.ball · = c)).symm
    rw [e, bind_given fun c z => N.ball_ne fun u => z ((N.zero_iff c).2 u), bind_given fun _ => N.ball_ne, ← sub_mul, ← sub_div,
      abs_mul, abs_div, abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc, ← mul_div_assoc]
    gcongr
    exact (N.label _).trans (mul_le_mul_of_nonneg_left (min_le_right ..) N.δ0)
  · simpa using mul_nonneg N.δ0 (by positivity)
omit N [Fintype Y] [Nonempty Y] [Fintype O] [Nonempty O] in
theorem Apart.not_short (P : T.Apart) {x : X} (h : (T.name x).isSome) : x ∉ Set.range T.short := by
  rintro ⟨y, rfl⟩; simp [P.none] at h
theorem Near.tilt_long (P : T.Apart) (π : Equiv.Perm Y) (x : X) (o : O) :
    |(T.merged κ π x o).toReal - (T.labelled x (π (invFun T.short x)) o).toReal| ≤
      δ * (T.labelled x (π (invFun T.short x)) o).toReal := by
  unfold merged
  split
  · rename_i h
    obtain ⟨o', e⟩ : ∃ o', o' = (T.move π.symm).symm o := ⟨_, rfl⟩
    have pos : 0 < ((unif Y).map T.label (T.label (T.head o'))).toReal :=
      ENNReal.toReal_pos (map_ne_zero (by simp)) (PMF.apply_ne_top _ _)
    have u : unif O o' = unif O o := by simp
    rw [labelled, if_neg (P.not_short h), map_equiv, ← e, bind_given fun _ => N.label_ne, map_label, u, ← sub_one_mul, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg, div_sub_one pos.ne', abs_div, abs_of_pos pos]
    gcongr
    rw [div_le_iff₀ pos, abs_sub_comm]
    exact (N.label _).trans (mul_le_mul_of_nonneg_left (min_le_left ..) N.δ0)
  · simpa using mul_nonneg N.δ0 ENNReal.toReal_nonneg
end Quantum.TwoStep
