import LowDegreePcd.ChargingLemma
/-! The rank rule: the lazy sampler with Query and Program against 'answer from f'. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Finset Classical
noncomputable section
namespace LowDegreeOracle.RankRule
variable {F Φ Y O : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]
  [Fintype (Φ →ₗ[F] Y)] [Fintype Y]

/-- everything outside G, with its coins fixed: an adaptive tree of operations -/
inductive Prog (Φ Y O : Type) where
  | done (o : O) : Prog Φ Y O
  | query (φ : Φ) (k : Y → Prog Φ Y O) : Prog Φ Y O
  | prog (p : Φ) (y : Y) (k : Prog Φ Y O) : Prog Φ Y O

abbrev ins (S : Submodule F Φ) (φ : Φ) : Submodule F Φ := S ⊔ Submodule.span F {φ}
/-- the completions of the partial table g|S -/
def cos (S : Submodule F Φ) (g : Φ →ₗ[F] Y) : Finset (Φ →ₗ[F] Y) := univ.filter (Agree S g)
theorem mem_cos {S : Submodule F Φ} {g f : Φ →ₗ[F] Y} : f ∈ cos S g ↔ Agree S g f := by simp [cos]
theorem cos_pos (S : Submodule F Φ) (g : Φ →ₗ[F] Y) : (0:ℝ) < (cos S g).card := by
  exact_mod_cast card_pos.2 ⟨g, mem_cos.2 fun _ _ => rfl⟩

theorem ex_ext (S : Submodule F Φ) (g : Φ →ₗ[F] Y) (φ : Φ) (y : Y) :
    ∃ g' : Φ →ₗ[F] Y, φ ∉ S → Agree S g g' ∧ g' φ = y := by
  by_cases h : φ ∈ S
  · exact ⟨0, fun c => absurd h c⟩
  obtain ⟨d, h1, h2⟩ := exists_shift (ι := Unit) S (fun _ => φ) (fun c hc => by
    funext i; by_contra ne
    apply h
    have := S.smul_mem (c i)⁻¹ hc
    simpa [smul_smul, inv_mul_cancel₀ (show c i ≠ 0 from ne)] using this) (fun _ => y - g φ)
  exact ⟨g + d, fun _ => ⟨fun u hu => by simp [h1 u hu], by simp [h2 ()]⟩⟩
/-- the table extended by φ ↦ y -/
def ext (S : Submodule F Φ) (g : Φ →ₗ[F] Y) (φ : Φ) (y : Y) : Φ →ₗ[F] Y := (ex_ext S g φ y).choose

theorem agree_ins {S : Submodule F Φ} {φ} {g f : Φ →ₗ[F] Y} :
    Agree (ins S φ) g f ↔ Agree S g f ∧ g φ = f φ := by
  refine ⟨fun h => ⟨h.mono le_sup_left, h φ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self φ))⟩,
    fun ⟨a, b⟩ u hu => ?_⟩
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
  simp [a s hs, b]
theorem cos_ext {S : Submodule F Φ} {φ} (h : φ ∉ S) (g : Φ →ₗ[F] Y) (y) :
    cos (ins S φ) (ext S g φ y) = (cos S g).filter fun f => f φ = y := by
  obtain ⟨a, b⟩ := (ex_ext S g φ y).choose_spec h
  ext f
  simp only [mem_filter, mem_cos, agree_ins]
  exact and_congr (forall₂_congr fun u hu => by rw [a u hu]; rfl) (by rw [ext, b, eq_comm])
theorem cos_card (S : Submodule F Φ) (g g' : Φ →ₗ[F] Y) : (cos S g).card = (cos S g').card := by
  refine card_bijective (fun f => f + (g' - g)) (Equiv.addRight _).bijective fun f => ?_
  simp only [mem_cos]
  refine forall₂_congr fun u _ => ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply]
  constructor
  · intro h; rw [h]; abel
  · intro h; have := sub_eq_zero.2 h; rw [← sub_eq_zero, ← this]; abel
theorem cos_ins_card {S : Submodule F Φ} {φ} (h : φ ∉ S) (g g' : Φ →ₗ[F] Y) :
    ((cos S g).card : ℝ) = Fintype.card Y * (cos (ins S φ) g').card := by
  rw [card_eq_sum_card_fiberwise (f := fun f => f φ) (s := cos S g) (t := univ) (fun _ _ => by simp)]
  simp only [← cos_ext h, cos_card (ins S φ) _ g']
  simp

/-- **The lazy sampler G.** Expected value of A(output, final f) over unrefused runs, started from the
table g|S: known Queries are read, fresh ones are uniform, a Program inside the span aborts (value 0),
and f is the uniform completion. -/
def lazy (A : O → (Φ →ₗ[F] Y) → ℝ) : Prog Φ Y O → Submodule F Φ → (Φ →ₗ[F] Y) → ℝ
  | .done o, S, g => (∑ f ∈ cos S g, A o f) / (cos S g).card
  | .query φ k, S, g => if φ ∈ S then lazy A (k (g φ)) S g
      else (∑ y, lazy A (k y) (ins S φ) (ext S g φ y)) / Fintype.card Y
  | .prog p y k, S, g => if p ∈ S then 0 else lazy A k (ins S p) (ext S g p y)
/-- probability of a refusal -/
def refuse : Prog Φ Y O → Submodule F Φ → (Φ →ₗ[F] Y) → ℝ
  | .done _, _, _ => 0
  | .query φ k, S, g => if φ ∈ S then refuse (k (g φ)) S g
      else (∑ y, refuse (k y) (ins S φ) (ext S g φ y)) / Fintype.card Y
  | .prog p y k, S, g => if p ∈ S then 1 else refuse k (ins S p) (ext S g p y)

/-! the run that answers from f -/
def out (f : Φ →ₗ[F] Y) : Prog Φ Y O → O
  | .done o => o
  | .query φ k => out f (k (f φ))
  | .prog _ _ k => out f k
def np (f : Φ →ₗ[F] Y) : Prog Φ Y O → ℕ
  | .done _ => 0
  | .query φ k => np f (k (f φ))
  | .prog _ _ k => np f k + 1
/-- f(p) = y and p outside the earlier span, at every Program -/
def Ok (f : Φ →ₗ[F] Y) : Prog Φ Y O → Submodule F Φ → Prop
  | .done _, _ => True
  | .query φ k, S => Ok f (k (f φ)) (ins S φ)
  | .prog p y k, S => p ∉ S ∧ f p = y ∧ Ok f k (ins S p)
def wt (f : Φ →ₗ[F] Y) (Q : Prog Φ Y O) (S : Submodule F Φ) : ℝ :=
  if Ok f Q S then (Fintype.card Y : ℝ) ^ np f Q else 0

theorem cardY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos

/-- **Rank rule**, from any table. -/
theorem rank_rule (A : O → (Φ →ₗ[F] Y) → ℝ) (Q : Prog Φ Y O) (S : Submodule F Φ) (g : Φ →ₗ[F] Y) :
    lazy A Q S g = (∑ f ∈ cos S g, wt f Q S * A (out f Q) f) / (cos S g).card := by
  induction Q generalizing S g with
  | done o => simp [lazy, wt, Ok, np, out]
  | query φ k ih =>
    rw [lazy]
    split_ifs with h
    · have e : ins S φ = S := sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 h)
      rw [ih]; congr 1
      refine sum_congr rfl fun f hf => ?_
      simp only [wt, Ok, np, out, e, mem_cos.1 hf φ h]
    · rw [cos_ins_card h g g, ← sum_fiberwise (cos S g) (fun f => f φ), mul_comm, ← div_div]
      congr 1
      rw [sum_div]
      refine sum_congr rfl fun y _ => ?_
      rw [ih, cos_card _ _ g, cos_ext h]; congr 1
      refine sum_congr (by congr) fun f hf => ?_
      simp only [wt, Ok, np, out, (mem_filter.1 hf).2]
  | prog p y k ih =>
    rw [lazy]
    split_ifs with h
    · simp [wt, Ok, h]
    · rw [ih, cos_ins_card h g g, cos_card _ _ g, cos_ext h, sum_filter, ← div_div]
      congr 1
      rw [sum_div]
      refine sum_congr rfl fun f _ => ?_
      have := (cardY (Y := Y)).ne'
      by_cases c : f p = y <;> by_cases d : Ok f k (ins S p) <;> simp [wt, Ok, np, out, h, c, d]
      field_simp; ring

/-- **Rank rule**, basic form: Pr[f, no refusal] = |Y|^(n_p)/|Φ →ₗ Y| on consistent fresh runs, else 0 -/
theorem rank_rule0 (Q : Prog Φ Y O) (f : Φ →ₗ[F] Y) :
    lazy (fun _ f' => if f' = f then 1 else 0) Q ⊥ 0
      = if Ok f Q ⊥ then (Fintype.card Y : ℝ) ^ np f Q / Fintype.card (Φ →ₗ[F] Y) else 0 := by
  have : cos (⊥ : Submodule F Φ) (0 : Φ →ₗ[F] Y) = univ := by
    ext f; simp [mem_cos, Agree]
  rw [rank_rule, this]
  by_cases c : Ok f Q ⊥ <;> simp [wt, c]

theorem total (Q : Prog Φ Y O) (S : Submodule F Φ) (g : Φ →ₗ[F] Y) :
    lazy (fun _ _ => 1) Q S g + refuse Q S g = 1 ∧ 0 ≤ refuse Q S g := by
  induction Q generalizing S g with
  | done o => simp [lazy, refuse, div_self (cos_pos S g).ne']
  | query φ k ih =>
    rw [lazy, refuse]
    split_ifs with h
    · exact ih ..
    · refine ⟨?_, div_nonneg (sum_nonneg fun y _ => (ih ..).2) cardY.le⟩
      rw [← add_div, ← sum_add_distrib]
      simp [(ih _ _ _).1]
  | prog p y k ih =>
    rw [lazy, refuse]
    split_ifs with h
    · simp
    · exact ih ..

theorem Ok.anti {f : Φ →ₗ[F] Y} {Q : Prog Φ Y O} {S S' : Submodule F Φ} (h : S ≤ S') (a : Ok f Q S') :
    Ok f Q S := by
  induction Q generalizing S S' with
  | done => trivial
  | query φ k ih => exact ih _ (sup_le_sup_right h _) a
  | prog p y k ih => exact ⟨fun c => a.1 (h c), a.2.1, ih (sup_le_sup_right h _) a.2.2⟩

/-- Q' is Q with Queries inserted whose answers steer only other inserted Queries -/
inductive Ins : Prog Φ Y O → Prog Φ Y O → Prop
  | done (o) : Ins (.done o) (.done o)
  | query (φ) {k k'} : (∀ y, Ins (k y) (k' y)) → Ins (.query φ k) (.query φ k')
  | prog (p y) {k k'} : Ins k k' → Ins (.prog p y k) (.prog p y k')
  | add (φ) {Q k'} : (∀ y, Ins Q (k' y)) → Ins Q (.query φ k')

theorem Ins.run {Q Q' : Prog Φ Y O} (h : Ins Q Q') (f : Φ →ₗ[F] Y) :
    out f Q' = out f Q ∧ np f Q' = np f Q ∧ ∀ S, Ok f Q' S → Ok f Q S := by
  induction h with
  | done o => simp
  | query φ _ ih => exact ⟨(ih _).1, (ih _).2.1, fun S => (ih _).2.2 _⟩
  | prog p y _ ih => exact ⟨ih.1, by simp [np, ih.2.1], fun S a => ⟨a.1, a.2.1, ih.2.2 _ a.2.2⟩⟩
  | add φ _ ih => exact ⟨(ih _).1, (ih _).2.1, fun S a => ((ih _).2.2 _ a).anti le_sup_left⟩

/-- inserting, moving or deleting unused Queries: Q1, Q2 are insertions into one Q; every event of
(output, f) has the same mass on the runs refused in neither world -/
theorem move {Q Q1 Q2 : Prog Φ Y O} (h1 : Ins Q Q1) (h2 : Ins Q Q2) (A : O → (Φ →ₗ[F] Y) → ℝ) (S g) :
    lazy (fun o f => if Ok f Q2 S then A o f else 0) Q1 S g
      = lazy (fun o f => if Ok f Q1 S then A o f else 0) Q2 S g := by
  rw [rank_rule, rank_rule]; congr 1
  refine sum_congr rfl fun f _ => ?_
  simp only [wt, (h1.run f).1, (h2.run f).1, (h1.run f).2.1, (h2.run f).2.1]
  split_ifs <;> simp

end LowDegreeOracle.RankRule
#print axioms LowDegreeOracle.RankRule.rank_rule
#print axioms LowDegreeOracle.RankRule.rank_rule0
#print axioms LowDegreeOracle.RankRule.total
#print axioms LowDegreeOracle.RankRule.move
