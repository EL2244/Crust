import LargeTables.Proof.Engine.Peeks

/-! General facts on weights, masses, paths and runs. -/
noncomputable section
namespace LargeTables.Peeks
open Common Classical
open scoped ENNReal
variable {Q : Type} {R : Q → Type} {α β Ω : Type}

namespace World
variable (W : World R Ω) (ω : Ω)
@[simp] theorem weight_nil : W.weight ω [] = 1 := rfl
theorem weight_cons (e : (q : Q) × R q) (τ : Log R) : W.weight ω (e :: τ) = W.f ω e.1 e.2 * W.weight ω τ := by simp [weight]
theorem weight_append (τ τ' : Log R) : W.weight ω (τ ++ τ') = W.weight ω τ * W.weight ω τ' := by simp [weight]
theorem weight_snoc (τ : Log R) (q : Q) (r : R q) : W.weight ω (τ ++ [⟨q, r⟩]) = W.weight ω τ * W.f ω q r := by simp [weight]
theorem weight_le_one (τ : Log R) : W.weight ω τ ≤ 1 := by
  induction τ with
  | nil => simp
  | cons e τ ih => rw [weight_cons]; exact mul_le_one' (PMF.coe_le_one _ _) ih
theorem weight_ne_zero_iff (τ : Log R) : W.weight ω τ ≠ 0 ↔ ∀ e ∈ τ, W.f ω e.1 e.2 ≠ 0 := by
  induction τ with
  | nil => simp
  | cons e τ ih => rw [weight_cons, mul_ne_zero_iff, ih, List.forall_mem_cons]
/-- Weights agree if the answers have the same chance, peek by peek. -/
theorem weight_congr {Ω' : Type} (W' : World R Ω') (ω' : Ω') {τ : Log R} (h : ∀ e ∈ τ, W.f ω e.1 e.2 = W'.f ω' e.1 e.2) :
    W.weight ω τ = W'.weight ω' τ := by
  unfold weight; rw [List.map_congr_left h]
theorem weight_mono {Ω' : Type} (W' : World R Ω') (ω' : Ω') {τ : Log R} (h : ∀ e ∈ τ, W.f ω e.1 e.2 ≤ W'.f ω' e.1 e.2) :
    W.weight ω τ ≤ W'.weight ω' τ := by
  induction τ with
  | nil => simp
  | cons e τ ih =>
    rw [weight_cons, weight_cons]
    exact mul_le_mul' (h e (by simp)) (ih fun e he => h e (by simp [he]))
/-- With fixed answers the weight is one or zero. -/
theorem weight_eq_ind {τ : Log R} (a : (q : Q) → R q) (h : ∀ e ∈ τ, W.f ω e.1 = pure (a e.1)) :
    W.weight ω τ = ind (∀ e ∈ τ, e.2 = a e.1) := by
  induction τ with
  | nil => simp
  | cons e τ ih =>
    rw [weight_cons, ih fun e he => h e (by simp [he]), h e (by simp), List.forall_mem_cons, ind_and]
    congr 1
theorem mass_mono {φ φ' : Ω → ℝ≥0∞} {τ : Log R} (h : ∀ ω, W.weight ω τ ≠ 0 → φ ω ≤ φ' ω) : W.mass φ τ ≤ W.mass φ' τ :=
  mean_mono _ fun ω _ => by
    by_cases e : W.weight ω τ = 0
    · simp [e]
    · exact mul_le_mul_right (h ω e) _
theorem mass_congr {φ φ' : Ω → ℝ≥0∞} {τ : Log R} (h : ∀ ω, W.weight ω τ ≠ 0 → φ ω = φ' ω) : W.mass φ τ = W.mass φ' τ :=
  le_antisymm (W.mass_mono fun ω e => (h ω e).le) (W.mass_mono fun ω e => (h ω e).ge)
theorem mass_add (φ φ' : Ω → ℝ≥0∞) (τ : Log R) : W.mass (fun ω => φ ω + φ' ω) τ = W.mass φ τ + W.mass φ' τ := by
  simp only [mass, mul_add, mean_add]
theorem mass_mul_const (φ : Ω → ℝ≥0∞) (c : ℝ≥0∞) (τ : Log R) : W.mass (fun ω => φ ω * c) τ = W.mass φ τ * c := by
  simp only [mass, ← mul_assoc, mean_mul_const]
theorem mass_zero (τ : Log R) : W.mass (fun _ => 0) τ = 0 := by simp [mass]
theorem mass_sum {ι : Type} (s : Finset ι) (φ : ι → Ω → ℝ≥0∞) (τ : Log R) : W.mass (fun ω => ∑ i ∈ s, φ i ω) τ = ∑ i ∈ s, W.mass (φ i) τ := by
  simp only [mass, Finset.mul_sum, mean_sum]
end World

/-! ## Paths -/
section Paths
variable {I I' : α → Log R → Prop} {J J' : Log R → Q → Prop}
theorem Ends.mono (h : ∀ a τ, I a τ → I' a τ) {D : Prog Q R α} {τ : Log R} (e : Ends I D τ) : Ends I' D τ := by
  induction D generalizing τ with
  | ret a => exact h _ _ e
  | draw p k ih => exact fun b hb => ih b (e b hb)
  | ask q k ih => exact fun r => ih r (e r)
theorem Ends.and {D : Prog Q R α} {τ : Log R} (e : Ends I D τ) (e' : Ends I' D τ) : Ends (fun a τ => I a τ ∧ I' a τ) D τ := by
  induction D generalizing τ with
  | ret a => exact ⟨e, e'⟩
  | draw p k ih => exact fun b hb => ih b (e b hb) (e' b hb)
  | ask q k ih => exact fun r => ih r (e r) (e' r)
theorem ends_true (D : Prog Q R α) (τ : Log R) : Ends (fun _ _ => True) D τ := by
  induction D generalizing τ with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b τ
  | ask q k ih => exact fun r => ih r _
/-- Logs only grow. -/
theorem ends_prefix (D : Prog Q R α) (τ : Log R) : Ends (fun _ τ' => τ <+: τ') D τ := by
  induction D generalizing τ with
  | ret a => exact List.prefix_rfl
  | draw p k ih => exact fun b _ => ih b τ
  | ask q k ih => exact fun r => (ih r _).mono fun _ _ h => (List.prefix_append _ _).trans h
/-- A property of all ends that are met. -/
theorem ends_iff_all {D : Prog Q R α} {τ : Log R} : Ends I D τ ↔ ∀ a τ', ¬ Ends (fun a' τ'' => ¬ (a' = a ∧ τ'' = τ')) D τ → I a τ' := by
  refine ⟨fun e a τ' h => by_contra fun n => h (e.mono fun a' τ'' i ⟨x, y⟩ => n (x ▸ y ▸ i)), fun h => ?_⟩
  induction D generalizing τ with
  | ret a => exact h a τ fun n => n ⟨rfl, rfl⟩
  | draw p k ih => exact fun b hb => ih b fun a τ' n => h a τ' fun e => n (e b hb)
  | ask q k ih => exact fun r => ih r fun a τ' n => h a τ' fun e => n (e r)
@[simp] theorem ends_pure (a : α) (τ : Log R) : Ends I (pure a : Prog Q R α) τ ↔ I a τ := Iff.rfl
theorem ends_bind {I : β → Log R → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {τ : Log R} :
    Ends I (p >>= f) τ ↔ Ends (fun a τ' => Ends I (f a) τ') p τ := by
  induction p generalizing τ with
  | ret a => rfl
  | draw p k ih => exact forall₂_congr fun b _ => ih b
  | ask q k ih => exact forall_congr' fun r => ih r
theorem ends_map {I : β → Log R → Prop} {p : Prog Q R α} {f : α → β} {τ : Log R} : Ends I (f <$> p) τ ↔ Ends (fun a τ' => I (f a) τ') p τ := ends_bind
theorem ends_call {q : Q} {I : R q → Log R → Prop} {τ : Log R} : Ends I (call q) τ ↔ ∀ r, I r (τ ++ [⟨q, r⟩]) := Iff.rfl
theorem ends_sample {p : PMF α} {τ : Log R} : Ends I (sample p : Prog Q R α) τ ↔ ∀ b ∈ p.support, I b τ := Iff.rfl
theorem Asks.mono (h : ∀ τ q, J τ q → J' τ q) {D : Prog Q R α} {τ : Log R} (e : Asks J D τ) : Asks J' D τ := by
  induction D generalizing τ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (e b hb)
  | ask q k ih => exact ⟨h _ _ e.1, fun r => ih r (e.2 r)⟩
@[simp] theorem asks_pure (a : α) (τ : Log R) : Asks J (pure a : Prog Q R α) τ := trivial
theorem asks_bind {p : Prog Q R α} {f : α → Prog Q R β} {τ : Log R} :
    Asks J (p >>= f) τ ↔ Asks J p τ ∧ Ends (fun a τ' => Asks J (f a) τ') p τ := by
  induction p generalizing τ with
  | ret a => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | draw p k ih => exact ⟨fun h => ⟨fun b hb => ((ih b).1 (h b hb)).1, fun b hb => ((ih b).1 (h b hb)).2⟩, fun h b hb => (ih b).2 ⟨h.1 b hb, h.2 b hb⟩⟩
  | ask q k ih =>
    exact ⟨fun h => ⟨⟨h.1, fun r => ((ih r).1 (h.2 r)).1⟩, fun r => ((ih r).1 (h.2 r)).2⟩, fun h => ⟨h.1.1, fun r => (ih r).2 ⟨h.1.2 r, h.2 r⟩⟩⟩
theorem asks_map {p : Prog Q R α} {f : α → β} {τ : Log R} : Asks J (f <$> p) τ ↔ Asks J p τ :=
  asks_bind.trans ⟨fun h => h.1, fun h => ⟨h, (ends_true p τ).mono fun _ _ _ => trivial⟩⟩
theorem asks_call {q : Q} {τ : Log R} : Asks J (call q : Prog Q R (R q)) τ ↔ J τ q := ⟨fun h => h.1, fun h => ⟨h, fun _ => trivial⟩⟩
theorem asks_sample {p : PMF α} {τ : Log R} : Asks J (sample p : Prog Q R α) τ := fun _ _ => trivial
/-- Each peek of a last log met J. -/
theorem Asks.ends {D : Prog Q R α} {τ : Log R} (e : Asks J D τ) :
    Ends (fun _ τ' => ∀ τ₁ x τ₂, τ' = τ₁ ++ x :: τ₂ → τ.length ≤ τ₁.length → J τ₁ x.1) D τ := by
  induction D generalizing τ with
  | ret a => intro τ₁ x τ₂ h l; have := congrArg List.length h; simp at this; omega
  | draw p k ih => exact fun b hb => ih b (e b hb)
  | ask q k ih =>
    refine fun r => ((ih r (e.2 r)).and (ends_prefix _ _)).mono fun _ τ' ⟨h, pre⟩ τ₁ x τ₂ eq l => ?_
    rcases l.lt_or_eq with l | l
    · exact h τ₁ x τ₂ eq (by simpa using l)
    · obtain ⟨t, rfl⟩ := pre
      rw [List.append_assoc] at eq
      obtain ⟨rfl, e2⟩ := List.append_inj eq l
      obtain ⟨rfl, -⟩ := List.cons.inj e2
      exact e.1
end Paths

/-! ## Runs -/
namespace World
variable (W : World R Ω)
theorem mem_law {I : α → Log R → Prop} {ω : Ω} {D : Prog Q R α} {τ : Log R} (e : Ends I D τ) (w : W.weight ω τ ≠ 0) :
    ∀ r ∈ (lawWith (W.host ω) D τ).support, I r.1 r.2 ∧ W.weight ω r.2 ≠ 0 := by
  induction D generalizing τ with
  | ret a => intro r hr; simp only [lawWith, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨e, w⟩
  | draw p k ih =>
    intro r hr
    simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr
    exact ih b (e b hb) w r hr
  | ask q k ih =>
    intro r hr
    simp only [lawWith, host, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨_, ⟨a, ha, rfl⟩, hr⟩ := hr
    exact ih a (e a) (by rw [weight_snoc]; exact mul_ne_zero w ha) r hr
theorem mem_run {I : α → Log R → Prop} {D : Prog Q R α} (e : Ends I D []) :
    ∀ r ∈ (W.run D).support, I r.2.1 r.2.2 ∧ W.weight r.1 r.2.2 ≠ 0 := by
  intro r hr
  simp only [run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨ω, -, a, ha, rfl⟩ := hr
  exact W.mem_law e (by simp) a ha
theorem mean_run (D : Prog Q R α) (φ : Ω × α × Log R → ℝ≥0∞) :
    mean (W.run D) φ = mean W.μ fun ω => mean (lawWith (W.host ω) D []) fun r => φ (ω, r) := by simp only [run, mean_bind, mean_map]
end World

theorem hit_snoc {B : Log R → (q : Q) → R q → Prop} {τ : Log R} {q : Q} {r : R q} : Hit B (τ ++ [⟨q, r⟩]) ↔ Hit B τ ∨ B τ q r := by
  constructor
  · rintro ⟨τ₁, e, τ₂, h, b⟩
    rcases List.eq_nil_or_concat τ₂ with rfl | ⟨τ₃, x, rfl⟩
    · obtain ⟨rfl, e2⟩ := List.append_inj' h rfl
      obtain ⟨rfl, -⟩ := List.cons.inj e2
      exact .inr b
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
      exact .inl ⟨τ₁, e, τ₃, (List.append_inj' h rfl).1, b⟩
  · rintro (⟨τ₁, e, τ₂, rfl, b⟩ | b)
    · exact ⟨τ₁, e, τ₂ ++ [⟨q, r⟩], by simp, b⟩
    · exact ⟨τ, ⟨q, r⟩, [], rfl, b⟩
theorem not_hit_nil {B : Log R → (q : Q) → R q → Prop} : ¬ Hit B [] := fun ⟨τ₁, e, τ₂, h, _⟩ => by simp at h
theorem hit_iff_mem {E : Q → Prop} {τ : Log R} : Hit (fun _ q _ => E q) τ ↔ ∃ e ∈ τ, E e.1 :=
  ⟨fun ⟨τ₁, e, τ₂, h, b⟩ => ⟨e, by simp [h], b⟩, fun ⟨e, he, b⟩ => let ⟨s, t, h⟩ := List.append_of_mem he; ⟨s, e, t, h, b⟩⟩
@[simp] theorem total_nil (c : Log R → Q → ℝ≥0∞) : total c [] = 0 := by simp [total]
theorem total_snoc (c : Log R → Q → ℝ≥0∞) (τ : Log R) (e : (q : Q) × R q) : total c (τ ++ [e]) = total c τ + c τ e.1 := by
  have l : (τ ++ [e]).length = τ.length + 1 := by simp
  unfold total
  rw [← (finCongr l.symm).sum_comp, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [List.take_append_of_le_length i.2.le]
  · simp
theorem total_mul (c : Log R → Q → ℝ≥0∞) (k : ℝ≥0∞) (τ : Log R) : total (fun τ q => c τ q * k) τ = total c τ * k := by
  simp only [total, Finset.sum_mul]
theorem total_eq_sum (c : Q → ℝ≥0∞) (τ : Log R) : total (fun _ q => c q) τ = (τ.map fun e => c e.1).sum := by
  induction τ using List.reverseRecOn with
  | nil => simp
  | append_singleton τ e ih => rw [total_snoc, ih]; simp

end LargeTables.Peeks
