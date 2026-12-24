import ExactSeeds.Statement.Redraw
import ExactSeeds.Proof.BatchLawSwap
/-! # Draws restricted to an event, up to a constant factor -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown law
open LowerBounds.Exact (law law_bind law_pure law_sample law_map Plain)
open scoped BigOperators ENNReal
variable {α β : Type}

/-- On the event `E`, the distribution `p` is `c` times the distribution `K`. -/
def Scaled (p : PMF α) (E : α → Prop) (c : ℝ≥0∞) (K : PMF α) : Prop :=
  ∀ g, (mean p fun a => ind (E a) * g a) = c * mean K g

theorem scaled_given (p : PMF α) (E : α → Prop) : Scaled p E (p.toOuterMeasure {a | E a}) (given p E) := fun g => by
  rw [mul_mean_given]
  exact congrArg _ (funext fun a => by by_cases h : E a <;> simp [ind, h])
theorem Scaled.given_eq {p K : PMF α} {E : α → Prop} {c : ℝ≥0∞} (h : Scaled p E c K) {a : α} (ha : a ∈ p.support) (hE : E a) :
    given p E = K := ext_mean fun g => by
  have e := h fun _ => 1
  simp only [mul_one, mean_const, mean_ind] at e
  have z : p.toOuterMeasure {a | E a} ≠ 0 := event_ne_zero_iff.2 ⟨a, hE, ha⟩
  rw [← ENNReal.mul_right_inj z (event_ne_top _ _), ← scaled_given p E g, h g, e]
theorem Scaled.congr {p K : PMF α} {E E' : α → Prop} {c : ℝ≥0∞} (h : Scaled p E c K) (e : ∀ a, E' a ↔ E a) :
    Scaled p E' c K := by rwa [show E' = E from funext fun a => propext (e a)]
theorem Scaled.step {p K : PMF α} {E : α → Prop} {c c' : ℝ≥0∞} (h : Scaled p E c K) {F F' : α → ℝ≥0∞}
    (e : ∀ a, F a = c' * F' a) : (mean p fun a => ind (E a) * F a) = c * c' * mean K F' := by
  rw [h, funext e, mean_mul, mul_assoc]
theorem scaled_point (p : PMF α) (a : α) : Scaled p (· = a) (p a) (PMF.pure a) := fun g => by
  rw [mean_pure, ← mean_ind_eq p a, ← mean_mul_const]
  exact congrArg _ (funext fun b => by by_cases h : b = a <;> simp [ind, h])
theorem scaled_unif_point [Fintype α] [Nonempty α] (a : α) :
    Scaled (unif α) (· = a) (Fintype.card α : ℝ≥0∞)⁻¹ (PMF.pure a) := unif_apply a ▸ scaled_point (unif α) a

/-- A uniform draw, given that it lies in the range of an injective map, is the image of a uniform draw. -/
theorem given_unif_range [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : β → α} (hf : Function.Injective f)
    {E : α → Prop} (hE : ∀ a, E a ↔ ∃ b, f b = a) : given (unif α) E = (unif β).map f := by
  refine Scaled.given_eq (c := Fintype.card β / Fintype.card α) (fun g => ?_) (a := f (Classical.arbitrary β)) (by simp)
    ((hE _).2 ⟨_, rfl⟩)
  have z : (Fintype.card β : ℝ≥0∞) ≠ 0 := by simp
  have e : ∑ a, ind (E a) * g a = ∑ b, g (f b) := by
    rw [← sum_image (s := univ) (g := f) (f := g) fun _ _ _ _ h => hf h, ← sum_subset (subset_univ (univ.image f))]
    · exact sum_congr rfl fun a ha => by rw [ind_pos ((hE a).2 (by simpa using ha)), one_mul]
    · exact fun a _ ha => by rw [ind_neg fun h => ha (by simpa using (hE a).1 h), zero_mul]
  rw [mean_map, mean_unif, mean_unif, e, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_comm (Fintype.card β : ℝ≥0∞),
    mul_assoc, mul_left_comm (Fintype.card β : ℝ≥0∞), ENNReal.mul_inv_cancel z (by simp), mul_one, mul_comm]

/-! ## Products -/

theorem scaled_each {n : ℕ} {p K : Fin n → PMF α} {E : Fin n → α → Prop} {c : Fin n → ℝ≥0∞}
    (h : ∀ i, Scaled (p i) (E i) (c i) (K i)) : Scaled (each n p) (fun v => ∀ i, E i (v i)) (∏ i, c i) (each n K) := by
  induction n with
  | zero => intro g; simp [each_zero]
  | succ n ih =>
    intro g
    simp only [mean_each_succ, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ind_and, mul_assoc, mean_mul,
      Fin.prod_univ_succ]
    simp only [ih (fun i => h i.succ) _]
    rw [h 0, mean_mul]
theorem law_each {n : ℕ} (p : Fin n → Plain α) : law (each n p) = each n fun i => law (p i) := by
  induction n with
  | zero => exact law_pure _
  | succ n ih => simp only [each_succ, law_bind, law_pure, ih]; rfl
theorem scaled_lines [Zero α] {n : ℕ} {p : PMF α} {K : ℕ → Plain α} {E : ℕ → α → Prop} {c : ℕ → ℝ≥0∞}
    (h : ∀ l < n, Scaled p (E l) (c l) (law (K l))) :
    Scaled (many n p 0) (fun v => ∀ l < n, E l (v l)) (∏ l : Fin n, c l) (law (eachLine n K)) := fun g => by
  rw [many_eq, eachLine, law_map, law_each, mean_map, mean_map]
  refine Eq.trans (congrArg _ (funext fun v => ?_)) (scaled_each (fun l : Fin n => h l l.2) fun v => g (spread 0 v))
  refine congrArg (· * _) (ind_congr ⟨fun e l => ?_, fun e l hl => ?_⟩)
  · simpa [spread] using e l l.2
  · simpa [spread, hl] using e ⟨l, hl⟩
/-- A difference that has opened fixes the value that was subtracted. -/
theorem scaled_sub {A : Type} [Fintype A] [AddCommGroup A] (n : ℕ) (c D : ℕ → A) :
    Scaled (many n (unif A) 0) (fun x => (fun i => if i < n then c i - x i else 0) = D) (many n (unif A) 0 D)
      (PMF.pure fun i => if i < n then c i - D i else 0) := fun g => by
  rw [mean_pure, ← mean_ind_eq _ D, ← mean_mul_const, ← mean_many_sub n c fun x => ind (x = D) * _]
  refine mean_congr _ fun x hx => ?_
  by_cases h : (fun i => if i < n then c i - x i else 0) = D
  · subst h
    congr 2
    funext i
    split_ifs with hi
    exacts [by simp [hi], many_support hx (not_lt.1 hi)]
  · simp only [ind_neg h, zero_mul]

/-! ## The six uses -/

theorem forall_use {E : Use → Prop} : (∀ u, E u) ↔ E (.low, false) ∧ E (.kept, false) ∧ E (.fresh, false) ∧
    E (.low, true) ∧ E (.kept, true) ∧ E (.fresh, true) :=
  ⟨fun h => ⟨h _, h _, h _, h _, h _, h _⟩, fun ⟨_, _, _, _, _, _⟩ u => by rcases u with ⟨_ | _ | _, _ | _⟩ <;> assumption⟩
/-- A value for each use, from six values. -/
def six {γ : Use → Type} (a : γ (.low, false)) (b : γ (.kept, false)) (c : γ (.fresh, false)) (d : γ (.low, true))
    (e : γ (.kept, true)) (f : γ (.fresh, true)) : (u : Use) → γ u
  | (.low, false) => a | (.kept, false) => b | (.fresh, false) => c
  | (.low, true) => d | (.kept, true) => e | (.fresh, true) => f
theorem mean_eachUse (p : Use → Plain α) (g : (Use → α) → ℝ≥0∞) : mean (law (eachUse p)) g =
    mean (law (p (.low, false))) fun a => mean (law (p (.kept, false))) fun b => mean (law (p (.fresh, false))) fun c =>
    mean (law (p (.low, true))) fun d => mean (law (p (.kept, true))) fun e => mean (law (p (.fresh, true))) fun f =>
      g (six a b c d e f) := by
  simp only [eachUse, law_bind, law_pure, mean_bind, mean_pure]
  iterate 6 refine congrArg _ (funext fun _ => ?_)
  exact congrArg g (funext fun u => by rcases u with ⟨_ | _ | _, _ | _⟩ <;> rfl)
theorem mean_unif_six {γ : Use → Type} [∀ u, Fintype (γ u)] [∀ u, Nonempty (γ u)] (g : ((u : Use) → γ u) → ℝ≥0∞) :
    mean (unif ((u : Use) → γ u)) g =
    mean (unif (γ (.low, false))) fun a => mean (unif (γ (.kept, false))) fun b => mean (unif (γ (.fresh, false))) fun c =>
    mean (unif (γ (.low, true))) fun d => mean (unif (γ (.kept, true))) fun e => mean (unif (γ (.fresh, true))) fun f =>
      g (six a b c d e f) := by
  let e : γ (.low, false) × γ (.kept, false) × γ (.fresh, false) × γ (.low, true) × γ (.kept, true) × γ (.fresh, true) ≃
      ((u : Use) → γ u) :=
    ⟨fun x => six x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2, fun v => (v _, v _, v _, v _, v _, v _), fun _ => rfl,
      fun v => funext fun u => by rcases u with ⟨_ | _ | _, _ | _⟩ <;> rfl⟩
  rw [← mean_unif_congr e]
  simp only [mean_unif_prod]
  rfl
theorem mean_stocks [Fintype α] [Zero α] (n : Use → ℕ) (g : (Use → ℕ → α) → ℝ≥0∞) :
    (mean (unif ((u : Use) → Fin (n u) → α)) fun d => g fun u => spread 0 (d u)) =
    mean (many (n (.low, false)) (unif α) 0) fun a => mean (many (n (.kept, false)) (unif α) 0) fun b =>
    mean (many (n (.fresh, false)) (unif α) 0) fun c => mean (many (n (.low, true)) (unif α) 0) fun d =>
    mean (many (n (.kept, true)) (unif α) 0) fun e => mean (many (n (.fresh, true)) (unif α) 0) fun f =>
      g (six a b c d e f) := by
  simp only [mean_many_unif]
  rw [mean_unif_six]
  iterate 6 refine congrArg _ (funext fun _ => ?_)
  exact congrArg g (funext fun u => by rcases u with ⟨_ | _ | _, _ | _⟩ <;> rfl)
/-- The lines of all six stocks. The factor reads the factors of the lines alone. -/
theorem scaled_uses [Fintype α] [Zero α] (n : Use → ℕ) (c : Use → ℕ → ℝ≥0∞) :
    ∃ C, ∀ (K : Use → ℕ → Plain α) (E : Use → ℕ → α → Prop), (∀ u, ∀ l < n u, Scaled (unif α) (E u l) (c u l) (law (K u l))) →
      ∀ g : (Use → ℕ → α) → ℝ≥0∞, (mean (unif ((u : Use) → Fin (n u) → α)) fun d =>
        ind (∀ u, ∀ l < n u, E u l (spread 0 (d u) l)) * g fun u => spread 0 (d u)) =
        C * mean (law (eachUse fun u => eachLine (n u) (K u))) g := by
  let c' (u : Use) := ∏ l : Fin (n u), c u l
  refine ⟨c' (.low, false) * (c' (.kept, false) * (c' (.fresh, false) * (c' (.low, true) * (c' (.kept, true) *
    c' (.fresh, true))))), fun K E h g => ?_⟩
  have s (u : Use) := scaled_lines (h u)
  rw [mean_stocks n fun d => ind (∀ u, ∀ l < n u, E u l (d u l)) * g d, mean_eachUse]
  refine Eq.trans ?_
    ((s _).step fun _ => (s _).step fun _ => (s _).step fun _ => (s _).step fun _ => (s _).step fun _ => s _ _)
  simp only [forall_use, ind_and, mul_assoc]
  simp only [six, mean_mul]
end ExactSeeds.Proof.Batch
