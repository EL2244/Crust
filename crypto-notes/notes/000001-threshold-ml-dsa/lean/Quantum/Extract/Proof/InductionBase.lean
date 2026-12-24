import Quantum.Extract.Proof.Plan
import Quantum.Extract.Proof.CellsBase
import Quantum.Textbook.Proof.Core
/-! # Projections on databases, norms and forms: facts that both inductions use -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract.Induct
open Classical Common Matrix Function Textbook Reset
open scoped ENNReal
variable {C T Q Y α β σ G B : Type} {R : Q → Type} {S : Regs}

theorem caps_unmark {c c' : Call C T Q → Bool} (e : ∀ x, c' x = false) {ok} {t : Player S C T Y R α} {q d n}
    (h : t.Caps c ok q d n) : t.Caps c' ok q d 0 := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨by simp [e], fun r => by simpa using ih r (h.2 r)⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | layer l f k ih => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2⟩
theorem caps_logged {c : Call C T Q → Bool} {ok} {t : Player S C T Y R α} {q d n} (h : t.Caps c ok q d n) (E H) :
    (logged t E H).Caps c ok q d n := by
  induction t generalizing q d n E H with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) _ _
  | ask x k ih => cases x <;> exact ⟨h.1, fun r => ih r (h.2 r) _ _⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i) _ _⟩
  | layer l f k ih => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 _ _⟩
theorem caps_skip {ok} {t : Player S C T Y R α} {q d} (h : t.Caps (fun _ => false) ok q d 0) :
    (skip t).Caps (fun _ => false) ok q d 0 := by
  induction t generalizing q d with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    cases x with
    | extract τ => exact ih none (h.2 none)
    | hash c => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | other x => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | layer l f k ih => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2⟩
theorem form_measuring [Fintype B] [Nonempty B] (op : B → Matrix S.Basis S.Basis ℂ) (k : B → Tree S Q R α)
    (h : (x : Q) → σ → PMF (R x × σ)) (val φ ψ s) :
    (measuring op k).form h val φ ψ s = ∑ b, (k b).form h val φ (op b *ᵥ ψ) s :=
  Equiv.sum_comp _ fun b => (k b).form h val φ (op b *ᵥ ψ) s
theorem measuring_keeps [Fintype B] [Nonempty B] {op : B → Matrix S.Basis S.Basis ℂ} {k : B → Tree S Q R α} {c ok q d n}
    (h : (measuring op k).Caps c ok q d n) (ψ) : ∑ b, mass (op b *ᵥ ψ) = mass ψ :=
  (Equiv.sum_comp _ fun b => mass (op b *ᵥ ψ)).symm.trans (sum_mass_op h.1 ψ)
/-- The value of a routine in a state of the host. -/
def value [Zero β] (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) (f : Prog Q R β) : β :=
  if e : ∃ v, lawWith h f s = .pure (v, s) then e.choose else 0
theorem chance_form {o : Q → Bool} {h : (x : Q) → σ → PMF (R x × σ)} (hs : Still o h) {t : Tree S Q R α} {c j q d n}
    (u : t.Caps c (Law.Plain o · j) q d n) {ψ} (one : mass ψ = 1) (s : σ) (E : α × σ → Prop) :
    chance h s E (t.shadow ψ) = (t.form h (value h) (ind E) ψ s).toReal := by
  rw [chance, pr_eq, ← mean_eq_form h (value h) (ind E) u (fun f s hf => ?_) one]
  · rfl
  · have e := lawWith_plain hs hf s
    rw [value, dif_pos e]; exact e.choose_spec
theorem share_le_sum {ι : Type} [Fintype Y] [Inhabited Y] (l : List ι) (P : ι → Y → Prop) {γ : ℝ}
    (h : ∀ i ∈ l, share (P i) ≤ γ) : share (fun y => ∃ i ∈ l, P i y) ≤ l.length * γ := by
  induction l with
  | nil => simp [share, pr]
  | cons a l ih =>
    have e : {y | ∃ i ∈ a :: l, P i y} = {y | P a y} ∪ {y | ∃ i ∈ l, P i y} := by ext y; simp
    have top (E : Y → Prop) : (unif Y).toOuterMeasure {y | E y} ≠ ⊤ := by rw [measure_eq]; exact avg_ne_top _ _
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top _, top _⟩)
      (MeasureTheory.measure_union_le (μ := (unif Y).toOuterMeasure) {y | P a y} {y | ∃ i ∈ l, P i y})
    rw [ENNReal.toReal_add (top _) (top _), ← e] at this
    have a1 := h a List.mem_cons_self
    have a2 := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    unfold share pr at *
    push_cast [List.length_cons]; linarith
theorem share_mono [Fintype Y] [Inhabited Y] {P P' : Y → Prop} (h : ∀ y, P y → P' y) : share P ≤ share P' :=
  ENNReal.toReal_mono (by rw [measure_eq]; exact avg_ne_top _ _) (MeasureTheory.measure_mono fun y => h y)

variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
/-- The part of a vector on the databases that meet P. -/
def pj (P : DB C Y → Prop) (φ : (regs S C Y).Basis → ℂ) : (regs S C Y).Basis → ℂ := onDB (part P) *ᵥ φ
theorem pj_apply (P : DB C Y → Prop) (φ : (regs S C Y).Basis → ℂ) (z) : pj P φ z = if P (db z) then φ z else 0 :=
  part_mulVec φ P z
theorem pj_onOwn (P : DB C Y → Prop) (M) (φ : (regs S C Y).Basis → ℂ) : pj P (onOwn M *ᵥ φ) = onOwn M *ᵥ pj P φ := by
  unfold pj; rw [mulVec_mulVec, mulVec_mulVec, onDB_onOwn]
theorem pj_shift (P : DB C Y → Prop) (l v) (φ : (regs S C Y).Basis → ℂ) :
    pj P (shift (S := regs S C Y) l v φ) = shift (S := regs S C Y) l v (pj P φ) := (shift_onDB _ φ l v).symm
theorem pj_sub (P : DB C Y → Prop) (φ ψ : (regs S C Y).Basis → ℂ) : pj P (φ - ψ) = pj P φ - pj P ψ := mulVec_sub _ _ _
theorem sum_mass_pj [Fintype G] (lab : DB C Y → G) (φ : (regs S C Y).Basis → ℂ) :
    ∑ g, mass (pj (lab · = g) φ) = mass φ := sum_mass_op (by convert find_keeps (S := S) lab) φ
theorem sum_mass_onOwn {m} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1)
    (φ : (regs S C Y).Basis → ℂ) : ∑ i, mass (onOwn (op i) *ᵥ φ) = mass φ :=
  sum_mass_op (by convert onOwn_keeps (C := C) (Y := Y) (A := op) (by convert h)) φ
theorem sum_mass_look (L c) (φ : (regs S C Y).Basis → ℂ) : ∑ v, mass (look L c v *ᵥ φ) = mass φ :=
  sum_mass_op (by convert look_keeps (S := S) (Y := Y) L c) φ
theorem simulated_form (stays : Stays) (mark : C → Y → T) {o : Q → Bool} {h : (x : Q) → σ → PMF (R x × σ)} (hs : Still o h)
    {t : Player S C T Y R α} {c j q d n} (u : t.Caps c (Slot o j) q d n) {ψ} (one : mass ψ = 1) (s : σ) (E : α × σ → Prop) :
    chance h s E (simulated mark t ψ) = ((compress mark t ∅).form h (value h) (ind E) (empty ψ) s).toReal :=
  have a := stays C T Q Y α R S mark t ψ o (fun _ => false) j q d 0 ∅
  chance_form hs (a.2 (caps_unmark (fun x => by cases x <;> rfl) u)) (a.1.trans one) s E
/-- Minkowski's inequality for a distance x and a norm y that split over outcomes. -/
theorem sum_sq_le {ι : Type} [Fintype ι] (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {r X Y' : ℝ} (hr : 0 ≤ r)
    (a : √(∑ i, x i) ≤ X) (b : ∑ i, y i = Y') : ∑ i, (√(x i) + r * √(y i)) ^ 2 ≤ (X + r * √Y') ^ 2 := by
  have m := sqrt_sum_add_sq_le Finset.univ (fun i => √(x i)) fun i => r * √(y i)
  simp only [mul_pow, Real.sq_sqrt (hx _), Real.sq_sqrt (hy _), ← Finset.mul_sum, b] at m
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr] at m
  rw [← Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (√(x i) + r * √(y i)))]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (m.trans (add_le_add_left a _)) 2
theorem form_layer (mark : C → Y → T) (l) (f : S.X → Code C T Y R S.V) (k : Player S C T Y R α) (L) (h : (x : Q) → σ → PMF (R x × σ))
    (val φ ψ s) : (compress mark (.layer l f k) L).form h val φ ψ s = (compress mark k L).form h val φ
      (shift (S := regs S C Y) l (fun x => val s (rest (f x))) (query L l f *ᵥ ψ)) s := by
  rw [compress, Tree.form, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Tree.form]
end Quantum.Extract.Induct
