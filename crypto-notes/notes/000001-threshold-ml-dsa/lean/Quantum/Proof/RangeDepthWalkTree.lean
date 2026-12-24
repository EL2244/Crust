import Quantum.Proof.RangeDepthWalkNode
import Common.Prog
/-! # The walk down a tree, and the statement Core -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep
namespace Walk
open Classical Common Matrix Finset
variable {C Y U A A' α : Type} [Fintype C] [Fintype Y] [Fintype U] [Fintype A] [Fintype A'] {S : Regs}

theorem real_smul {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (val) (E : α → Prop) (t : Tree S Q R α) (c : ℂ) (ψ) :
    t.real g val E (c • ψ) = ‖c‖ ^ 2 * t.real g val E ψ := by
  induction t generalizing ψ with
  | ret a => by_cases e : E a <;> simp [Tree.real, e, mass_smul]
  | draw p k ih => simp only [Tree.real, ih, ← tsum_mul_left]; exact tsum_congr fun b => by ring
  | ask x k ih => exact ih _ _
  | act m op k ih => simp only [Tree.real, mulVec_smul, ih, mul_sum]
  | layer l f k ih => simp only [Tree.real, shift_smul, ih]
theorem real_le {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (val) (E : α → Prop) {o ok} {t : Tree S Q R α} {q d n}
    (c : t.Caps o ok q d n) (ψ) : t.real g val E ψ ≤ mass ψ :=
  (ENNReal.ofReal_le_ofReal_iff (mass_nonneg ψ)).1 ((real_form g val E c ψ).2.trans_le
    (form_le_mass _ _ c (fun y => by split <;> simp) ψ ()))
/-- The chance of E, summed over tables. -/
def P (a : C → Y → A) (E : α → Prop) (t : Tree S C (fun _ => Y × U) α) (Ψ : Joint S.Basis C Y U A) : ℝ :=
  ∑ w, t.real (answers a w) (Range.eval (answers a w)) E fun b => Ψ b w
variable (a : C → Y → A) (E : α → Prop)
theorem P_mem {o ok} {t : Tree S C (fun _ => Y × U) α} {q d n} (c : t.Caps o ok q d n) (Ψ : Joint S.Basis C Y U A) :
    0 ≤ P a E t Ψ ∧ P a E t Ψ ≤ ∑ w, mass fun b => Ψ b w :=
  ⟨sum_nonneg fun _ _ => (real_form _ _ E c _).1, sum_le_sum fun _ _ => real_le _ _ E c _⟩
theorem P_draw {β : Type} (p : PMF β) (k : β → Tree S C (fun _ => Y × U) α) {o ok q d n}
    (c : ∀ b ∈ p.support, (k b).Caps o ok q d n) (Ψ : Joint S.Basis C Y U A) :
    P a E (.draw p k) Ψ = ∑' b, (p b).toReal * P a E (k b) Ψ := by
  simp only [P, Tree.real, mul_sum]
  exact (Summable.tsum_finsetSum fun w _ => summable_pmf p (c := mass fun b => Ψ b w)
    (x := fun b => (k b).real (answers a w) (Range.eval (answers a w)) E fun b => Ψ b w)
    (fun b hb => (real_form _ _ E (c b hb) _).1) fun b hb => real_le _ _ E (c b hb) _).symm
theorem P_act (m op) (k : Fin (m + 1) → Tree S C (fun _ => Y × U) α) (Ψ : Joint S.Basis C Y U A) :
    P a E (.act m op k) Ψ = ∑ o, P a E (k o) (actF a (fun _ => op o) Ψ) := by
  simp only [P, Tree.real]; rw [sum_comm]; rfl
/-- The test that the database holds r at x. -/
def test (x : C) (r : Y × U) (D : DB C (Y × U)) : Matrix S.Basis S.Basis ℂ := if D x = some r then 1 else 0
theorem P_ask (x : C) (k : Y × U → Tree S C (fun _ => Y × U) α) (Ψ : Joint S.Basis C Y U A) :
    P a E (.ask x k) Ψ = ∑ r, P a E (k r) (actF a (test x r) Ψ) := by
  simp only [P, Tree.real]; rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single (answers a w x)]
  · congr 1; funext b; simp [actF, test]
  · intro r _ hr
    have : (fun b => actF a (test x r) Ψ b w) = (0 : ℂ) • fun b => Ψ b w := by funext b; simp [actF, test, hr.symm]
    rw [this, real_smul]; simp
  · simp
theorem local_act {m : ℕ} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) :
    Local (C := C) (Y := Y) (U := U) (fun _ => ∅) fun o _ => op o :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ v => by
    simp only [len_sq]; exact (sum_mass_op h v).le⟩
theorem local_test (x : C) : Local (fun _ : S.Basis => {x}) (test (S := S) (Y := Y) (U := U) x) :=
  ⟨fun _ _ _ _ _ => rfl, fun r D D' b b' h => by unfold test; rw [h x (mem_singleton_self x)], fun D v => by
    cases h : D x with
    | none => simp [test, h, len_sq, sum_nonneg]
    | some r =>
      rw [sum_eq_single r]
      · simp [test, h]
      · intro r' _ hr; simp [test, h, hr.symm, len_sq]
      · simp⟩
variable (l : Finset (Fin S.K)) (pt : S.X → C) (enc : C → Y × U → S.V)
/-- A layer, read on a database, with 0 at an empty cell. -/
def move (D : DB C (Y × U)) : Matrix S.Basis S.Basis ℂ :=
  fun b b' => if b' = shiftPerm l (fun x => (D (pt x)).elim 0 (enc (pt x))) b then 1 else 0
theorem move_vec (D : DB C (Y × U)) (v : S.Basis → ℂ) :
    move l pt enc D *ᵥ v = shift l (fun x => (D (pt x)).elim 0 (enc (pt x))) v := by
  funext b; simp [move, mulVec, dotProduct, shift_eq]
theorem local_move : Local (fun b : S.Basis => l.image fun i => pt (b.1 i)) fun _ : Unit => move l pt enc :=
  ⟨fun _ D b b' h => by
    have : b' = shiftPerm l (fun x => (D (pt x)).elim 0 (enc (pt x))) b := by by_contra e; exact h (if_neg e)
    rw [this]; rfl,
  fun _ D D' b b' h => by
    have : shiftPerm l (fun x => (D (pt x)).elim 0 (enc (pt x))) b = shiftPerm l (fun x => (D' (pt x)).elim 0 (enc (pt x))) b := by
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      show (if i ∈ l then _ else _) = if i ∈ l then _ else _
      split
      · rename_i hi; dsimp only; rw [h _ (mem_image_of_mem _ hi)]
      · rfl
    unfold move; rw [this],
  fun D v => by
    rw [Fintype.sum_unique, move_vec, len_sq, len_sq]; exact (mass_shift l _ v).le⟩
theorem P_layer (f) (hf : ∀ x, f x = .ask (pt x) fun r => .ret (enc (pt x) r)) (k : Tree S C (fun _ => Y × U) α)
    (Ψ : Joint S.Basis C Y U A) : P a E (.layer l f k) Ψ = ∑ _o : Unit, P a E k (actF a (move l pt enc) Ψ) := by
  rw [Fintype.sum_unique]
  refine sum_congr rfl fun w _ => ?_
  rw [Tree.real]
  congr 1
  funext b
  rw [actF, move_vec]
  simp only [hf]; rfl

theorem walk [Nonempty Y] [Nonempty U] (hS : Step) (hR : RotBasic) (hI : IotaNorm) {a : C → Y → A} {a' : C → Y → A'}
    (ha : Addr a) (ha' : Addr a') (s : ℕ) (t : Tree S C (fun _ => Y × U) α) {q d N m : ℕ}
    (c : t.Caps (fun _ => true) (Once (fun _ => true) enc) q d N) (hs : m + q + N ≤ s) (Ψ Ψ' ω) (hω : Thin m ω) :
    √(P a E t Ψ) ≤ √(P a' E t Ψ') + dist a Ψ ω + dist a' Ψ' ω +
      2 * Real.pi * √(3 * s / Fintype.card Y) * (√(d * q) + N) * len ω := by
  have pos : 0 ≤ 2 * Real.pi * √(3 * s / Fintype.card Y) := by have := Real.pi_pos; positivity
  generalize hg : 2 * Real.pi * √(3 * s / Fintype.card Y) = g at pos ⊢
  induction t generalizing q d N m Ψ Ψ' ω with
  | ret x =>
    have h0 : 0 ≤ g * (√(d * q) + N) * len ω := by have := len_nonneg ω; positivity
    have d1 := dist_nonneg' a Ψ ω; have d2 := dist_nonneg' a' Ψ' ω
    by_cases e : E x
    · have l1 := (leaf hR hI ha Ψ hω).1; have l2 := (leaf hR hI ha' Ψ' hω).2
      rw [len_emb] at l1 l2
      simp only [P, Tree.real, if_pos e, mass]
      linarith
    · simp only [P, Tree.real, if_neg e, sum_const_zero, Real.sqrt_zero]; linarith
  | draw p k ih =>
    rw [P_draw a E p k c, P_draw a' E p k c, add_assoc, add_assoc]
    have d1 := dist_nonneg' a Ψ ω; have d2 := dist_nonneg' a' Ψ' ω; have := len_nonneg ω
    exact draws p _ _ (by positivity) (fun b hb => P_mem a E (c b hb) Ψ) (fun b hb => P_mem a' E (c b hb) Ψ')
      fun b hb => by linarith [ih b (c b hb) hs Ψ Ψ' ω hω]
  | ask x k ih =>
    have h1 : 1 ≤ N := c.1
    have := node hS ha ha' (local_test x) (k := 1) (m := m) (s := s) (fun _ => by simp) (by omega)
      (G := g * (√(d * q) + (N - 1 : ℕ))) (by positivity) (fun r => P a E (k r)) (fun r => P a' E (k r))
      (fun r Ψ => (P_mem a' E (c.2 r) Ψ).1) (fun r Ψ Ψ' ω h => ih r (c.2 r) (by simp only [Bool.toNat_true]; omega) Ψ Ψ' ω h) Ψ Ψ' ω hω
    rw [P_ask, P_ask]
    refine this.trans (le_of_eq ?_)
    rw [hg, Nat.cast_sub h1]; simp only [Nat.cast_one, Real.sqrt_one]; ring
  | act n op k ih =>
    have := node hS ha ha' (local_act c.1) (k := 0) (m := m) (s := s) (fun _ => by simp) (by omega)
      (G := g * (√(d * q) + N)) (by positivity) (fun r => P a E (k r)) (fun r => P a' E (k r))
      (fun r Ψ => (P_mem a' E (c.2 r) Ψ).1) (fun r Ψ Ψ' ω h => ih r (c.2 r) hs Ψ Ψ' ω h) Ψ Ψ' ω hω
    rw [P_act, P_act]
    simpa using this
  | layer l f k ih =>
    choose pt _ hf using c.1
    have hq := c.2.1
    have := node hS ha ha' (local_move l pt enc) (k := l.card) (m := m) (s := s) (fun _ => card_image_le) (by omega)
      (G := g * (√((d - 1 : ℕ) * (q - l.card : ℕ)) + N)) (by positivity) (fun _ => P a E k) (fun _ => P a' E k)
      (fun _ Ψ => (P_mem a' E c.2.2.2 Ψ).1) (fun _ Ψ Ψ' ω h => ih c.2.2.2 (by omega) Ψ Ψ' ω h) Ψ Ψ' ω hω
    rw [P_layer a E l pt enc f hf, P_layer a' E l pt enc f hf]
    refine this.trans ?_
    rw [hg]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roots hq c.2.2.1) pos) (len_nonneg ω)
    nlinarith
end Walk
end Quantum.Deep
