import Quantum.Proof.WalkMoves
/-! # Moves: a shift by any map of the value, and a call that is not recorded

In the Fourier basis of the register a shift is a phase, one character a sector, so moves_phase serves. A classical
call that is not recorded writes the value into a fresh register, which is such a shift. -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Compressed
variable {C V B B' B'' : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] [Fintype B'] [Fintype B'']
variable {op : C → Prop} {r r' k : ℕ}

/-- The Fourier transform on the register A, in each sector s. -/
noncomputable def four (S A : Type) [Fintype A] [AddCommGroup A] : Matrix (S × AddChar A ℂ) (S × A) ℂ :=
  fun b z => if b.1 = z.1 then b.2 z.2 / (√(Fintype.card A) : ℝ) else 0

theorem four_iso {S A : Type} [Fintype S] [Fintype A] [AddCommGroup A] :
    (four S A).conjTranspose * four S A = 1 := by
  have hM : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hS : ((√(Fintype.card A) : ℝ) : ℂ) * (√(Fintype.card A) : ℝ) = Fintype.card A := by
    exact_mod_cast Real.mul_self_sqrt hM.le
  ext ⟨s, a⟩ ⟨s', a'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, four, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  rw [sum_eq_single s (fun _ _ h => by simp [h]) (by simp)]
  by_cases h : s = s'
  · subst h
    have e : ∀ η : AddChar A ℂ, star (η a / (√(Fintype.card A) : ℝ)) * (η a' / (√(Fintype.card A) : ℝ)) =
        η (-a + a') / Fintype.card A := by
      intro η
      rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm, hS, AddChar.map_add_eq_mul,
        AddChar.map_neg_eq_conj]
    simp only [if_true, e, ← sum_div, AddChar.sum_apply_eq_ite, neg_add_eq_zero, true_and]
    split_ifs <;> simp
  · simp [h]

/-- A shift of the register by g, read at the function h. -/
def shiftBy {S A : Type} [AddCommGroup A] (g : S → C → V → A) (Ψ : St (S × A) C V) : St (S × A) C V :=
  fun z h => Ψ (z.1, z.2 - ∑ c, g z.1 c (h c)) h

omit [Fintype V] [Nonempty V] in
theorem four_shift {S A : Type} [Fintype S] [Fintype A] [AddCommGroup A] (g : S → C → V → A) (Ψ : St (S × A) C V) :
    app (four S A) (shiftBy g Ψ) = phase (fun b c u => b.2 (g b.1 c u)) (app (four S A) Ψ) := by
  funext ⟨s, η⟩ h
  have e : ∀ Φ : S × A → ℂ, (four S A).mulVec Φ (s, η) = ∑ y, η y / (√(Fintype.card A) : ℝ) * Φ (s, y) := by
    intro Φ
    simp only [Matrix.mulVec, dotProduct, four, Fintype.sum_prod_type]
    rw [sum_eq_single s (fun _ _ h => by simp [Ne.symm h]) (by simp)]
    simp
  have p : ∏ c, η (g s c (h c)) = η (∑ c, g s c (h c)) := by
    induction (univ : Finset C) using Finset.induction_on with
    | empty => simp
    | insert c t hc ih => rw [prod_insert hc, sum_insert hc, AddChar.map_add_eq_mul, ih]
  simp only [app, phase, e, shiftBy, p, mul_sum]
  set σ := ∑ c, g s c (h c)
  refine Fintype.sum_equiv (Equiv.subRight σ) _ _ fun y => ?_
  have : η y = η σ * η (y - σ) := by rw [← AddChar.map_add_eq_mul]; simp
  simp only [Equiv.subRight_apply, this]
  ring

/-- In the sector s the register in A gains the sum of g s c (h c), for any maps g that vanish off k open cells. -/
theorem moves_shift {S A : Type} [Fintype S] [Fintype A] [AddCommGroup A] (g : S → C → V → A)
    (ho : ∀ s c, ¬ op c → ∀ u, g s c u = 0) (hk : ∀ s, (univ.filter fun c => ¬ ∀ u, g s c u = 0).card ≤ k) :
    Moves op 1 k fun (Ψ : St (S × A) C V) (z : S × A) h => Ψ (z.1, z.2 - ∑ c, g z.1 c (h c)) h := by
  have h1 : Moves op 0 k (app (four S A) : St (S × A) C V → St (S × AddChar A ℂ) C V) := moves_iso _ four_iso
  have h2 : Moves op 1 k (phase (fun (b : S × AddChar A ℂ) c u => b.2 (g b.1 c u)) : St _ C V → St _ C V) := by
    refine moves_phase _ (fun b c u => AddChar.norm_apply _ _) (fun b c hc u => ?_) (fun b => ?_)
    · rw [ho b.1 c hc u, AddChar.map_zero_eq_one]
    · refine (card_le_card fun c hc => ?_).trans (hk b.1)
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      exact fun h0 => hc fun u => by rw [h0 u, AddChar.map_zero_eq_one]
  have h3 := h1.comp h2
  have e : (phase (fun (b : S × AddChar A ℂ) c u => b.2 (g b.1 c u)) ∘ app (four S A) : St (S × A) C V → _) =
      app (four S A) ∘ shiftBy g := funext fun Ψ => (four_shift g Ψ).symm
  rw [e, zero_add] at h3
  exact Moves.undo (four S A) four_iso h3

/-- The indicator of a value, in a group of vectors over ZMod 2. -/
def mark (u : V) : V → ZMod 2 := Pi.single u 1

omit [Fintype V] [Nonempty V] in
theorem mark_inj : Function.Injective (mark : V → V → ZMod 2) := by
  intro u v h
  by_contra hne
  have := congrFun h u
  simp [mark, hne] at this

/-- The register starts at 0. -/
def fresh (B : Type) : Matrix (B × (V → ZMod 2)) B ℂ := fun z b => if z.1 = b ∧ z.2 = 0 then 1 else 0
/-- The value v is read from the register that holds mark v. -/
def back (B : Type) : Matrix (B × (V → ZMod 2)) (B × V) ℂ := fun z y => if z.1 = y.1 ∧ z.2 = mark y.2 then 1 else 0

omit [Nonempty V] in
theorem fresh_iso : (fresh (V := V) B).conjTranspose * fresh (V := V) B = 1 := by
  ext b b'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fresh, Fintype.sum_prod_type, Matrix.one_apply]
  rw [sum_eq_single b (fun _ _ h => by simp [h]) (by simp)]
  rw [sum_eq_single 0 (fun _ _ h => by simp [h]) (by simp)]
  by_cases h : b = b' <;> simp [h]

omit [Nonempty V] in
theorem back_iso : (back (V := V) B).conjTranspose * back (V := V) B = 1 := by
  ext ⟨b, v⟩ ⟨b', v'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, back, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  rw [sum_eq_single b (fun _ _ h => by simp [h]) (by simp)]
  rw [sum_eq_single (mark v) (fun _ _ h => by simp [h]) (by simp)]
  by_cases h : b = b' <;> by_cases h' : v = v' <;> simp [h, h', mark_inj.eq_iff]

/-- A classical call that is not recorded costs one layer of width 1. -/
theorem moves_peek (j : C) (hj : op j) : Moves op 1 1 (stack fun v => (cut j v : St B C V → St B C V)) := by
  let g : B → C → V → (V → ZMod 2) := fun _ c u => if c = j then mark u else 0
  have h1 : Moves op 0 1 (app (fresh B) : St B C V → St (B × (V → ZMod 2)) C V) := moves_iso _ fresh_iso
  have h2 : Moves op 1 1 (shiftBy g) := by
    refine moves_shift g (fun s c hc u => ?_) (fun s => ?_)
    · have : c ≠ j := fun e => hc (e ▸ hj)
      simp [g, this]
    · refine (card_le_card (t := {j}) fun c hc => ?_).trans (by simp)
      simp only [mem_filter, mem_univ, true_and] at hc
      by_contra hn
      exact hc fun u => by simp [g, show c ≠ j from fun e => hn (by simp [e])]
  have h3 := h1.comp h2
  have e : (shiftBy g ∘ app (fresh B) : St B C V → St (B × (V → ZMod 2)) C V) =
      app (back B) ∘ stack fun v => (cut j v : St B C V → St B C V) := by
    funext Ψ ⟨b, a⟩ h
    have hs : ∑ c, g b c (h c) = mark (h j) := by
      rw [sum_eq_single j (fun c _ hc => by simp [g, hc]) (by simp)]
      simp [g]
    simp only [Function.comp, shiftBy, hs, app, Matrix.mulVec, dotProduct, fresh, back, stack, cut, Fintype.sum_prod_type]
    rw [sum_eq_single b (fun _ _ h => by simp [Ne.symm h]) (by simp),
      sum_eq_single b (fun _ _ h => by simp [Ne.symm h]) (by simp),
      sum_eq_single (h j) (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
    by_cases ha : a = mark (h j) <;> simp [ha, sub_eq_zero]
  rw [e, zero_add] at h3
  exact Moves.undo (back B) back_iso h3
end Common.Walk
