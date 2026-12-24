import Glaze.Samples.Witness.Claims
import Glaze.Samples.Witness.Digits

/-! # After a pass: a witness, controls, and the claims used in a play -/

noncomputable section

namespace Glaze.Samples.Witness

open Finset Polynomial
open Glaze.Lasting (chance chance_mono)
open scoped Classical

/-- The even digits. -/
def evens : Finset Digit := ladder 0 2 1024
theorem card_evens : evens.card = 1024 := card_ladder (by norm_num) fun i hi => by omega

theorem step_pass {Pair : Type} (σ : List Bool → Message Pair) (Δ : Pair → Column → Digit) (s : State Pair)
    (h1 : (σ s.verdicts).pair ∉ s.marked) (h2 : ∀ c, Δ (σ s.verdicts).pair c ∈ (σ s.verdicts).column c)
    (h3 : ∀ C ∈ (σ s.verdicts).claims, Δ (σ s.verdicts).pair ∈ C) :
    (step σ Δ s).verdicts.head? = some true ∧
    (step σ Δ s).G (σ s.verdicts).pair = (fun c => s.G (σ s.verdicts).pair c ∩ (σ s.verdicts).column c) ∧
    ((step σ Δ s).abort ↔ s.abort ∨ ∏ c, (s.G (σ s.verdicts).pair c ∩ (σ s.verdicts).column c).card ≤ 2 ^ 120 ∨
      ∃ C ∈ (σ s.verdicts).claims, (Fintype.piFinset (fun c => s.G (σ s.verdicts).pair c ∩ (σ s.verdicts).column c) ∩ C).card ≤ 2 ^ 120) := by
  rw [step, if_neg h1, if_pos ⟨h2, h3⟩]
  exact ⟨rfl, by simp only [Function.update_self], Iff.rfl⟩

/-- The message of the even digits passes with no abort and narrows `G`, with chance `2^-20` at least. -/
theorem half_passes : let plan : List Bool → Message (Fin 1 × Fin 1) := fun _ => ⟨(0, 0), fun _ => evens, []⟩
    1 / 2 ^ 20 ≤ chance fun Δ : Fin 1 × Fin 1 → Column → Digit =>
      (step plan Δ start).verdicts.head? = some true ∧ ¬ (step plan Δ start).abort ∧ (step plan Δ start).G (0, 0) = fun _ => evens := by
  intro plan
  refine le_trans (le_of_eq ?_) (chance_mono (E := fun Δ => ∀ c, Δ (0, 0) c ∈ evens) fun Δ h => ?_)
  · rw [chance_all, card_evens, Fintype.card_fin]; norm_num
  · obtain ⟨a, b, c⟩ := step_pass plan Δ start (Set.notMem_empty _) h (fun _ hC => absurd hC List.not_mem_nil)
    refine ⟨a, fun h' => ?_, b.trans (funext fun _ => univ_inter _)⟩
    rcases c.1 h' with h' | h' | ⟨_, hC, _⟩
    · exact h'
    · simp only [start, plan, univ_inter, prod_const, card_evens, card_univ, Fintype.card_fin] at h'
      norm_num at h'
    · exact absurd hC List.not_mem_nil

/-- Control: with no premise on the abort the count fails. -/
theorem needs_no_abort : ¬ ∀ (plan : List Bool → Message Unit) (Δ : Unit → Column → Digit),
    (step plan Δ start).verdicts.head? = some true → 2 ^ 120 < ∏ c, ((step plan Δ start).G (plan []).pair c).card := fun h => by
  let plan : List Bool → Message Unit := fun _ => ⟨(), fun _ => {0}, []⟩
  obtain ⟨a, b, -⟩ := step_pass plan (fun _ _ => 0) start (Set.notMem_empty _) (fun _ => mem_singleton_self _)
    (fun _ hC => absurd hC List.not_mem_nil)
  have := h plan (fun _ _ => 0) a
  rw [show (plan []).pair = (plan (start : State Unit).verdicts).pair from rfl, b] at this
  simp [start, plan] at this

/-- Control: with no premise on the verdict, `G` need not lie in the sets of the message. -/
theorem needs_pass : ¬ ∀ (plan : List Bool → Message Unit) (Δ : Unit → Column → Digit),
    ¬ (step plan Δ start).abort → ∀ c, (step plan Δ start).G (plan []).pair c ⊆ (plan []).column c := fun h => by
  let plan : List Bool → Message Unit := fun _ => ⟨(), fun _ => ∅, []⟩
  have e := step_of_fail plan (fun _ _ => 0) start (Set.notMem_empty _) fun h => absurd (h 0) (notMem_empty _)
  have := h plan (fun _ _ => 0) (by rw [e]; exact id) 0
  rw [e] at this
  exact notMem_empty _ (this (mem_univ (0 : Digit)))

/-- Control: at the zero weight a false polynomial claim on straight places passes with no abort, at all digits. -/
theorem false_poly_no_abort (Δ : Unit → Column → Digit) :
    let a : Fin 1 → Place P := fun _ => ⟨2, 0⟩
    let f : Fin 1 → MvPolynomial (Fin 1) (ZMod P) := fun _ => MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0
    ∃ U : Fin 2 → K, let C := checkPass 2 a f (fun _ => 0) (fun _ _ => 0) (fun _ _ => ⟨0, 0⟩) (fun _ _ _ => 0) (fun _ => univ) U
      let s' := step (fun _ => (⟨(), fun _ => univ, [C]⟩ : Message Unit)) Δ start
      s'.verdicts.head? = some true ∧ ¬ s'.abort ∧ (∀ v, (a v).Straight (fun _ => 0) (s'.G ()) 2) ∧
      MvPolynomial.eval (fun _ => 2) (f 0) ≠ 0 := by
  intro a f
  have hf : ∀ l, (f l).totalDegree ≤ 2 := fun _ => (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]))
    (by rw [MvPolynomial.totalDegree_X]; omega))
  obtain ⟨U, hU⟩ := check_true (a := a) hf (fun _ => 0) (θ := fun _ _ => 0) (a' := fun _ _ => ⟨0, 0⟩) (θ' := fun _ _ _ => 0)
    (G := fun _ => univ) (w := fun _ => 2) (fun _ => plain_straight _ _) (fun _ _ => ⟨0, plain_straight _ _⟩) (by simp)
  refine ⟨U, ?_⟩
  intro C s'
  have hC : C = Fintype.piFinset fun _ => univ := hU
  obtain ⟨x, -, z⟩ := step_pass (fun _ => (⟨(), fun _ => univ, [C]⟩ : Message Unit)) Δ start (Set.notMem_empty _)
    (fun _ => mem_univ _) (fun C' h => by rw [List.mem_singleton.1 h, hC]; simp only [Fintype.mem_piFinset, mem_univ, implies_true])
  refine ⟨x, fun h => ?_, fun _ => plain_straight _ _, ?_⟩
  · rcases z.1 h with h | h | ⟨C', h', h⟩
    · exact h
    · simp only [start, inter_self, prod_const, card_univ, Fintype.card_fin] at h
      norm_num at h
    · rw [List.mem_singleton.1 h', hC] at h
      simp only [start, inter_self, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin] at h
      norm_num at h
  · simp only [f, map_sub, map_pow, MvPolynomial.eval_X]
    decide

/-- The column test in a play whose plan reads the weights. -/
theorem join_column (p V n : ℕ) [Fact p.Prime] (h22 : 2 ^ 22 < p) (Pair : Type) (q : Pair)
    (a : Fin V ⊕ Fin n → Place p) (θ : Fin V ⊕ Fin n → Column → ℝ) (Δ : Pair → Column → Digit)
    (plan : (Fin n → Fin V → ZMod p) → List Bool → Message Pair) :
    chance (fun χ : Fin n → Fin V → ZMod p => ∃ (t : ℕ) (u : Fin n → ZMod p) (y : Column → Fin n → ZMod p),
      let s := (step (plan χ) Δ)^[t] start
      let m := plan χ s.verdicts
      let s' := step (plan χ) Δ s
      m.pair = q ∧ s'.verdicts.head? = some true ∧ ¬ s'.abort ∧
      (∀ c, ∀ δ ∈ m.column c, δ ∈ s.G q c → ∀ l, ∑ v, χ l v * (a (.inl v)).key (θ (.inl v) c) δ + (a (.inr l)).key (θ (.inr l) c) δ
          - dig δ * u l = y c l) ∧
      ¬ ∃ w : Fin V ⊕ Fin n → ZMod p,
          (∀ i, (a i).Straight (θ i) (s'.G q) (w i)) ∧ ∀ l, u l = ∑ v, χ l v * w (.inl v) + w (.inr l)) ≤
      2 ^ (19.4 : ℝ) / p ^ n := by
  refine (chance_mono ?_).trans (columnClaim p V n h22 a θ (Δ q))
  rintro χ ⟨t, u, y, rfl, h1, h2, h3, h4⟩
  obtain ⟨g1, -, g3⟩ := passedClaim.1 Pair (plan χ) Δ t
  obtain ⟨g4, g5, -⟩ := g3 h1 h2
  exact ⟨u, y, _, fun c => (g1 _ c).1, fun c δ hδ => h3 c δ (g4 c hδ) ((g1 _ c).2 hδ), g5, h4⟩

/-- A linear claim on straight places that passes in a play with no abort is true. -/
theorem join_linear (Pair : Type) (plan : List Bool → Message Pair) (Δ : Pair → Column → Digit)
    (t V : ℕ) (a : Fin V → Place Q) (θ : Fin V → Column → ℝ) (w γ : Fin V → ZMod Q) (ρ y : ZMod Q) :
    let s := (step plan Δ)^[t] start
    let m := plan s.verdicts
    let s' := step plan Δ s
    s'.verdicts.head? = some true → ¬ s'.abort → (∀ v, (a v).Straight (θ v) (s.G m.pair) (w v)) →
    linearPass a θ (s.G m.pair) γ ρ y ∈ m.claims → ∑ v, γ v * w v = ρ := by
  intro s m s' h1 h2 hs hC
  by_contra ne
  obtain ⟨-, -, g3⟩ := passedClaim.1 Pair plan Δ t
  have := ((g3 h1 h2).2.2 _ hC).trans_le ((card_le_card inter_subset_right).trans (linearClaim V a θ _ w γ ρ y hs ne))
  norm_num at this

theorem check_sub {V L : ℕ} (D : ℕ) (a : Fin V → Place P) (f : Fin L → MvPolynomial (Fin V) (ZMod P)) (χ : Fin L → K)
    (θ : Fin V → Column → ℝ) (a' : Fin (D - 1) → Fin 5 → Place P) (θ' : Fin (D - 1) → Fin 5 → Column → ℝ)
    (G : Column → Finset Digit) (U : Fin D → K) :
    Fintype.piFinset G ∩ checkPass D a f χ θ a' θ' (fun _ => univ) U ⊆ checkPass D a f χ θ a' θ' G U := by
  intro x hx
  rw [mem_inter, checkPass, mem_filter] at hx
  rw [checkPass, mem_filter]
  exact ⟨hx.1, hx.2.2⟩

/-- False polynomial claims of degree `D ≤ 32` on straight places pass in a play with no abort with chance `P^-5` at most. -/
theorem join_poly (Pair : Type) (Δ : Pair → Column → Digit) (V n D : ℕ) (hD : D ≤ 32)
    (a : Fin V → Place P) (f : Fin n → MvPolynomial (Fin V) (ZMod P)) (hf : ∀ l, (f l).totalDegree ≤ D)
    (plan : (Fin n → Fin 5 → ZMod P) → List Bool → Message Pair) :
    chance (fun χ : Fin n → Fin 5 → ZMod P => ∃ (t : ℕ) (θ : Fin V → Column → ℝ) (a' : Fin (D - 1) → Fin 5 → Place P)
      (θ' : Fin (D - 1) → Fin 5 → Column → ℝ) (U : Fin D → K) (w : Fin V → ZMod P),
      let s := (step (plan χ) Δ)^[t] start
      let m := plan χ s.verdicts
      let s' := step (plan χ) Δ s
      s'.verdicts.head? = some true ∧ ¬ s'.abort ∧ (∀ v, (a v).Straight (θ v) (s'.G m.pair) (w v)) ∧
      (∀ j i, ∃ μ, (a' j i).Straight (θ' j i) (s'.G m.pair) μ) ∧
      checkPass D a f (fun l => pack (χ l)) θ a' θ' (fun _ => univ) U ∈ m.claims ∧ ∃ l, MvPolynomial.eval w (f l) ≠ 0) ≤
      1 / P ^ 5 := by
  refine (chance_mono ?_).trans (polynomialClaim.2.2 V n D a f hf)
  rintro χ ⟨t, θ, a', θ', U, w, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨-, -, g3⟩ := passedClaim.1 Pair (plan χ) Δ t
  have g := (g3 h1 h2).2.2 _ h5
  have hD' : 32 * D < 2 ^ 120 := lt_of_le_of_lt (by omega : 32 * D ≤ 1024) (by norm_num)
  exact ⟨θ, a', θ', _, U, w, h3, h4, h6, hD'.trans (g.trans_le (card_le_card (check_sub D a f _ θ a' θ' _ U)))⟩

theorem chance_prod_le {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (E : A → B → Prop) (c : ℝ)
    (h : ∀ a, chance (E a) ≤ c) : chance (fun x : A × B => E x.1 x.2) ≤ c := by
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have h' : ∀ a, (∑ b, if E a b then (1 : ℝ) else 0) ≤ c * Fintype.card B := fun a => by
    have := (div_le_iff₀ hB).1 (h a)
    rw [card_filter] at this
    push_cast at this
    exact this
  rw [chance, Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (mul_pos hA hB), card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun a _ => h' a).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]; ring

theorem chance_swap {A B : Type} [Fintype A] [Fintype B] (E : A → B → Prop) :
    chance (fun x : A × B => E x.1 x.2) = chance (fun x : B × A => E x.2 x.1) :=
  (chance_equiv (Equiv.prodComm B A) fun x : A × B => E x.1 x.2).symm

/-- Digits and one draw of weights in one space: a column test of the pair `q` passes on places that are not straight, or on a
false `u`, with chance at most the sum of the two bounds. Places and numbers `θ` may read the digits, and the plan may read
the weights. -/
theorem joint_column (p V n v f : ℕ) [Fact p.Prime] (h22 : 2 ^ 22 < p)
    (q : Fin v × Fin f) (a : (Fin v × Fin f → Column → Digit) → Fin V ⊕ Fin n → Place p)
    (θ : (Fin v × Fin f → Column → Digit) → Fin V ⊕ Fin n → Column → ℝ)
    (plan : (Fin n → Fin V → ZMod p) → List Bool → Message (Fin v × Fin f)) :
    chance (fun x : (Fin v × Fin f → Column → Digit) × (Fin n → Fin V → ZMod p) =>
      ∃ (t : ℕ) (u : Fin n → ZMod p) (y : Column → Fin n → ZMod p),
      let s := (step (plan x.2) x.1)^[t] start
      let m := plan x.2 s.verdicts
      let s' := step (plan x.2) x.1 s
      m.pair = q ∧ s'.verdicts.head? = some true ∧
      (∀ c, ∀ δ ∈ m.column c, δ ∈ s.G q c → ∀ l, ∑ i, x.2 l i * (a x.1 (.inl i)).key (θ x.1 (.inl i) c) δ
          + (a x.1 (.inr l)).key (θ x.1 (.inr l) c) δ - dig δ * u l = y c l) ∧
      ¬ ∃ w : Fin V ⊕ Fin n → ZMod p,
          (∀ i, (a x.1 i).Straight (θ x.1 i) (s'.G q) (w i)) ∧ ∀ l, u l = ∑ i, x.2 l i * w (.inl i) + w (.inr l)) ≤
      v * f / 2 ^ 100 + 2 ^ (19.4 : ℝ) / p ^ n := by
  let A : (Fin v × Fin f → Column → Digit) → (Fin n → Fin V → ZMod p) → Prop := fun Δ χ => ∃ t, ((step (plan χ) Δ)^[t] start).abort
  have b1 : chance (fun x : _ × _ => A x.1 x.2) ≤ v * f / 2 ^ 100 :=
    (chance_swap A).trans_le (chance_prod_le (fun χ Δ => A Δ χ) _ fun χ => abortClaim v f (plan χ))
  have b2 := chance_prod_le _ _ fun Δ => join_column p V n h22 _ q (a Δ) (θ Δ) Δ plan
  refine le_trans ?_ (add_le_add b1 ((chance_mono (E := fun x => ¬ A x.1 x.2 ∧ _) fun x h => h.2).trans b2))
  rw [← chance_or fun x h h' => h'.1 h]
  refine chance_mono ?_
  rintro ⟨Δ, χ⟩ ⟨t, u, y, h1, h2, h3, h4⟩
  by_cases h : A Δ χ
  · exact .inl h
  · exact .inr ⟨h, t, u, y, h1, h2, fun h' => h ⟨t + 1, by rwa [Function.iterate_succ_apply']⟩, h3, h4⟩

end Glaze.Samples.Witness

end
