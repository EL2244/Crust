import LowerBounds.Joint.Witness.Stock

/-! # The premises on two sides are met

* `convert_dom`: the conversion of shared bits is dominated with `D = 1` in the eyes of both parties, at every size, and
  `uncaught_of_dominated` turns this into the premises on boxes.
* `dealer_meets`: a helper deals shares of a bit, which both coalitions find uniform. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Witness

theorem dom_of_shifts {Ω T D : Type} {n : ℕ} [Fintype Ω] [Fintype D] [AddCommGroup D] {w : Ω → ℝ} (w0 : ∀ ω, 0 < w ω)
    (g : Ω → T) (β : Ω → D) (enc : D → Fin n → ℤ) (inj : Injective enc) (σ : D → Ω ≃ Ω)
    (hw : ∀ d ω, w (σ d ω) = w ω) (hg : ∀ d ω, g (σ d ω) = g ω) (hβ : ∀ d ω, β (σ d ω) = β ω + d) :
    Dominated w g (fun _ => True) (fun ω => enc (β ω)) 1 (Fintype.card D) := by
  classical
  intro E
  have c0 : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have e : ∀ d, pr w (fun ω => True ∧ enc (β ω) ∈ E (g ω)) = ∑ ω, w ω * (if enc (β ω + d) ∈ E (g ω) then 1 else 0) := by
    intro d
    unfold pr
    rw [← Equiv.sum_comp (σ d)]
    refine sum_congr rfl fun ω _ => ?_
    simp only [hw, hg, hβ, true_and]
    split_ifs <;> simp
  rw [one_mul, le_div_iff₀ c0]
  calc _ = ∑ d : D, ∑ ω, w ω * (if enc (β ω + d) ∈ E (g ω) then 1 else 0) := by
        rw [sum_congr rfl fun d _ => (e d).symm, sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ = ∑ ω, w ω * ∑ d : D, (if enc (β ω + d) ∈ E (g ω) then 1 else 0) := by
        rw [sum_comm]; simp only [mul_sum]
    _ ≤ _ := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (w0 ω).le
        rw [sum_boole]
        exact_mod_cast card_le_card_of_injOn (fun d => enc (β ω + d)) (fun d hd => (mem_filter.1 hd).2)
          fun d _ d' _ h => add_left_cancel (inj h)

/-- The conversion from XOR shares meets `Dominated` for both coalitions with `D = 1` and `V` the whole box. -/
theorem convert_dom {n b q : ℕ} [NeZero q] (h : Fin 2) :
    Dominated (convert n b q).wt ((convert n b q).others h) (fun _ => True)
      (fun z => number n b ((z.2 0).1 + (z.2 1).1)) 1 (Fintype.card (Fin n × Fin b → Fin 2)) := by
  have dd : ∀ d : Fin n × Fin b → Fin 2, d + d = 0 := fun d => funext fun j => (by decide : ∀ x : Fin 2, x + x = 0) _
  have w0 : ∀ z, 0 < (convert n b q).wt z := fun z => by
    simp only [Protocol.wt, convert, Inputs.wt, uniformInputs, one_mul]; positivity
  let s0 := fun (d : Fin n × Fin b → Fin 2) (z : Unit × (Fin 2 → (Fin n × Fin b → Fin 2) × (Fin n × Fin b → ZMod q))) =>
    (z.1, update z.2 0 ((z.2 0).1 + d, fun j => (z.2 0).2 j + ((((z.2 0).1 + d) j * (z.2 1).1 j).val : ZMod q) -
      (((z.2 0).1 j * (z.2 1).1 j).val : ZMod q)))
  let s1 := fun (d : Fin n × Fin b → Fin 2) (z : Unit × (Fin 2 → (Fin n × Fin b → Fin 2) × (Fin n × Fin b → ZMod q))) =>
    (z.1, update z.2 1 ((z.2 1).1 + d, (z.2 1).2))
  have i0 : ∀ d, Involutive (s0 d) := fun d z => by
    have e : (z.2 0).1 + d + d = (z.2 0).1 := by rw [add_assoc, dd, add_zero]
    simp only [s0, update_self, update_idem, update_of_ne (show (1 : Fin 2) ≠ 0 by decide), e]
    rw [show (fun j => _) = (z.2 0).2 from funext fun j => by ring, update_eq_self]
  have i1 : ∀ d, Involutive (s1 d) := fun d z => by simp [s1, add_assoc, dd]
  fin_cases h
  · refine dom_of_shifts w0 _ (fun z => (z.2 0).1 + (z.2 1).1) _ number_inj (fun d => (i0 d).toPerm)
      (fun d z => by simp [Protocol.wt, Inputs.wt, convert, uniformInputs]) (fun d z => ?_)
      fun d z => by simp [s0, add_right_comm]
    refine Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_)
    obtain rfl : i = 1 := by fin_cases i <;> simp_all
    simp [Protocol.others, Protocol.see, convert, (hist_cot _ _).2, s0, cot]
    intros; ring
  · refine dom_of_shifts w0 _ (fun z => (z.2 0).1 + (z.2 1).1) _ number_inj (fun d => (i1 d).toPerm)
      (fun d z => by simp [Protocol.wt, Inputs.wt, convert, uniformInputs]) (fun d z => ?_)
      fun d z => by simp [s1, add_assoc]
    refine Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_)
    obtain rfl : i = 0 := by fin_cases i <;> simp_all
    simp [Protocol.others, Protocol.see, convert, (hist_cot _ _).1, s1]

theorem uncaught_of_dominated {Ω T : Type} [Fintype Ω] {n : ℕ} {w : Ω → ℝ} (w0 : ∀ ω, 0 ≤ w ω) (w1 : ∑ ω, w ω = 1)
    {g : Ω → T} {pass : Ω → Prop} {z : Ω → Fin n → ℤ} {D V : ℝ} (D0 : 0 ≤ D) (V0 : 0 < V) (h : Dominated w g pass z D V)
    (N : ℕ) {v : ℝ} (v0 : 0 ≤ v) : Uncaught w g pass z N v (D * (N * v) / V) := fun E hE => by
  classical
  have := h fun t => (E t).biUnion fun b => Fintype.piFinset fun k => Icc (b.1 k) (b.2 k)
  simp only [mem_biUnion, Fintype.mem_piFinset, mem_Icc] at this
  refine this.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ D0) V0.le)
  rw [← one_mul (N * v), ← w1, sum_mul]
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((Nat.cast_le.2 card_biUnion_le).trans ?_) (w0 ω)
  rw [Nat.cast_sum]
  exact (sum_le_card_nsmul _ _ v (hE _).2).trans (by
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hE _).1) v0)

/-- Party 2 draws a bit `x` and a mask `r` modulo 3. It sends `r` to party 0 and `x - r` to party 1. -/
noncomputable def dealer : Protocol (Fin 3) (fun _ => ZMod 2 × ZMod 3) Unit (ZMod 3) Unit Unit where
  key _ := 1
  key_nonneg _ := zero_le_one
  key_sum := by simp
  coins := uniformInputs _ _
  f _ _ := 0
  steps _ := [.send 2 1 fun x _ => (x.1.val : ZMod 3) - x.2, .send 2 0 fun x _ => x.2]

/-- The premises of the claims on helpers hold at `q = 3`, `W = 1`, with one message between the helper and the second side, one
bit of entropy for each side, and domination with `D = 1`. -/
theorem dealer_meets : let Y : Unit × (Fin 3 → ZMod 2 × ZMod 3) → Fin 1 → ℤ := fun z _ => (z.2 2).1.val
    dealer.Plain ∧ dealer.SharedBy {0} {1} 3 1 Y ∧ sendsBetween ({1} \ {0}) ({0} ∪ {1})ᶜ (dealer.steps ()) = 1 ∧
    ∀ S ∈ [({0} : Finset (Fin 3)), {1}], condEnt dealer.wt (dealer.view S) Y = 1 ∧
      Dominated dealer.wt (dealer.view S) (fun _ => True) Y 1 2 := by
  intro Y
  refine ⟨fun _ _ => rfl, ⟨⟨fun t _ => ((t.2 ⟨0, by simp⟩).2.2.headD 0).val, fun t _ => ((t.2 ⟨1, by simp⟩).2.2.headD 0).val,
    fun z k => ?_⟩, fun k => ⟨0, fun z => ?_⟩⟩, by simp [dealer, sendsBetween], ?_⟩
  · have : ∀ a : ZMod 2 × ZMod 3, (a.1.val : ℤ) ≡ a.2.val + ((a.1.val : ZMod 3) - a.2).val [ZMOD 3] := by decide
    simpa [Y, Protocol.view, Protocol.see, dealer, histories] using this (z.2 2)
  · have : ∀ a : ZMod 2, (0 : ℤ) ≤ a.val ∧ (a.val : ℤ) ≤ 0 + 1 := by decide
    have := this (z.2 2).1
    simp only [Y]
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have w0 : ∀ z, 0 < dealer.wt z := fun z => by simp [Protocol.wt, dealer, Inputs.wt, uniformInputs]
  have inj : Injective fun (b : ZMod 2) (_ : Fin 1) => (b.val : ℤ) := fun a b e =>
    ZMod.val_injective 2 (Int.ofNat_inj.1 (congrFun e 0))
  have both : ∀ (S : Finset (Fin 3)) (m : ZMod 2 → ZMod 2 × ZMod 3 → ZMod 2 × ZMod 3), (∀ d a, m d (m d a) = a) →
      (∀ d a, (m d a).1 = a.1 + d) → (∀ d z, dealer.view S (z.1, update z.2 2 (m d (z.2 2))) = dealer.view S z) →
      condEnt dealer.wt (dealer.view S) Y = 1 ∧ Dominated dealer.wt (dealer.view S) (fun _ => True) Y 1 2 :=
    fun S m inv sh vw => by
      have i : ∀ d, Involutive fun z : Unit × (Fin 3 → ZMod 2 × ZMod 3) => (z.1, update z.2 2 (m d (z.2 2))) :=
        fun d z => by simp [inv]
      have wt : ∀ d z, dealer.wt (Involutive.toPerm _ (i d) z) = dealer.wt z := fun d z => by
        simp [Protocol.wt, Inputs.wt, dealer, uniformInputs]
      have e := condEnt_of_shifts w0 Protocol.wt_sum _ (fun z => (z.2 2).1) _ inj (fun d => (i d).toPerm) wt vw
        (fun d z => by simp [sh])
      have f := dom_of_shifts w0 _ (fun z => (z.2 2).1) _ inj (fun d => (i d).toPerm) wt vw (fun d z => by simp [sh])
      rw [ZMod.card] at e f
      exact ⟨e.trans (by simp), by exact_mod_cast f⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨both _ (fun d a => (a.1 + d, a.2)) (by decide) (fun _ _ => rfl) fun d z => ?_,
    both _ (fun d a => (a.1 + d, a.2 + (a.1 + d).val - a.1.val)) (by decide) (fun _ _ => rfl) fun d z => ?_⟩ <;>
    refine Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_) <;> obtain rfl := mem_singleton.1 hi <;>
    simp [Protocol.view, Protocol.see, dealer, histories]
  ring

end LowerBounds.Joint.Witness
