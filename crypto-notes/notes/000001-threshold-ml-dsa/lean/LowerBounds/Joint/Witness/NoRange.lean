import LowerBounds.Joint.Witness.Stock

/-! # The premises of the bound with no range are met

The conversion of shared bits by one correlated transfer each always passes, in the box of side `2^b`, and its response is
dominated with `C = 1` in the eyes of both parties. Its calls hide `2^(n b)` values. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Witness

/-- If moves that keep the weights and the view shift `β` by every amount, a response that fixes `β` is dominated. -/
theorem dominated_of_shifts {Ω T G D : Type} [Fintype Ω] [Fintype D] [AddCommGroup D] {w : Ω → ℝ} (w0 : ∀ ω, 0 ≤ w ω)
    (g : Ω → T) (β : Ω → D) (enc : D → G) (inj : Injective enc) (σ : D → Ω ≃ Ω) (hw : ∀ d ω, w (σ d ω) = w ω)
    (hg : ∀ d ω, g (σ d ω) = g ω) (hβ : ∀ d ω, β (σ d ω) = β ω + d) :
    DominatedIn w g (fun _ => True) (fun ω => enc (β ω)) 1 (Fintype.card D) := fun E => by
  classical
  have e : ∀ d, pr w (fun ω => True ∧ enc (β ω) ∈ E (g ω)) = ∑ ω, w ω * if enc (β ω + d) ∈ E (g ω) then 1 else 0 :=
    fun d => by
      rw [pr, ← Equiv.sum_comp (σ d)]
      exact sum_congr rfl fun ω _ => by simp [hw, hg, hβ]
  rw [one_mul, le_div_iff₀ (by exact_mod_cast Fintype.card_pos), mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const,
    sum_congr rfl fun d _ => e d, sum_comm]
  refine sum_le_sum fun ω _ => ?_
  rw [← mul_sum, sum_boole]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card_of_injOn (fun d => enc (β ω + d))
    (fun d hd => (mem_filter.1 hd).2) fun d _ d' _ h => add_left_cancel (inj h))) (w0 ω)

variable {n b q : ℕ} [NeZero q]

omit [NeZero q] in
theorem charged_cot : ∀ l : List (Fin n × Fin b), charged {0, 1} (fun _ _ _ => false) 0 (cotSteps n b q l) = 0 ∧
    charged {0, 1} (fun _ _ _ => false) 1 (cotSteps n b q l) = (0, l.length)
  | [] => ⟨rfl, rfl⟩
  | j :: l => by
    have := charged_cot l
    simp only [cotSteps] at this
    simp [cotSteps, charged, this, add_comm]

theorem convert_dominated (hq : 2 ^ b ≤ q) : ∃ y : ∀ _ : Fin 2, _ → Fin n → ZMod q,
    let π := convert n b q
    let z := fun ω => ∑ l, y l (π.see ω l) + (0 : Fin n → ZMod q)
    charged {0, 1} (fun _ _ _ => false) 0 (π.steps ()) = 0 ∧
    2 ^ (charged {0, 1} (fun _ _ _ => false) 1 (π.steps ())).1 * 2 ^ (charged {0, 1} (fun _ _ _ => false) 1 (π.steps ())).2 =
      2 ^ (n * b) ∧
    (∀ ω, InBox 0 (2 ^ b) (z ω)) ∧ ∀ h, DominatedIn π.wt (π.others h) (fun _ => True) z 1 ((2 ^ b : ℕ) ^ n) := by
  obtain ⟨y, hy⟩ := (convert_meets (n := n) (b := b) (q := q)).2.1.1
  let enc : (Fin n × Fin b → Fin 2) → Fin n → ZMod q := fun β k => (finFunctionFinEquiv fun t => β (k, t) : Fin (2 ^ b)).1
  have val : ∀ β k, (enc β k).val = (finFunctionFinEquiv fun t => β (k, t) : Fin (2 ^ b)).1 := fun β k =>
    ZMod.val_cast_of_lt (lt_of_lt_of_le (Fin.is_lt _) hq)
  have inj : Injective enc := fun β β' e => funext fun ⟨k, t⟩ =>
    congrFun (finFunctionFinEquiv.injective (Fin.ext ((val β k).symm.trans (e ▸ val β' k)))) t
  have ez : (fun ω => ∑ l, (fun k => (y l ((convert n b q).see ω l) k : ZMod q)) + (0 : Fin n → ZMod q)) =
      fun ω => enc ((ω.2 0).1 + (ω.2 1).1) := funext fun ω => funext fun k => by
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (hy ω k)
    simp only [number, Int.cast_natCast, Int.cast_sum] at this
    rw [add_zero, Finset.sum_apply, ← this]
  refine ⟨fun l v k => y l v k, (charged_cot _).1, by simp [convert, (charged_cot _).2], fun ω k => ?_, fun h => ?_⟩
  · refine (congrArg (fun z : Fin n → ZMod q => (z k - 0).val) (congrFun ez ω)).trans_lt ?_
    simp only [sub_zero, val]; exact Fin.is_lt _
  have dd : ∀ d : Fin n × Fin b → Fin 2, d + d = 0 := fun d => funext fun j => (by decide : ∀ x : Fin 2, x + x = 0) _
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
  suffices D : DominatedIn (convert n b q).wt ((convert n b q).others h) (fun _ => True)
      (fun ω => enc ((ω.2 0).1 + (ω.2 1).1)) 1 (Fintype.card (Fin n × Fin b → Fin 2)) by
    rw [← ez, show (Fintype.card (Fin n × Fin b → Fin 2) : ℝ) = ((2 ^ b : ℕ) : ℝ) ^ n by simp [← pow_mul, mul_comm]] at D
    exact D
  clear ez hy
  fin_cases h
  · refine dominated_of_shifts (Protocol.wt_nonneg (π := convert n b q)) _ (fun z => (z.2 0).1 + (z.2 1).1) enc inj
      (fun d => (i0 d).toPerm)
      (fun d z => by simp [Protocol.wt, Inputs.wt, convert, uniformInputs]) (fun d z => ?_)
      fun d z => by simp [s0, add_right_comm]
    refine Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_)
    obtain rfl : i = 1 := by fin_cases i <;> simp_all
    simp [Protocol.others, Protocol.see, convert, (hist_cot _ _).2, s0, cot]
    intros; ring
  · refine dominated_of_shifts (Protocol.wt_nonneg (π := convert n b q)) _ (fun z => (z.2 0).1 + (z.2 1).1) enc inj
      (fun d => (i1 d).toPerm)
      (fun d z => by simp [Protocol.wt, Inputs.wt, convert, uniformInputs]) (fun d z => ?_)
      fun d z => by simp [s1, add_assoc]
    refine Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_)
    obtain rfl : i = 0 := by fin_cases i <;> simp_all
    simp [Protocol.others, Protocol.see, convert, (hist_cot _ _).1, s1]

end LowerBounds.Joint.Witness
