import LowerBounds.Joint.Main

/-! # The count of calls is met at the sizes of ML-DSA-65

Two parties hold `n b` bits each, whose sums modulo 2 are the bits of the nonce. One correlated transfer for each bit turns
these into shares modulo `q`. The nonce stays hidden in full from both parties, so the hypotheses of `ClaimStockCalls` hold
with no deficit and 25,600 calls, and its inequality is an equality. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Witness

/-- If moves that keep the weights and the view shift `β` by every amount, then `β` is uniform given the view. -/
theorem condEnt_of_shifts {Ω T V D : Type} [Fintype Ω] [Fintype D] [AddCommGroup D] {w : Ω → ℝ} (w0 : ∀ ω, 0 < w ω)
    (w1 : ∑ ω, w ω = 1) (g : Ω → T) (β : Ω → D) (enc : D → V) (inj : Injective enc) (σ : D → Ω ≃ Ω)
    (hw : ∀ d ω, w (σ d ω) = w ω) (hg : ∀ d ω, g (σ d ω) = g ω) (hβ : ∀ d ω, β (σ d ω) = β ω + d) :
    condEnt w g (fun ω => enc (β ω)) = Real.logb 2 (Fintype.card D) := by
  classical
  have key : ∀ ω, ∑ ω' ∈ univ.filter (fun ω' => g ω' = g ω), w ω' =
      Fintype.card D * ∑ ω' ∈ univ.filter (fun ω' => g ω' = g ω ∧ β ω' = β ω), w ω' := fun ω => by
    rw [← sum_fiberwise (g := fun ω' => β ω' - β ω), ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun d _ => (sum_equiv (σ d) (fun ω' => ?_) fun ω' _ => (hw d ω').symm).symm
    simp only [mem_filter, mem_univ, true_and, hg, hβ, sub_eq_iff_eq_add', add_left_inj]
  have c0 : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  unfold condEnt
  rw [← one_mul (Real.logb 2 _), ← w1, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun ω _ => ?_
  have p : 0 < ∑ ω' ∈ univ.filter (fun ω' => g ω' = g ω ∧ β ω' = β ω), w ω' :=
    sum_pos (fun ω' _ => w0 ω') ⟨ω, by simp⟩
  have e := key ω
  simp only [inj.eq_iff]
  rw [← mul_neg, ← Real.logb_inv]
  congr 2
  rw [inv_div, div_eq_iff (by convert p.ne')]
  convert e

variable (n b q : ℕ) [NeZero q]

/-- The correlated transfer: the sender gives a mask and a bit, and the receiver gets the product of the bits less the
mask. -/
def cot (a : ZMod q × Fin 2) (c : Fin 2) : ZMod q := ((a.2 * c).val : ZMod q) - a.1

/-- One transfer for each bit in the list. -/
def cotSteps (l : List (Fin n × Fin b)) :
    List (Step (Fin 2) (fun _ => (Fin n × Fin b → Fin 2) × (Fin n × Fin b → ZMod q)) (ZMod q) (ZMod q × Fin 2) (Fin 2)) :=
  l.map fun j => .call 0 1 (fun x _ => (x.2 j, x.1 j)) fun x _ => x.1 j

/-- Each party holds uniform bits and masks. -/
noncomputable def convert : Protocol (Fin 2) (fun _ => (Fin n × Fin b → Fin 2) × (Fin n × Fin b → ZMod q)) Unit (ZMod q)
    (ZMod q × Fin 2) (Fin 2) where
  key _ := 1
  key_nonneg _ := zero_le_one
  key_sum := by simp
  coins := uniformInputs _ _
  f := cot q
  steps _ := cotSteps n b q univ.toList

/-- The nonce with the given bits. -/
def number (β : Fin n × Fin b → Fin 2) (k : Fin n) : ℤ := (finFunctionFinEquiv fun t => β (k, t) : Fin (2 ^ b))

variable {n b q}

theorem hist_cot (ω : Fin 2 → (Fin n × Fin b → Fin 2) × (Fin n × Fin b → ZMod q)) : ∀ l : List (Fin n × Fin b),
    histories (cot q) (cotSteps n b q l) ω 0 = [] ∧
    histories (cot q) (cotSteps n b q l) ω 1 = l.map fun j => cot q ((ω 0).2 j, (ω 0).1 j) ((ω 1).1 j)
  | [] => ⟨rfl, rfl⟩
  | j :: l => by
    have := hist_cot ω l
    simp only [cotSteps] at this
    simp [cotSteps, histories, this]

omit [NeZero q] in
theorem calls_cot : ∀ l : List (Fin n × Fin b), callsWithin {0, 1} 0 (cotSteps n b q l) = l.length
  | [] => rfl
  | j :: l => by
    have := calls_cot l
    simp only [cotSteps] at this
    simp [cotSteps, callsWithin, this, add_comm]

theorem number_inj : Injective (number n b) := fun β β' e => funext fun ⟨k, t⟩ =>
  congrFun (finFunctionFinEquiv.injective (Fin.ext (Int.ofNat_inj.1 (congrFun e k)))) t

theorem convert_meets : Hides (convert n b q).f 2 2 ∧
    (convert n b q).ShortSum q (2 ^ b - 1) (fun z => number n b ((z.2 0).1 + (z.2 1).1)) ∧
    (convert n b q).calls {0, 1} 0 = n * b ∧
    ∀ h, condEnt (convert n b q).wt ((convert n b q).others h) (fun z => number n b ((z.2 0).1 + (z.2 1).1)) = n * b := by
  refine ⟨⟨two_pos, two_pos, fun c m => ?_, by simp⟩, ⟨⟨fun i v k => ∑ t : Fin b, 2 ^ t.1 * ((v.2.1.1 (k, t)).val - 2 *
    (if i = 0 then v.2.1.2 (k, t) else v.2.2.getD ((univ : Finset (Fin n × Fin b)).toList.idxOf (k, t)) 0).val),
    fun z k => ?_⟩, fun k => ⟨0, fun z => ?_⟩⟩, by simp [Protocol.calls, convert, calls_cot], fun h => ?_⟩
  · refine (card_le_card_of_injOn (t := univ) (·.2) (by simp) fun a ha a' ha' e => Prod.ext ?_ e).trans (by simp)
    have := (mem_filter.1 ha).2.trans (mem_filter.1 ha').2.symm
    simp only [convert, cot, show a.2 = a'.2 from e] at this
    exact sub_right_injective this
  · rw [← ZMod.intCast_eq_intCast_iff]
    have look : ∀ j : Fin n × Fin b, (histories (cot q) (cotSteps n b q univ.toList) z.2 1).getD
        ((univ : Finset (Fin n × Fin b)).toList.idxOf j) 0 = cot q ((z.2 0).2 j, (z.2 0).1 j) ((z.2 1).1 j) := fun j => by
      rw [(hist_cot z.2 _).2, List.getD_eq_getElem _ _ (by
        rw [List.length_map]; exact List.idxOf_lt_length_of_mem (mem_toList.2 (mem_univ j)))]
      simp
    have bit : ∀ x c : Fin 2, ((x + c).val : ℤ) = x.val + c.val - 2 * (x * c).val := by decide
    simp only [number, finFunctionFinEquiv_apply, Fin.sum_univ_two, Protocol.see, convert, if_true, one_ne_zero,
      if_false, look, cot, ← sum_add_distrib]
    push_cast
    refine sum_congr rfl fun t _ => ?_
    have := congrArg (Int.cast : ℤ → ZMod q) (bit ((z.2 0).1 (k, t)) ((z.2 1).1 (k, t)))
    push_cast at this
    simp only [Pi.add_apply, this, ZMod.natCast_val, ZMod.cast_id', id_eq, ZMod.intCast_cast]; ring
  · have := (finFunctionFinEquiv fun t => ((z.2 0).1 + (z.2 1).1) (k, t) : Fin (2 ^ b)).2
    have l : 0 ≤ number n b ((z.2 0).1 + (z.2 1).1) k := Int.natCast_nonneg _
    have u : number n b ((z.2 0).1 + (z.2 1).1) k ≤ 2 ^ b - 1 := by
      unfold number; zify at this; omega
    exact ⟨Int.cast_nonneg l, by rw [zero_add]; exact Int.cast_le.2 u⟩
  have dd : ∀ d : Fin n × Fin b → Fin 2, d + d = 0 := fun d => funext fun j => (by decide : ∀ x : Fin 2, x + x = 0) _
  have w0 : ∀ z, 0 < (convert n b q).wt z := fun z => by
    simp only [Protocol.wt, convert, Inputs.wt, uniformInputs, one_mul]; positivity
  have lg : Real.logb 2 (Fintype.card (Fin n × Fin b → Fin 2)) = n * b := by simp [Real.logb_pow]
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
  rw [← lg]
  fin_cases h
  · refine condEnt_of_shifts w0 Protocol.wt_sum _ (fun z => (z.2 0).1 + (z.2 1).1) _ number_inj (fun d => (i0 d).toPerm)
      (fun d z => by simp [Protocol.wt, Inputs.wt, convert, uniformInputs]) (fun d z => ?_)
      fun d z => by simp [s0, add_right_comm]
    refine Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_)
    obtain rfl : i = 1 := by fin_cases i <;> simp_all
    simp [Protocol.others, Protocol.see, convert, (hist_cot _ _).2, s0, cot]
    intros; ring
  · refine condEnt_of_shifts w0 Protocol.wt_sum _ (fun z => (z.2 0).1 + (z.2 1).1) _ number_inj (fun d => (i1 d).toPerm)
      (fun d z => by simp [Protocol.wt, Inputs.wt, convert, uniformInputs]) (fun d z => ?_)
      fun d z => by simp [s1, add_assoc]
    refine Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_)
    obtain rfl : i = 0 := by fin_cases i <;> simp_all
    simp [Protocol.others, Protocol.see, convert, (hist_cot _ _).1, s1]

/-- With 25,600 calls and no deficit, the inequality of `ClaimStockCalls` is an equality. -/
theorem stock_equality : (2 : ℝ) ^ (-(0 : ℝ) / 1280) + 2 ^ (-(0 + (1280 * 20 : ℝ)) / 1280) = 1 + 1 / 2 ^ 20 := by
  rw [show -(0 + (1280 * 20 : ℝ)) / 1280 = -(20 : ℕ) by norm_num, Real.rpow_neg two_pos.le, Real.rpow_natCast]
  norm_num

end LowerBounds.Joint.Witness
