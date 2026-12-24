import MoulinUnaided.Proof.Box.AlgRingMul
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open scoped ENNReal
variable {α : Type} {n : ℕ}

theorem gram'_paired (c : Proof.Class) (s : Pair) (k : Fin 256) : gram' c.row s k = paired 1 16 s s k := by
  obtain ⟨h0, h⟩ : c.row.sc1 ≠ 0 ∧ c.row.sc2 = 4 * c.row.sc1 := by cases c <;> decide
  have e' : gram c.row s k = (c.row.sc1 : ℤ) ^ 2 * paired 1 16 s s k := by
    simp only [gram, paired, h]; push_cast; ring
  rw [gram', e', Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (Int.natCast_ne_zero.2 h0))]
theorem gram'_slots (c : Proof.Class) (s : Pair) (i : Fin 128) :
    nth (intt (slots 1 16 (modP s) (modP s))) i = (gram' c.row s (i.castLE (by decide)) : ℤ) := by
  have := pairs 1 16 s s
  push_cast at this
  rw [this, intt_ntt, nth, dif_pos (by omega), gram'_paired]
  rfl
theorem sides_eq (f : Fin 256 → ℤ) : sides f = ∑ i : Fin 127, f (i.succ.castLE (by decide)) := by
  refine (sum_bij (fun (i : Fin 127) _ => i.succ.castLE (by decide)) (fun i _ => ?_) (fun i _ j _ e => ?_) (fun k hk => ?_)
    fun _ _ => rfl).symm
  · exact mem_filter.2 ⟨mem_univ _, Nat.succ_pos _, i.2⟩
  · exact Fin.succ_injective _ (Fin.castLE_injective _ e)
  · have := (mem_filter.1 hk).2
    exact ⟨⟨k.val - 1, by omega⟩, mem_univ _, Fin.ext (by show k.val - 1 + 1 = _; omega)⟩
theorem caps_lt (c : Proof.Class) : c.row.cap0 < Moulin.P ∧ c.row.cap1 < Moulin.P := by cases c <;> decide
theorem bitVals_eq (p p' : Prop) [Decidable p] [Decidable p'] :
    (![if p then 1 else 0, if p' then 1 else 0] : Fin 2 → Fp) = bitVals (decide p, decide p') := by
  by_cases p <;> by_cases p' <;> simp [bitVals, *]

def quotientBits : (Fin (6 * 256) × Fin 20 → Bool) ≃ Proof.Quotient :=
  (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ =>
    (Equiv.piCongrRight fun _ => finTwoEquiv.symm).trans finFunctionFinEquiv)
theorem quotientBits_val (e : Fin (6 * 256) × Fin 20 → Bool) (c : Fin (6 * 256)) :
    ∑ j : Fin 20, (2 : Fp) ^ j.val • ((e (c, j)).toNat : Fp) = (quotientBits e c).val := by
  have one (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  rw [show (quotientBits e c).val = ∑ j : Fin 20, (finTwoEquiv.symm (e (c, j))).val * 2 ^ j.val from
    finFunctionFinEquiv_apply _]
  simp only [one, smul_eq_mul, mul_comm]
  push_cast
  rfl

theorem first_two (t : Fin n → Bool) : (∀ f : Fin n → α,
    ¬ 2 ≤ (List.ofFn fun i => if t i then some (f i) else none).reduceOption.length) ∨ ∃ i j, i ≠ j ∧ ∀ f : Fin n → α,
      ∃ l, (List.ofFn fun i => if t i then some (f i) else none).reduceOption = f i :: f j :: l := by
  have e (f : Fin n → α) : (List.ofFn fun i => if t i then some (f i) else none).reduceOption =
      ((List.finRange n).filter t).map f := by
    rw [List.ofFn_eq_map]
    induction List.finRange n with
    | nil => rfl
    | cons i l ih => cases hi : t i <;> simp [hi, ← ih]
  have nd := (List.nodup_finRange n).filter t
  simp only [e]
  generalize (List.finRange n).filter t = L at nd
  match L, nd with
  | [], _ => exact .inl fun _ => by simp
  | [_], _ => exact .inl fun _ => by simp
  | i :: j :: l, nd => exact .inr ⟨i, j, fun h => by simp [h] at nd, fun f => ⟨_, rfl⟩⟩
theorem two_pins {i j : Fin n} (hij : i ≠ j) (o o' : Fp) : ∃ C : ℝ≥0∞, ∀ (v v' : Fp) (H : ℝ≥0∞),
    ∑' x : Fin n → Fp, (if o = v + x i then if o' = v' + x j then H else 0 else 0) = C * H := by
  refine ⟨∑' x : Fin n → Fp, if o = x i then if o' = x j then 1 else 0 else 0, fun v v' H => ?_⟩
  rw [← ENNReal.tsum_mul_right]
  refine Eq.trans ?_ ((Equiv.addLeft (Pi.single i v + Pi.single j v')).tsum_eq _)
  simp only [Equiv.coe_addLeft, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
    add_zero, zero_add, ite_mul, one_mul, zero_mul]
end MoulinUnaided.Box
