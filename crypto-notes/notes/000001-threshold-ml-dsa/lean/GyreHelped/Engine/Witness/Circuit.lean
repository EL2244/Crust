import GyreHelped.Engine.Proof.Circuit.Live
/-! # A control for the circuit: the borrow's sign read the wrong way

A character test gives its bit by the sign `χ(g) χ(β₀)`, where `β₀` is the root of an opened square that each helper computes
itself. If no rule fixed `β₀` and the coordinator could name its sign, it could flip the bit. This file runs the circuit with
the borrow's sign flipped (`flipStep`): on every live lane the digit `E = R mod 16 - u - wrap + 16 B` then leaves `[0, 16)`
(`digit_out_of_range`), where the design's lies inside it (`digit_in_range`), and the witness tape shows both on every lane
(`control_seen`). -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace value)

attribute [local irreducible] size freshList keptList

/-- The control's rule after the character tests: the borrow test's sign is read the other way. -/
def flipStep : Fin 3 → Fq → Fq → Fq → Fq := fun j g β δ => if j = 2 then -charStep g β δ else charStep g β δ

theorem flipStep_zero : flipStep 0 = charStep := by funext g β δ; simp [flipStep]
theorem flipStep_one : flipStep 1 = charStep := by funext g β δ; simp [flipStep]
theorem flipStep_two (g β δ : Fq) : flipStep 2 g β δ = -charStep g β δ := by simp [flipStep]


section Upd
variable {κ : ℕ} {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin κ → Fq) →ₗ[Fq] S) (step : Fin 3 → Fq → Fq → Fq → Fq)
  (A : Mat) (τ : ℕ → S)
theorem sh2_upd (an : Ans κ) (X : NK → Fin κ → Fq) : sh2 pub τ { an with o13 := X } = sh2 pub τ an := by
  cases an; rfl
theorem sh3_upd (an : Ans κ) (X : NK → Fin κ → Fq) : sh3 pub τ { an with o13 := X } = sh3 pub τ an := by
  cases an; rfl
theorem sh4_upd (an : Ans κ) (X : NK → Fin κ → Fq) : sh4 pub τ { an with o13 := X } = sh4 pub τ an := by
  cases an; rfl
theorem sh5_upd (an : Ans κ) (X : NK → Fin κ → Fq) : sh5 pub τ { an with o13 := X } = sh5 pub τ an := by
  cases an; rfl
theorem sh6_upd (an : Ans κ) (X : NK → Fin κ → Fq) : sh6 pub A τ { an with o13 := X } = sh6 pub A τ an := by
  cases an; rfl
theorem sh7_upd (an : Ans κ) (X : NK → Fin κ → Fq) : sh7 pub τ { an with o13 := X } = sh7 pub τ an := by
  cases an; rfl
theorem sh8_upd (an : Ans κ) (X : NK → Fin κ → Fq) : sh8 pub τ { an with o13 := X } = sh8 pub τ an := by
  cases an; rfl
theorem sh9_upd (an : Ans κ) (X : NK → Fin κ → Fq) : sh9 pub step τ { an with o13 := X } = sh9 pub step τ an := by
  cases an; rfl
theorem sh10_upd (an : Ans κ) (X : NK → Fin κ → Fq) : sh10 pub step τ { an with o13 := X } = sh10 pub step τ an := by
  cases an; rfl
theorem sh11_upd (an : Ans κ) (X : NK → Fin κ → Fq) : sh11 pub step τ { an with o13 := X } = sh11 pub step τ an := by
  cases an; rfl
theorem sh12_upd (an : Ans κ) (X : NK → Fin κ → Fq) : sh12 pub step τ { an with o13 := X } = sh12 pub step τ an := by
  cases an; rfl
theorem sh13_upd (an : Ans κ) (X : NK → Fin κ → Fq) : sh13 pub step τ { an with o13 := X } = sh13 pub step τ an := by
  cases an; rfl

theorem dlt'_flip0 (an : Ans κ) (o : NK → Fin κ → Fq) (k : NK) : dlt' an flipStep 0 o k = dlt' an cs 0 o k := by
  funext s; simp only [dlt', flipStep_zero]
theorem dlt'_flip1 (an : Ans κ) (o : NK → Fin κ → Fq) (k : NK) : dlt' an flipStep 1 o k = dlt' an cs 1 o k := by
  funext s; simp only [dlt', flipStep_one]
theorem sh9_flip (an : Ans κ) : sh9 pub flipStep τ an = sh9 pub cs τ an := by
  funext k; simp only [sh9, form1, tb0, dlt'_flip0]
theorem sh10_flip (an : Ans κ) : sh10 pub flipStep τ an = sh10 pub cs τ an := by
  funext k; simp only [sh10, form1, tb0, dlt'_flip0]
theorem sh11_flip (an : Ans κ) : sh11 pub flipStep τ an = sh11 pub cs τ an := by
  funext k; simp only [sh11, form2, tb1, dlt'_flip1]
theorem sh12_flip (an : Ans κ) : sh12 pub flipStep τ an = sh12 pub cs τ an := by
  funext k; simp only [sh12, form2, tb1, dlt'_flip1]
end Upd

section Run
variable {κ : ℕ} (A : Mat) (τ : ℕ → Fin κ → Fq)

/-- The flipped run's answers: the design's, but for the kept digits of round 13. -/
def flipAns (an : Ans κ) : Ans κ := { an with o13 := ansOf (lS κ) (sh13 LinearMap.id flipStep τ an) }

theorem flip_clearAns : clearAns flipStep A τ = flipAns τ (clearAns cs A τ) := by
  have c := cons_clearAns cs A τ
  generalize clearAns cs A τ = an at c ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := c
  unfold flipAns
  refine clearAns_eq flipStep A τ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact c1
  · rw [sh2_upd]; exact c2
  · rw [sh3_upd]; exact c3
  · rw [sh4_upd]; exact c4
  · rw [sh5_upd]; exact c5
  · rw [sh6_upd]; exact c6
  · rw [sh7_upd]; exact c7
  · rw [sh8_upd]; exact c8
  · rw [sh9_upd, sh9_flip]; exact c9
  · rw [sh10_upd, sh10_flip]; exact c10
  · rw [sh11_upd, sh11_flip]; exact c11
  · rw [sh12_upd, sh12_flip]; exact c12
  · exact congrArg (ansOf (lS κ)) (sh13_upd LinearMap.id flipStep τ an _).symm
end Run

/-! ## The digit on a live lane -/

section Lane
variable {κ : ℕ} {A : Mat} {z : ℕ → Fq} {an : Ans κ} {s : Fin κ} {f : Fin (5 * 256) → Fin 1292}
  {g : Fin (6 * 256) → Fin 1550}

theorem eLin_upd (an : Ans κ) (X : NK → Fin κ → Fq) (step : Fin 3 → Fq → Fq → Fq → Fq) (k : NK) :
    eLin z { an with o13 := X } step k = eLin z an step k := by
  cases an; rfl

/-- With the borrow's sign flipped, the bit of test 2 is the verdict's complement. -/
theorem val_tbit_flip (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (k : NK) {o : NK → Fin κ → Fq}
    (ho : o k s = tvTest z f g A 2 k) (hb : fresh z (.bit (.test k 2)) ≠ 0) (hτ : fresh z (.test (k, 2)) ≠ 0)
    (w : Fin κ → Fq) :
    (bitLin (fresh z (.bit (.test k 2))) (dlt' an flipStep 2 o k) w).val s =
      w s - w s * (sqBit (tvForm z f g A 2 k) : Fq) := by
  have h := val_tbit (step := cs) h1 2 k ho rfl hb hτ w
  rw [val_bitLin] at h ⊢
  have e : dlt' an flipStep 2 o k s = -dlt' an cs 2 o k s := by simp only [dlt', flipStep_two]
  rw [e]
  have h2 : (2 : Fq)⁻¹ * 2 = 1 := inv_mul_cancel₀ Gyre.Circuit.two_ne
  linear_combination -h + w s * h2

/-- The flipped digit: `E + 16 - 32 B`. -/
theorem val_eLin_flip (hL : LaneOk A z an s f g) (k : NK) :
    (eLin z an flipStep k).val s = tvE z f g A k + 16 - 32 * (sqBit (tvForm z f g A 2 k) : Fq) := by
  simp only [eLin, tb1, tb2, dlt'_flip1, Lin.val_add, Lin.val_sub, val_tbit (step := cs) hL.h1 1 k (hL.h10 k) rfl (hL.hz _) (hL.hτ k 1),
    val_tbit_flip hL.h1 k (hL.h12 k) (hL.hz _) (hL.hτ k 2), val_rBit hL.h1 hL.hz hL.hR, val_bitL hL.h1 (hL.hz _),
    Lin.val_total, Pi.one_apply, Pi.ofNat_apply, Pi.pow_apply, one_mul, tvE, tvU]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- The design's digit on a live lane lies in `[0, 16)`. -/
theorem tvE_lt (hL : LaneOk A z an s f g) (k : NK) : (tvE z f g A k).val < 16 := by
  have hl := lane_eq A hL.nonZero hL.pickX hL.pickR
  have e : tvE z f g A k = (Draw.lane A (tvD z f g A) (Ahead.hIdx ρ0 Gyre.Circuit.ω (drawOf z) f)).e k := by rw [hl]
  rw [e]
  simp only [Draw.lane, digits]
  rw [ZMod.val_natCast_of_lt (lt_trans (ZMod.val_lt _) (by norm_num [q]))]
  exact ZMod.val_lt _

/-- The flipped digit on a live lane leaves `[0, 16)`. -/
theorem flip_ge (hL : LaneOk A z an s f g) (k : NK) :
    16 ≤ (tvE z f g A k + 16 - 32 * (sqBit (tvForm z f g A 2 k) : Fq)).val := by
  have ht := tvE_lt hL k
  set n := (tvE z f g A k).val
  have hn : tvE z f g A k = (n : Fq) := (ZMod.natCast_zmod_val _).symm
  rw [hn]
  have hq : q = 8380417 := by norm_num [q]
  have hs := sqBit_lt (tvForm z f g A 2 k)
  generalize sqBit (tvForm z f g A 2 k) = b at hs ⊢
  interval_cases b
  · rw [show ((n : Fq) + 16 - 32 * ((0 : ℕ) : Fq)) = ((n + 16 : ℕ) : Fq) by push_cast; ring,
      ZMod.val_natCast_of_lt (by omega)]
    omega
  · rw [show ((n : Fq) + 16 - 32 * ((1 : ℕ) : Fq)) = ((n + (q - 16) : ℕ) : Fq) by
        rw [Nat.cast_add, Nat.cast_sub (by norm_num [q]), ZMod.natCast_self]; push_cast; ring,
      ZMod.val_natCast_of_lt (by omega)]
    omega
end Lane

/-! ## The claims of the control -/

section Claims
variable {κ : ℕ} (A : Mat) (τ : ℕ → Fin κ → Fq)

theorem flip_run : (prepareBy LinearMap.id flipStep A τ).run.2 = outOf LinearMap.id flipStep τ (flipAns τ (clearAns cs A τ)) := by
  rw [run_prepareBy, flip_clearAns]

/-- **The twin.** On every live lane, the design's digits lie in `[0, 16)`. -/
theorem digit_in_range {s : Fin κ} (hv : ((prepare LinearMap.id A τ).run.2).void s = false) (k : NK) :
    (((prepare LinearMap.id A τ).run.2).e k s).val < 16 := by
  have hr : (prepare LinearMap.id A τ).run.2 = outOf LinearMap.id cs τ (clearAns cs A τ) := run_prepareBy _ A _
  rw [hr] at hv ⊢
  obtain ⟨f, g, hL⟩ := laneOk_of_live A τ s hv
  have e := congrArg (fun o => o.e k) (map_outOf (f := prj s) (laneHp s) cs (τ := τ) (τ' := fun j => τ j s) (laneHF τ s)
    (laneHM τ s) (clearAns cs A τ))
  simp only [Out.map, Function.comp_def] at e
  change prj s ((outOf LinearMap.id cs τ (clearAns cs A τ)).e k) = _ at e
  rw [show ((outOf LinearMap.id cs τ (clearAns cs A τ)).e k s) = prj s ((outOf LinearMap.id cs τ (clearAns cs A τ)).e k) from rfl,
    e, (outputs hL.h1 hL.h2 hL.h5 hL.h6 hL.h10 hL.h12 hL.h13 hL.hz hL.ht hL.hτ hL.hX hL.hR (fun _ => rfl)).2.2.1 k]
  exact tvE_lt hL k
end Claims

section Claims2
variable {κ : ℕ} (A : Mat) (τ : ℕ → Fin κ → Fq)

/-- **The control.** With the borrow test's sign flipped, on every lane that the design leaves live the digits leave
`[0, 16)`. -/
theorem digit_out_of_range {s : Fin κ} (hv : ((prepare LinearMap.id A τ).run.2).void s = false) (k : NK) :
    16 ≤ (((prepareBy LinearMap.id flipStep A τ).run.2).e k s).val := by
  have hr : (prepare LinearMap.id A τ).run.2 = outOf LinearMap.id cs τ (clearAns cs A τ) := run_prepareBy _ A _
  rw [hr] at hv
  obtain ⟨f, g, hL⟩ := laneOk_of_live A τ s hv
  rw [flip_run]
  set an := clearAns cs A τ
  have e := congrArg (fun o => o.e k) (map_outOf (f := prj s) (laneHp s) flipStep (τ := τ) (τ' := fun j => τ j s)
    (laneHF τ s) (laneHM τ s) (flipAns τ an))
  simp only [Out.map, Function.comp_def] at e
  rw [show ((outOf LinearMap.id flipStep τ (flipAns τ an)).e k s) =
    prj s ((outOf LinearMap.id flipStep τ (flipAns τ an)).e k) from rfl, e]
  have hval : (outOf (prj s) flipStep (fun j => τ j s) (flipAns τ an)).e k =
      tvE (fun j => τ j s) f g A k + 16 - 32 * (sqBit (tvForm (fun j => τ j s) f g A 2 k) : Fq) := by
    simp only [outOf]
    unfold flipAns
    rw [eLin_upd]
    refine sumVal_eq (val_eLin_flip hL k) fun hκ => ?_
    have hk : k ∈ lS κ := by simp [lS, hκ]
    show mask κ (fun j => τ j s) (.e k) + ansOf (lS κ) (sh13 LinearMap.id flipStep τ an) k s = _
    rw [ansOf_mem hk, ← value_map_prj, map_sh13 (laneHp s) flipStep (laneHF τ s) (laneHM τ s), sh13, value_keepShow,
      val_eLin_flip hL k]
    ring
  rw [hval]
  exact flip_ge hL k
end Claims2

/-- A lane of the witness tape is live. -/
theorem wTape_live {κ B b : ℕ} (A : Mat) (hb : b < B) (s : Fin κ) :
    (outOf LinearMap.id cs (blkT B (wTape κ B) b) (clearAns cs A (blkT B (wTape κ B) b))).void s = false := by
  set z := laneOf (blkT B (wTape κ B) b) s
  have hz : NonZero z := fun p => by rw [fresh_w hb]; exact wv_ne p
  have hm1 : (-1 : Fq) ≠ 1 := by decide
  have hbit (p : BitPlace) : bb z p = false := by
    rw [bb, fresh_w hb]
    show decide ((-1 : Fq) = Gyre.Circuit.root ((-1) * (-1))) = false
    rw [neg_mul_neg, mul_one, root_one, decide_eq_false_iff_not]
    exact hm1
  have hv0 : Ahead.value (fun _ : Fin 23 => false) < q := by simp [Ahead.value]
  have hvx : Ahead.vxOf ρ0 (drawOf z) = fun _ => true := by
    funext i
    show decide (Ahead.value (fun b => Ahead.bitOf ρ0 (drawOf z) (.xi i b)) < q) = true
    simp only [bitOf_eq hz, hbit]
    exact decide_eq_true hv0
  have hvr : Ahead.vrOf ρ0 (drawOf z) = fun _ => true := by
    funext k
    show decide (Ahead.value (fun b => Ahead.bitOf ρ0 (drawOf z) (.r k b)) < q) = true
    simp only [bitOf_eq hz, hbit]
    exact decide_eq_true hv0
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (pickFirst_all (c := 1292) (n := 5 * 256) (by norm_num))
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (pickFirst_all (c := 1550) (n := 6 * 256) (by norm_num))
  rw [← hvx] at hf
  rw [← hvr] at hg
  exact (laneOk_of_draw A (blkT B (wTape κ B) b) s hz hf hg).2

/-- **The control is seen.** On the witness tape every lane is live, so on every lane and coefficient the design's digit lies
in `[0, 16)` and the flipped one does not. -/
theorem control_seen (κ : ℕ) (A : Mat) : ∃ τ : ℕ → Fin κ → Fq, ∀ s k,
    (((prepare LinearMap.id A τ).run.2).e k s).val < 16 ∧ 16 ≤ (((prepareBy LinearMap.id flipStep A τ).run.2).e k s).val := by
  refine ⟨blkT 1 (wTape κ 1) 0, fun s k => ?_⟩
  have hv : ((prepare LinearMap.id A (blkT 1 (wTape κ 1) 0)).run.2).void s = false := by
    rw [show (prepare LinearMap.id A (blkT 1 (wTape κ 1) 0)).run.2 = _ from run_prepareBy _ A _]
    exact wTape_live A Nat.one_pos s
  exact ⟨digit_in_range A _ hv k, digit_out_of_range A _ hv k⟩
end GyreHelped.Engine.Circuit
