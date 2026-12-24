import Quantum.Witness.RangeTwo
import Common.Prog
import Common.Oracle
/-! # The witness and the controls for the rule SmallRange -/
noncomputable section
namespace Quantum.Range.Wit
open Classical Common Function
variable {Y Z : Type}

section Quantum
variable [Fintype Y] [AddCommGroup Y] [Fintype Z] [AddCommGroup Z]
/-- One layer on both points, and a measurement of the input in the Hadamard basis. -/
def both : Attacker Unit (Probe Bool) (fun _ => Y × Z) Bool :=
  ⟨regs (Y × Z), start, fun _ => .layer {0} (fun x => .ask (.ask x) .ret) (.act 1 op fun o => .ret (decide (o = 0)))⟩
theorem both_usual : (both (Y := Y) (Z := Z)).Usual (· matches .ask _) (fun _ r => r) 1 1 0 :=
  ⟨mass_start, fun _ => ⟨fun x => ⟨.ask x, rfl, rfl⟩, le_of_eq (Finset.card_singleton _), le_rfl, keeps, fun _ => trivial⟩⟩
/-- The order of the two calls. -/
def order : Bool ≃ Fin 2 := Fintype.equivFin Bool
def values (r r' : Y × Z) (x : Bool) : Y × Z := (Fin.cons r (Fin.cons r' Fin.elim0) : Fin 2 → Y × Z) (order x)
omit [Fintype Y] [AddCommGroup Y] [Fintype Z] [AddCommGroup Z] in
theorem values_eq (r r' : Y × Z) : values r r' false = values r r' true ↔ r = r' := by
  have h : order false ≠ order true := fun h => by simpa using order.injective h
  unfold values
  generalize order false = a, order true = b at h
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
theorem both_shadow : (both (Y := Y) (Z := Z)).shadow () = two (order.symm 0) (order.symm 1) fun r r' =>
    born (S := regs (Y × Z)) op (shift (S := regs (Y × Z)) {0} (values r r') start) := rfl
theorem both_chances : SmallRange.chance (fun _ : Bool => ()) (Z := fun _ => Z) false ((both (Y := Y) (Z := Z)).shadow ()) =
      1 / 2 + (1 - 1 / 2) / (Fintype.card Y * Fintype.card Z) ∧
    SmallRange.chance (fun _ : Bool => ()) (Z := fun _ => Z) true ((both (Y := Y) (Z := Z)).shadow ()) =
      1 / 2 + (1 - 1 / 2) / Fintype.card Y := by
  rw [both_shadow]
  refine two_gap (fun h => by simpa using order.symm.injective h) _ 1 (1 / 2) zero_le_one (by norm_num) fun r r' => ?_
  rw [born_plus]
  by_cases e : r = r'
  · rw [if_pos ((values_eq r r').2 e), if_pos e]
  · rw [if_neg fun h => e ((values_eq r r').1 h), if_neg e]
/-- Two classical calls. The output says whether the answers agree. -/
def looks : Attacker Unit (Probe Bool) (fun _ => Y × Z) Bool :=
  ⟨regs (Y × Z), start, fun _ => .ask (.ask false) fun r => .ask (.ask true) fun r' =>
    .draw (PMF.pure (if r = r' then (0 : Fin 2) else 1)) fun o => .ret (decide (o = 0))⟩
theorem looks_chances : SmallRange.chance (fun _ : Bool => ()) (Z := fun _ => Z) false ((looks (Y := Y) (Z := Z)).shadow ()) =
      0 + (1 - 0) / (Fintype.card Y * Fintype.card Z) ∧
    SmallRange.chance (fun _ : Bool => ()) (Z := fun _ => Z) true ((looks (Y := Y) (Z := Z)).shadow ()) =
      0 + (1 - 0) / Fintype.card Y :=
  two_gap (x := false) (x' := true) (by simp) (fun r r' => PMF.pure (if r = r' then (0 : Fin 2) else 1)) 1 0 zero_le_one
    le_rfl fun r r' => by split_ifs <;> simp
theorem looks_calls (c : Probe Bool → Bool) : Law.Calls c ((looks (Y := Y) (Z := Z)).shadow ()) 2 :=
  ⟨(Bool.toNat_le _).trans one_le_two, fun _ => ⟨by have := Bool.toNat_le (c (.ask true)); have := Bool.toNat_le (c (.ask false)); omega,
    fun _ _ _ => trivial⟩⟩
end Quantum

theorem cards : Fintype.card (ZMod 32) = 32 ∧ Fintype.card (ZMod 2) = 2 := ⟨ZMod.card _, ZMod.card _⟩
/-- A player with unequal chances fails the bound 0 under the relay through. -/
theorem fails {o : Probe Bool → Bool} {p : Prog (Probe Bool) (fun _ => Pair) Bool} {n : ℕ}
    (h : ∀ x, o x → ∃ y, x = .ask y) (own : Law.Calls (fun x => true && !o x) p n)
    (lt : SmallRange.chance (Y := ZMod 32) (Z := fun _ : Unit => ZMod 2) (fun _ : Bool => ()) false p <
      SmallRange.chance (Y := ZMod 32) (Z := fun _ : Unit => ZMod 2) (fun _ : Bool => ()) true p) :
    ¬ SmallRange.Resists o p 1 n 32 0 0 := fun r => by
  have := (r Bool Unit (ZMod 32) (fun _ => ZMod 2) (fun _ => ()) (through _) cards.1.ge
    (fits_through (fun x hx => by obtain ⟨y, rfl⟩ := h x hx; rfl) own)).1
  rw [run_through, Near, add_zero, add_zero] at this
  exact absurd (Real.sqrt_lt_sqrt ENNReal.toReal_nonneg lt) (not_lt.2 this)
theorem lives : Lives := by
  have c := both_chances (Y := ZMod 32) (Z := ZMod 2)
  rw [cards.1, cards.2] at c
  refine ⟨both, _, both_usual, ?_, ?_, fails (by rintro (_ | _) <;> simp) ?_ ?_⟩
  · unfold toyGap SmallRange.gap; rw [c.1, c.2]; norm_num
  · nlinarith [Real.pi_lt_d2, Real.pi_pos]
  · rw [both_shadow]; exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩⟩
  · rw [c.1, c.2]; norm_num
theorem needsCalls : NeedsCalls := by
  have c := looks_chances (Y := ZMod 32) (Z := ZMod 2)
  rw [cards.1, cards.2] at c
  refine ⟨looks, ⟨mass_start, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩⟩⟩,
    fails (by rintro (_ | _) <;> simp) ⟨le_rfl, fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩⟩ ?_⟩
  rw [c.1, c.2]; norm_num
theorem needsOwn : NeedsOwn := by
  have c := looks_chances (Y := ZMod 32) (Z := ZMod 2)
  rw [cards.1, cards.2] at c
  refine ⟨looks, ⟨mass_start, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩⟩⟩,
    fails nofun (looks_calls _) ?_⟩
  rw [c.1, c.2]; norm_num
theorem witnesses : Lives ∧ NeedsCalls ∧ NeedsOwn := ⟨lives, needsCalls, needsOwn⟩
end Quantum.Range.Wit
