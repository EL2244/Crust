import Glaze.Families.Statement

/-! # Plays on two stores -/

noncomputable section

namespace Glaze.Families.Witness

open Common Finset Glaze.Lasting
open scoped Classical ENNReal

/-- One party, two stores, one prover and one column of one bit. -/
abbrev Two : Size := ⟨1, 2, 1, 1, 1⟩
/-- The only party, prover and column. -/
abbrev o : Fin 1 := 0

/-- One point with a uniform bit. The value true is rare for the empty family, and false for the other. -/
def bit : Table Two Unit (fun _ : Empty => Unit) fun _ : Unit => Bool :=
  ⟨.pure (), fun _ => .pure (), fun _ => unif Bool, fun _ _ J _ _ => .ret (if J o = ∅ then {true} else {false})⟩

/-- The player records the bit and passes on the store `r`, toward the prover if the bit is false. -/
def finish (r : Fin 2) : Prog (Move Two Empty Unit) (Move.Reply Two Unit (fun _ => Unit) fun _ => Bool) Unit :=
  .ask (.look o ()) fun (y : Bool) => .ask (.pass o r (if y then ∅ else {o})) fun _ => .ret ()

/-- The player guesses the digit of the first store, and after a failure that of the second. -/
def twice : Prog (Move Two Empty Unit) (Move.Reply Two Unit (fun _ => Unit) fun _ => Bool) Unit :=
  .ask (.test ⟨((o, 0), o), fun _ => {(0 : Fin 2)}⟩) fun (v : Bool) => if v then finish 0 else
    .ask (.test ⟨((o, 1), o), fun _ => {(0 : Fin 2)}⟩) fun _ => finish 1

/-- The two digits. -/
def digits : (Two.Pair → Two.Row) ≃ Fin 2 × Fin 2 where
  toFun Δ := (Δ ((o, 0), o) 0, Δ ((o, 1), o) 0)
  invFun a := fun p _ => if p.1.2 = (0 : Fin 2) then a.1 else a.2
  left_inv := by intro Δ; funext ⟨⟨h, r⟩, j⟩ c; fin_cases h; fin_cases r <;> fin_cases j <;> fin_cases c <;> rfl
  right_inv := by intro a; rfl

theorem half_le (c : Prop) [Decidable c] :
    (unif Bool).toOuterMeasure (if c then {true} else {false}) ≤ .ofReal (1 / 2) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  split_ifs <;> simp

theorem twice_chance : bit.chance twice = 4⁻¹ * (1 + 1 + 1 + 2⁻¹) := by
  simp only [Table.chance, Table.chanceWith, bit, bind, Prog.bind, sample, lazy, PMF.pure_bind, PMF.bind_apply, tsum_fintype]
  rw [Fintype.sum_equiv digits _ fun a => (4⁻¹ : ℝ≥0∞) * if a.1 = 0 then 1 else if a.2 = 0 then 1 else 2⁻¹]
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  · intro Δ
    rw [show unif (Two.Pair → Two.Row) Δ = 4⁻¹ by simp]
    congr 1
    show _ = if Δ ((o, 0), o) 0 = (0 : Fin 2) then 1 else if Δ ((o, 1), o) 0 = (0 : Fin 2) then 1 else 2⁻¹
    by_cases h0 : Δ ((o, 0), o) 0 = (0 : Fin 2) <;> by_cases h1 : Δ ((o, 1), o) 0 = (0 : Fin 2) <;>
    simp [twice, finish, h0, h1, Prog.serve, host, call, Functor.map, Prog.bind, lazy, Search.others, List.anyM, bind, pure,
      start, step, State.known, tsum_fintype, filter_singleton, ENNReal.inv_two_add_inv_two]

/-- Control: the count of stores is needed. With one column of one bit, one record and the share `1/2`, a player on two stores
wins with chance `7/8`, over the bound `3/4` for one store. -/
theorem stores_needed : bit.Rare (1 / 2) ∧ bit.OneSet ∧ Law.Calls (Move.oracle Two) twice 0 ∧
    Law.Calls (Move.looks Two) twice 1 ∧ bit.chance twice = .ofReal (7 / 8) ∧
    Size.phi ⟨1, 1, 1, 1, 1⟩ * (1 / 2) = 3 / 4 := by
  refine ⟨fun _ _ J _ _ => ⟨trivial, half_le _⟩, fun _ _ _ => rfl, ⟨le_rfl, fun (v : Bool) => ?_⟩,
    ⟨Nat.zero_le _, fun (v : Bool) => ?_⟩, ?_, by norm_num [Size.phi, theta]⟩
  · cases v <;> simp [finish, Law.Calls]
  · cases v <;> simp [finish, Law.Calls]
  · rw [twice_chance, show (7 / 8 : ℝ) = 4⁻¹ * (1 + 1 + 1 + 2⁻¹) by norm_num, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num

/-- Control: rare sets of the empty family that read the store. With one party, two stores and no prover the factor is 1. A
player with one record picks the store after the value shows and wins for sure, at the share `1/2`. -/
theorem one_set_needed : let N : Size := ⟨1, 2, 0, 31, 11⟩
    ∃ (Γ : Table N Unit (fun _ : Empty => Unit) fun _ : Unit => Bool) (A : _), Γ.Rare (1 / 2) ∧
      Law.Calls (Move.oracle N) A 0 ∧ Law.Calls (Move.looks N) A 1 ∧ N.phi = 1 ∧ Γ.chance A = 1 := by
  intro N
  refine ⟨⟨.pure (), fun _ => .pure (), fun _ => unif Bool, fun _ r _ _ _ => .ret (if r = (0 : Fin 2) then {true} else {false})⟩,
    .ask (.look o ()) fun (y : Bool) => .ask (.pass o (if y then (0 : Fin 2) else (1 : Fin 2)) ∅) fun _ => .ret (),
    fun _ _ _ _ _ => ⟨trivial, half_le _⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, by simp [Size.phi, N], ?_⟩
  simp only [Table.chance, Table.chanceWith, bind, Prog.bind, sample, Prog.serve, host, call, Functor.map, lazy, pure]
  simp [Prog.bind, lazy, Search.others, Prog.serve, Functor.map, List.anyM, bind, pure, tsum_fintype, start,
    ENNReal.inv_two_add_inv_two]

end Glaze.Families.Witness

end
