import Aggregate.Proof.QuantumBuilt
/-! # The named program on two small programs

The hash has two inputs and one-bit values, and the programs have one slot. -/
noncomputable section
namespace Aggregate.Quantum.Witness
open Classical Common Function Matrix _root_.Quantum
open _root_.Quantum.Extract (DB empty Thin)

abbrev Small (Q : Type) (A : Q → Type) := Program (Fin 2) (ZMod 2) Unit 1 Q A Unit
/-- The slot holds both inputs in equal superposition, with the output 0. -/
def both (z : (regs (Fin 2) (ZMod 2) Unit 1).Basis) : ℂ := if z.2.1 (0 : Fin 1) = 0 then 1 / (√2 : ℝ) else 0
/-- One query in superposition. -/
def single : Small Empty fun _ => Unit := .layer Finset.univ query (.ret ())
/-- One query, and then a layer that calls another oracle at the slot's input. -/
def mixed : Small (Fin 2) fun _ => ZMod 2 :=
  .layer Finset.univ query (.layer Finset.univ (fun c => .ask (.inl c) .ret) (.ret ()))
/-- The routine is one call of the other oracle. -/
abbrev direct : Prog (Fin 2) (fun _ => ZMod 2) (ZMod 2) → Prop := Once (fun _ => true) fun _ r => r
/-- A layer that queries the hash at the input 0, whatever the slot holds. -/
def stray : Small Empty fun _ => Unit := .layer Finset.univ (fun _ => query 0) (.ret ())
/-- The named program that returns the measured database. -/
abbrev shown {Q : Type} {A : Q → Type} (p : Small Q A) := named (fun _ _ D => D) p (fun _ => none) ∅

/-- After one query on both inputs, the database holds one entry, at either input and with either value, with chance 1/8
each, so the bound of `q + n` entries is met and no smaller bound holds. A layer of other calls is no plain query. It counts
as one slot in one layer, which the named program keeps and cannot do without. A layer that calls the hash in another way
than the plain query meets no counts. -/
def Builds : Prop :=
  (mass both = 1 ∧ Counts single 1 1 0 ∧
    (∀ c u, chance ((· = update (fun _ => none) c (some u)) <$> (shown single).shadow (empty both)) = 1 / 8) ∧
    Thin 1 (shown single) (empty both) ∧ ¬ Thin 0 (shown single) (empty both)) ∧
  (Spends direct mixed 1 1 0 1 1 ∧ (∀ q d n, ¬ Counts mixed q d n) ∧ (shown mixed).Caps (fun _ => false) direct 1 1 0 ∧
    ∀ o ok e h, ¬ (shown mixed).Caps o ok 0 e h) ∧
  ∀ ok q d n t e, ¬ Spends ok stray q d n t e

open _root_.Quantum.Extract (onDB part mk tab full)
theorem sum_small (g : (regs (Fin 2) (ZMod 2) Unit 1).Basis → ℝ) :
    ∑ z, g z = ∑ x : Fin 2, ∑ y : ZMod 2, g (fun _ => x, fun _ => y, ()) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun z => (z.1 (0 : Fin 1), z.2.1 (0 : Fin 1)), fun p => (fun _ => p.1, fun _ => p.2, ()),
    fun z => Prod.ext (funext fun i => congrArg z.1 (Subsingleton.elim (α := Fin 1) 0 i))
      (Prod.ext (funext fun i => congrArg z.2.1 (Subsingleton.elim (α := Fin 1) 0 i)) rfl), fun _ => rfl⟩ _ _ fun z =>
    congrArg g (Prod.ext (funext fun i => congrArg z.1 (Subsingleton.elim (α := Fin 1) i 0))
      (Prod.ext (funext fun i => congrArg z.2.1 (Subsingleton.elim (α := Fin 1) i 0)) rfl))
theorem sum_bit {M : Type} [AddCommMonoid M] (g : ZMod 2 → M) : ∑ v, g v = g 0 + g 1 := Fin.sum_univ_two g
theorem sum_pairs (g : (Fin 2 → ZMod 2) → ℂ) : ∑ H, g H = ∑ a, ∑ b, g ![a, b] := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (finTwoArrowEquiv (ZMod 2)).symm g).symm
theorem mass_both : mass both = 1 := by
  refine (sum_small _).trans ?_
  have : (1 : ZMod 2) ≠ 0 := by decide
  simp [both, sum_bit, this]
/-- The vector after the query. -/
def queried : (dbRegs (Fin 2) (ZMod 2) Unit 1).Basis → ℂ :=
  Extract.query (T := Unit) (R := fun _ : Empty => Unit) ∅ Finset.univ (fun c => .ask (.hash c) .ret) *ᵥ empty both
theorem queried_apply (x : Fin 2) (y : ZMod 2) (D : DB (Fin 2) (ZMod 2)) :
    queried (mk (S := regs (Fin 2) (ZMod 2) Unit 1) (fun _ => x, fun _ => y, ()) D) = ∑ a : ZMod 2, ∑ b : ZMod 2,
      Extract.swap (D 0) (some a) * Extract.swap (D 1) (some b) * ((1 / (√2 : ℝ) : ℂ) ^ 2 * if y - ![a, b] x = 0 then 1 / (√2 : ℝ) else 0) := by
  rw [queried, Extract.empty_eq, Extract.query_mulVec, Extract.turn_turn, Extract.adds_tab, Extract.onDB_mulVec]
  simp only [tab, Finset.mul_sum, Extract.db_mk, Extract.own_mk]
  rw [Finset.sum_comm, sum_pairs]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine (Finset.sum_eq_single (full ![a, b] : DB (Fin 2) (ZMod 2)) (fun D' _ h => ?_) (by simp)).trans ?_
  · exact (congrArg (_ * ·) (if_neg h)).trans (mul_zero _)
  refine (congrArg (_ * ·) (if_pos rfl)).trans ?_
  simp [Extract.turn, full, shift, both, Extract.hashed, ZMod.card]
  split_ifs <;> simp
theorem queried_one (x c : Fin 2) (y u : ZMod 2) :
    ‖queried (mk (S := regs (Fin 2) (ZMod 2) Unit 1) (fun _ => x, fun _ => y, ()) (update (fun _ => none) c (some u)))‖ ^ 2 =
      if x = c then 1 / 16 else 0 := by
  have s : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have n : ((√2 : ℝ) : ℂ) ≠ 0 := fun e => by simp [e] at s
  have key : queried (mk (S := regs (Fin 2) (ZMod 2) Unit 1) (fun _ => x, fun _ => y, ()) (update (fun _ => none) c (some u))) =
      if x = c then (if u = y then 1 / 4 else -1 / 4) else 0 := by
    have one : (1 : ZMod 2) ≠ 0 := by decide
    have four : ((√2 : ℝ) : ℂ) ^ 4 = 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, s]; norm_num
    rw [queried_apply]
    obtain rfl | rfl : y = 0 ∨ y = 1 := by revert y; decide
    all_goals obtain rfl | rfl : u = 0 ∨ u = 1 := by revert u; decide
    all_goals fin_cases x <;> fin_cases c <;> simp [sum_bit, Extract.swap, one, one.symm, sub_eq_zero, ZMod.card] <;>
      field_simp <;> norm_num [four, s]
  rw [key]
  split_ifs <;> norm_num
theorem mass_one (c : Fin 2) (u : ZMod 2) :
    mass (onDB (part (· = update (fun _ => none) c (some u))) *ᵥ queried) = 1 / 8 := by
  rw [Extract.mass_eq, Finset.sum_comm, Finset.sum_eq_single (update (fun _ => none) c (some u))
    (fun D _ hD => Finset.sum_eq_zero fun b _ => by simp [Extract.part_mulVec, hD]) (by simp)]
  refine (sum_small _).trans ?_
  simp only [Extract.part_mulVec, Extract.db_mk, if_true]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => queried_one x c y u).trans ?_
  fin_cases c <;> simp <;> norm_num
theorem ask_ne {Q Q' α : Type} {A : Q ⊕ Q' → Type} {x x' : Q ⊕ Q'} {k : A x → Prog _ A α} {k' : A x' → Prog _ A α} (h : x ≠ x') :
    Prog.ask x k ≠ .ask x' k' := fun e => h (by injection e)

theorem builds : Builds := by
  have c1 : Counts single 1 1 0 := ⟨⟨fun _ => rfl, trivial⟩, fun _ => trivial, by simp, le_rfl, trivial⟩
  have s1 : shown single = .act 0 (fun _ => Extract.query (T := Unit) (R := fun _ : Empty => Unit) ∅ Finset.univ
      fun c => .ask (.hash c) .ret) fun _ => Extract.measuring (fun D => onDB (part (· = D))) .ret := by
    rw [shown, single, named, if_pos rfl, named]
  have other : (fun c : Fin 2 => (.ask (.inl c) .ret : Prog (Fin 2 ⊕ Fin 2) (Two (fun _ => ZMod 2) fun _ => ZMod 2) (ZMod 2))) ≠
      query := fun e => ask_ne (by simp) (congrFun e 0)
  have s2 : Spends direct mixed 1 1 0 1 1 := by
    rw [mixed, Spends, if_pos rfl, Spends, if_neg other]
    exact ⟨by simp, le_rfl, fun x => ⟨⟨x, rfl, rfl⟩, le_rfl, fun _ => trivial⟩, by simp, le_rfl, trivial⟩
  refine ⟨⟨mass_both, c1, fun c u => ?_, thin_named_empty _ (spends_of_counts c1) _ _ _, fun h => ?_⟩,
    ⟨s2, fun q d n h => other (funext h.1.2.1), caps_named _ s2 _ _, fun o ok e h u => ?_⟩, fun ok q d n t e h => ?_⟩
  · have caps := caps_named (fun _ _ D => D) (spends_of_counts c1) (fun _ => none) ∅
    rw [show named (fun _ _ D => D) single (fun _ => none) ∅ = _ from s1] at caps
    have m0 : mass (empty (C := Fin 2) (Y := ZMod 2) both) = 1 := (Extract.mass_empty _).trans mass_both
    have m1 : mass queried = 1 := (Extract.mass_query _ _ _ _).trans m0
    have b0 := born_mass caps.1 (empty both) 0
    have b1 := born_mass (caps.2 0).1 queried
    rw [m0, ENNReal.ofReal_one, one_mul] at b0
    simp only [m1, ENNReal.ofReal_one, one_mul] at b1
    rw [s1, chance_eq, map_eq, wp_bind, Tree.shadow, wp_draw, tsum_fintype, Fin.sum_univ_one, b0]
    refine Eq.trans (congrArg ENNReal.toReal ?_) (ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8))
    rw [← mass_one c u, show mass (_ *ᵥ empty both) = 1 from m1, ENNReal.ofReal_one, one_mul]
    refine (tsum_fintype _).trans ((Finset.sum_congr rfl fun i _ => congrArg (· * _) (b1 i)).trans ?_)
    refine (Equiv.sum_comp _ fun D => ENNReal.ofReal (mass (onDB (part (· = D)) *ᵥ queried)) *
      ind (D = update (fun _ => none) c (some u))).trans ?_
    rw [Finset.sum_eq_single _ (fun D _ hD => by rw [ind_false hD, mul_zero]) (by simp), ind_true rfl, mul_one]
  · rw [s1] at h
    have w : Extract.Within 0 queried := (h.2 0).1
    have z := queried_one 0 0 0 0
    rw [not_not.1 (mt (w _) fun e => by
      simpa using Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 e)) (Finset.mem_univ 0))] at z
    norm_num at z
  · rw [shown, mixed, named, if_pos rfl, named, if_neg other] at u
    simpa using (u.2 0).2.1
  · have ne : (fun _ => query 0 : Fin 2 → Prog (Empty ⊕ Fin 2) (Two (fun _ => Unit) fun _ => ZMod 2) (ZMod 2)) ≠ query :=
      fun e => ask_ne (by simp) (congrFun e 1)
    rw [stray, Spends, if_neg ne] at h
    simpa using (h.1 0).2.1
end Aggregate.Quantum.Witness
