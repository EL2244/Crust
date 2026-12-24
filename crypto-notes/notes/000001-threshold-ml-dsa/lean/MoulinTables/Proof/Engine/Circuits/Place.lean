import MoulinTables.Statement.Engine.Gates
import MoulinTables.Proof.Coin.Tail
import MoulinCores.Proof.Engine.Counted.Tables
import MoulinCores.Proof.Circuits.Nonce

/-! # One place of a nonce from an alias table -/
noncomputable section
namespace MoulinTables.Run.Place
open Common Finset Classical
open MoulinCores (byMass)
open MoulinCores.Run MoulinCores.Run.Tables MoulinCores.Circuits
open scoped ENNReal
variable {n t a : ℕ}

theorem number_flip (c : Fin a → Bit) (s : Bit) :
    (number (fun i => c i + s) : ℤ) - (2 ^ a - 1) * s.val = if s = 1 then -(number c : ℤ) else number c := by
  rcases bit_cases s with rfl | rfl
  · simp
  · have e : ∀ x : Bit, (((x + 1).val : ℕ) : ℤ) = 1 - x.val := by decide
    have g : (∑ i : Fin a, (2 : ℤ) ^ i.val) = 2 ^ a - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℤ) ^ i)]; simpa using geom_sum_mul (2 : ℤ) a
    simp only [number, if_true, ZMod.val_one, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, e, mul_sub, sum_sub_distrib, mul_one, g,
      Nat.cast_one]
    ring
/-- A sign and a magnitude give the value of a place. -/
theorem mean_signed (w : Fin (n + 1) → ℕ) (g : ℤ → ℝ≥0∞) : mean (Row.signed w) g =
    mean (byMass w) fun m => mean (unif Bit) fun s => g (if s = 1 then -(m.val : ℤ) else m.val) := by
  simp only [Row.signed, mean_bind', mean_pure']
  refine mean_congr _ fun m _ => Eq.symm ((mean_unif_congr signEquiv _).symm.trans (mean_congr _ fun b _ => ?_))
  cases b <;> rfl

/-- The drawn bits and the sign. -/
def placeBits (a t : ℕ) : (Option (Fin (a + t)) → Bit) ≃ Bit × Pick a t :=
  (Equiv.piOptionEquivProd (β := fun _ => Bit)).trans (.prodCongr (.refl _) (Fin.appendEquiv a t).symm)
def names (a t : ℕ) : Names (Option (Fin (a + t)) ⊕ (Big a ⊕ Fin t)) a t :=
  ⟨fun i => .inl (some (Fin.castAdd t i)), fun i => .inl (some (Fin.natAdd a i)), fun S => .inr (.inl S), fun i => .inr (.inr i)⟩
@[reducible] def gates (a : ℕ) (T : Table n t) : Circuit Unit (Option (Fin (a + t))) where
  Gate := Big a ⊕ Fin t
  layer | .inl S => #S.1 - 1 | .inr i => a + 1 + i
  depth := a + t
  form | .inl S => (names a t).prodForm S | .inr i => (names a t).carryForm T i
theorem layered (T : Table n t) : (gates a T).Layered
  | .inl S => by
    have := Big.le S
    exact ⟨show 1 ≤ #S.1 - 1 by omega, show #S.1 - 1 ≤ a + t by omega,
      Names.reads_prod (fun _ => trivial) fun S' h => show #S'.1 - 1 < #S.1 - 1 by have := S'.2; omega⟩
  | .inr i => ⟨show 1 ≤ a + 1 + i.val by omega, show a + 1 + i.val ≤ a + t by omega, Names.reads_carry (fun _ => trivial)
      (fun S => show #S.1 - 1 < a + 1 + i.val by have := Big.le S; omega) (fun _ => trivial) fun j h => show a + 1 + j.val < a + 1 + i.val by omega⟩
@[reducible] def place (a : ℕ) (T : Table n t) : PlaceCircuit a := ⟨a + t, gates a T, (names a t).chosenForm T (.var (.inl none))⟩
theorem place_out (T : Table n t) (b : Option (Fin (a + t)) → Bit) (i) :
    ((place a T).out i).value () ((gates a T).wires () b) = T.chosen (placeBits a t b).2 i + b none :=
  (Names.value_chosen (N := names a t) (x := (gates a T).wires () b) (fun S => Circuit.gate_value (layered T) () b (.inl S))
    (fun i => Circuit.gate_value (layered T) () b (.inr i)) _ i).trans (by rw [Lin.value_var]; rfl)

theorem draws (h : n + 1 = 2 ^ a) {w : Fin (n + 1) → ℕ} (T : Table n t) (hT : T.Draws w) : (place a T).Draws (Row.signed w) := by
  refine ⟨layered T, ext_mean fun g => ?_⟩
  have v (b) : (place a T).value b = if (placeBits a t b).1 = 1 then -((T.pick (placeBits a t b).2).val : ℤ) else (T.pick (placeBits a t b).2).val := by
    have e : (fun i => ((place a T).out i).value () ((place a T).gates.wires () b)) = fun i => T.chosen (placeBits a t b).2 i + b none :=
      funext (place_out T b)
    rw [PlaceCircuit.value, e, number_flip, T.number_chosen h]; rfl
  simp only [mean_map, v]
  refine (mean_unif_congr (placeBits a t) fun y => g (if y.1 = 1 then -((T.pick y.2).val : ℤ) else (T.pick y.2).val)).trans ?_
  rw [mean_unif_prod, mean_comm, mean_signed, ← hT, ← T.mean_pick h]
theorem counted (T : Table n t) (h : 2 ^ a ≤ 64) : (place a T).Counted (a + t) (2 ^ a - a - 1 + t) (a + t) := by
  have up {V : Type} {φ : Quad Unit V} (s : φ.Small 1 (2 ^ a)) : φ.Small 64 64 :=
    ⟨s.1.trans (by norm_num), fun x hx => ⟨(s.2.1 x hx).1.trans h, (s.2.1 x hx).2.trans h⟩, s.2.2.trans h⟩
  refine ⟨le_rfl, ⟨?_, le_rfl, ?_⟩, fun i => up (Names.small_chosen (N := names a t) (Lin.len_var _).le i)⟩
  · refine (Fintype.card_congr (.refl (Big a ⊕ Fin t))).trans_le ?_
    simp only [Fintype.card_sum, card_big, Fintype.card_fin, le_refl]
  · rintro (S | i)
    exacts [up (Names.small_prod (N := names a t) S), up (Names.small_carry (N := names a t) i)]
theorem Counted.mono {w : ℕ} {c : PlaceCircuit w} {d g l d' g' l'} (h : c.Counted d g l) (h₁ : d ≤ d') (h₂ : g ≤ g') (h₃ : l ≤ l') :
    c.Counted d' g' l' := ⟨h.1.trans h₁, ⟨h.2.1.1.trans h₂, h.2.1.2.1.trans h₃, h.2.1.2.2⟩, h.2.2⟩

theorem wide_alias : ∃ c : PlaceCircuit 4, c.Draws (Row.signed Row.three.wideMasses) ∧ c.Counted 51 58 51 := by
  obtain ⟨T, hT⟩ := exists_table 15 47 _ ((totals .three).1.trans (by norm_num [Row.t₁]))
  exact ⟨place 4 T, draws rfl T hT, counted T (by norm_num)⟩
theorem narrow_alias : ∃ c : PlaceCircuit 5, c.Draws (Row.signed Row.three.narrowMasses) ∧ c.Counted 63 84 63 := by
  obtain ⟨T, hT⟩ := exists_table 31 58 _ ((totals .three).2.1.trans (by norm_num))
  exact ⟨place 5 T, draws rfl T hT, counted T (by norm_num)⟩

end MoulinTables.Run.Place
