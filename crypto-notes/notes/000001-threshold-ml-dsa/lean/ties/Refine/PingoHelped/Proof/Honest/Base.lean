import Refine.PingoHelped.Statement.Honest
import Refine.PingoHelped.Proof.Desk.Base
import Refine.PingoHelped.Proof.Rules
import Refine.Pingo.Witness.Eats
import Pingo.Seeds.Main
/-! # Facts on a crew -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
variable {Γ : Family} (C : Crew Γ) (K : Signer Γ)

theorem Ho.facts (h : Γ.row ∈ rows) : Γ.row.f + 1 ≤ Γ.row.active ∧ Γ.row.active ≤ Γ.row.T ∧ 2 * Γ.row.f + 1 ≤ Γ.row.T ∧ Γ.row.T ≤ 17 ∧ Γ.row.N ≤ 25 :=
  (by decide : ∀ r ∈ rows, r.f + 1 ≤ r.active ∧ r.active ≤ r.T ∧ 2 * r.f + 1 ≤ r.T ∧ r.T ≤ 17 ∧ r.N ≤ 25) _ h
theorem Ho.seat_inj (h : Γ.row ∈ rows) (b : ℕ) : Function.Injective (K.seat b) := by
  intro a a' e
  have := Ho.facts h; have := a.2; have := a'.2
  have e : (K.turn b % Γ.turns + a.val) % Γ.row.T = (K.turn b % Γ.turns + a'.val) % Γ.row.T := congrArg Fin.val e
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ e) (by omega) (by omega))
theorem Ho.at_seat (p b a) : (C.at p).seat b a = C.K.seat b a := rfl
theorem Ho.at_party (p q) : (C.at p).party q = C.K.party q := rfl
theorem Ho.at_active (p b q) : (C.at p).Active b q ↔ C.K.Active b q := Iff.rfl
theorem Ho.slot_iff (h : Γ.row ∈ rows) (b : ℕ) (a : Slot Γ) : K.slot b = some a ↔ K.seat b a = K.j := by
  constructor
  · intro e; simpa using List.find?_some e
  · intro e
    obtain ⟨a', e'⟩ := Option.isSome_iff_exists.1 (show (K.slot b).isSome from List.find?_isSome.2 ⟨a, List.mem_finRange a, by simpa using e⟩)
    rw [e', Ho.seat_inj K h b ((by simpa using List.find?_some e' : K.seat b a' = K.j).trans e.symm)]
theorem Ho.slot_seat (h : Γ.row ∈ rows) (b a) : (C.at (C.K.seat b a)).slot b = some a := (Ho.slot_iff _ h b a).2 rfl
theorem Ho.slot_idle (b p) (h : ¬ C.K.Active b p) : (C.at p).slot b = none :=
  List.find?_eq_none.2 fun a _ e => h ⟨a, of_decide_eq_true e⟩
/-- Both ends of a pair read one stream. -/
theorem Ho.ofPair (l x p q) : (C.at p).ofPair l x q = (C.at q).ofPair l x p := by
  show seeded l (C.key _ _) (word {C.K.S p, C.K.S q}) x = seeded l (C.key _ _) (word {C.K.S q, C.K.S p}) x
  rw [C.symm, Finset.pair_comm]
theorem Ho.ofFn_get {β : Type} [Inhabited β] {n : ℕ} (f : Fin n → β) (i : Fin n) : (ofFn f)[i.val]! = f i := by
  rw [getElem!_pos _ _ (by simp)]; simp

end Refine.PingoHelped
