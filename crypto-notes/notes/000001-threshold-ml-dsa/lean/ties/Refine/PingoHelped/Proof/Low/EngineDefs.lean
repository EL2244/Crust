import Refine.Pingo.Proof.Engine.Defs
import Refine.PingoHelped.Proof.Low.Rows
import Refine.PingoHelped.Statement.Engine
/-! # The numbers that the engine reads -/
noncomputable section
namespace Refine.PingoHelped.Eng
open Refine.Pingo Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open pingo.engine

structure Reads (d : params.Derived) (r : Coin.Row) : Prop where
  (active : d.row.active.val = r.active) (nE : d.row.chain.val = r.nE) (far : d.far.val = r.far)
  t : d.row.t.val = r.T ∨ d.row.t.val = r.active
def OnRow (d : params.Derived) (r : Coin.Row) : Prop := Reads d r ∧ r ∈ PingoHelped.rows
theorem OnRow.bounds {d r} (h : OnRow d r) : Bounds r := bounds_of h.2
theorem row_facts {d r} (h : OnRow d r) : r.f + 1 ≤ r.active ∧ r.active ≤ r.T ∧ 5 ≤ r.T ∧ r.T ≤ 17 ∧ r.N ≤ 25 :=
  have b := h.bounds; ⟨b.sizes.active.1, b.sizes.active.2, b.T.1, b.T.2.1, b.T.2.2.1⟩
/-- The turns that the engine counts. -/
def turnsOf (d : params.Derived) : ℕ := if d.row.active.val = d.row.t.val then 1 else d.row.t.val

variable {Γ : Family} {d : params.Derived}
theorem turns_le (h : OnRow d Γ.row) : 0 < turnsOf d ∧ turnsOf d ≤ Γ.row.T := by
  have := row_facts h; have := h.1.t; unfold turnsOf; split <;> omega
theorem turns_spec (d : params.Derived) : params.Row.turns d.row ⦃ n => n.val = turnsOf d ⦄ := by
  unfold params.Row.turns turnsOf
  simp only [UScalar.eq_equiv]
  split <;> simp
/-- There is one turn, or there are those of the family. -/
theorem turns_cases (h : OnRow d Γ.row) : turnsOf d = 1 ∨ turnsOf d = Γ.turns ∧ d.row.t.val = Γ.row.T := by
  have := h.1.t; have := h.1.active; unfold turnsOf Family.turns; split_ifs <;> omega
theorem seat_turn (h : OnRow d Γ.row) (j : Place Γ) (b : ℕ) (a : Slot Γ) :
    (Γ.seat j (b % turnsOf d) a).val = (b % turnsOf d + a.val) % Γ.row.T := by
  rcases turns_cases h with e | ⟨e, -⟩ <;> simp [Family.seat, e, Nat.mod_one]
theorem of_serves {turns} (h : Serves d Γ turns) : OnRow d Γ.row ∧ turnsOf d = turns := by
  obtain ⟨d', ⟨r, m⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨⟨⟨r.active, r.nE, r.far, .inl r.T⟩, m⟩, by unfold turnsOf Family.turns; rw [r.active, r.T]⟩
  · exact ⟨⟨⟨r.active, r.nE, r.far, .inr r.active⟩, m⟩, if_pos rfl⟩

/-- The parts of the key of a rig. -/
structure IsParts (p : Parts) (R : Rig Γ) : Prop where
  row : OnRow p.d Γ.row
  set : nats p.set.val = List.ofFn R.K.party
  place : p.place.val = R.K.j
  seeds : IsSeeds Γ.places p.seeds R.K.j (fun U => word (Seeds.group R.K.S U)) R.K.seed
  pairs : p.pairs.val.map (bytes ·.val) = List.ofFn R.K.pair

end Refine.PingoHelped.Eng
