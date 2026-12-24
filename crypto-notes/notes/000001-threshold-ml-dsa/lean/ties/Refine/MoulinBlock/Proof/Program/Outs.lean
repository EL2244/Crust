import Refine.MoulinBlock.Proof.Program.Begin
import Refine.MoulinBlock.Proof.Program.Placed
/-! # What is kept, in the statement's terms -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
open _root_.MoulinBlock.Engine (Form Var)

variable {k : Kind} {h : Holder} {L : layout.Layout} {p p' : program.Program} {c d : ℕ} {V : View}
attribute [local irreducible] listed unlisted
theorem told_outs : told (V.outs (placing V.k)) = V.sh := Block.Joined.Names.opened_outs _ V
theorem kept_outs (x) : MoulinBlock.kept h (V.outs (placing V.k)) x = ev V.k (V.held x) (baseOf V.k h) := by
  rw [← share_form, MoulinBlock.kept, View.outs, map_listed, unlisted_listed]
  rfl
theorem rows_eq {n w : ℕ} {ρ : Fin n → RowId} (hw : ∀ r, w = (ρ r).size) {ρ' : ℕ → RowId} (vals)
    (e : ∀ r : Fin n, ρ' r = ρ r) (ne : ∀ r, ρ r ≠ .tag) :
    rowsAt V ⟨vals, baseOf V.k h⟩ n w ρ' = rowsOf h (V.outs (placing V.k)) w ρ hw := by
  have ix (r) (i : Fin w) : Fin.ofNat (ρ r).size i = i.cast (hw r) := Fin.ext (Nat.mod_eq_of_lt (hw r ▸ i.2))
  refine rows_ext (fun r => ?_) (fun r i => ?_) (fun r i => ?_) fun r i => ?_ <;>
    simp only [rowsAt, rowsOf, kept_outs, told_outs, View.held, if_neg (ne r), maskAt, ← ix]
  iterate 3 rw [e r]
  exact congrArg (fun y : RowId => coords.symm fun l => ev V.k (V.rowProd y l (.ofNat _ i)) (baseOf V.k h)) (e r)
theorem stores_as {n w : ℕ} {ρ : Fin n → RowId} {hw : ∀ r, w = (ρ r).size} {ρ' : ℕ → RowId} {vals x least}
    (a : Stores x least (rowsAt V ⟨vals, baseOf V.k h⟩ n w ρ')) (e : ∀ r : Fin n, ρ' r = ρ r)
    (ne : ∀ r, ρ r ≠ .tag) : Stores x least (rowsOf h (V.outs (placing V.k)) w ρ hw) := rows_eq hw vals e ne ▸ a
theorem loaded_as (hk : V.k = .block) {vals y} (a : LoadedAt V ⟨vals, baseOf V.k h⟩ h.least y) :
    LoadedAs h (V.outs (placing V.k)) y := by
  refine ⟨rows_eq (ρ := .key) (ρ' := fun r => .key (.ofNat _ r)) (fun _ => rfl) vals (fun r => by rw [ofNat_val]) (fun _ => nofun) ▸ a.1, a.2.below fun i => ?_⟩
  rw [ofNat_val, View.base]
  rcases spotAt i with b | l | b <;> simp only [kept_outs, View.held, reduceCtorEq, if_false] <;> rw [hk] <;> rfl
end Refine.MoulinBlock.Prog
