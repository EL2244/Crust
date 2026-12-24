import RobustTables.Proof.Coded.KeysBase

/-! # Codes are one to one: oracles, moves, wires and cells -/
noncomputable section
namespace RobustTables
namespace Coded
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open Cost (Data Val Faithful code_inj)
open Cost.Data (code)
open RobustTools (Mask)
variable {p : Profile} {X : Firm p} [X.Letters]
set_option synthInstance.maxSize 2048

scoped instance : Faithful X.R.K := ⟨fun _ _ e => Letters.inj.1 (Val.num.inj e)⟩
scoped instance : Faithful X.R.L := ⟨fun _ _ e => Letters.inj.2.1 (Val.num.inj e)⟩
scoped instance : Faithful X.R.R₁ := ⟨fun _ _ e => Letters.inj.2.2.1 (Val.num.inj e)⟩
scoped instance : Faithful X.R.R₂ := ⟨fun _ _ e => Letters.inj.2.2.2.1 (Val.num.inj e)⟩
scoped instance : Faithful X.R.Slot := ⟨fun _ _ e => Letters.inj.2.2.2.2.1 (Val.num.inj e)⟩
scoped instance : Faithful X.F := ⟨fun _ _ e => Letters.inj.2.2.2.2.2 (Val.num.inj e)⟩
/-- Named points with no moves of centres. -/
theorem named_inj {m m' : Named X.R} (h : m.move₁ = 0 ∧ m.move₂ = 0) (h' : m'.move₁ = 0 ∧ m'.move₂ = 0) (e : code m = code m') : m = m' := by
  cases m; cases m'
  obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := h'
  have h := Val.pair.inj e
  cases code_inj h.1; cases code_inj h.2; rfl
scoped instance : Faithful (Wire.Hash X.R) := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
scoped instance : Faithful (Table X.R) := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
scoped instance : Faithful X.Early := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
scoped instance : Faithful X.Keyed := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
scoped instance : Faithful X.Dispute := ⟨fun a b e => by cases a; cases b; cases code_inj (α := View p × List MoulinCores.Chal × ℕ × (p.Party → X.Opens)) e; rfl⟩
scoped instance : Faithful X.Late := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
scoped instance : Faithful X.Fore := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
scoped instance : Faithful X.Aft := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
scoped instance : Faithful X.Sources := ⟨fun a b e => by cases a; cases b; cases code_inj (α := List Item × List X.Dispute) e; rfl⟩
theorem step_inj {a b : X.Step} (ha : Bare (.late a)) (hb : Bare (.late b)) (e : code a = code b) : a = b := by
  cases a <;> cases b <;> first
    | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done)
    | (cases code_inj (Val.pair.inj e).2; rfl)
    | (cases call_inj ha.2 (Val.pair.inj e).2; rw [ha.1, hb.1])
theorem move_inj {a b : X.Move} (ha : Bare a) (hb : Bare b) (e : code a = code b) : a = b := by
  cases a <;> cases b <;> first
    | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done)
    | (cases code_inj (Val.pair.inj e).2; rfl)
    | (cases step_inj ha hb (Val.pair.inj e).2; rfl)
    | (have h := Val.pair.inj (Val.pair.inj e).2; have h' := Val.pair.inj h.2
       cases code_inj h.1; cases named_inj ha hb h'.1; cases code_inj h'.2; rfl)
scoped instance : Faithful X.KeyWire := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
scoped instance : Faithful X.WideWire := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
scoped instance : Faithful (LaneWire p) := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
scoped instance : Faithful WordWire := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
scoped instance (c : Ring) : Faithful (X.WireOf c) := match c with | .key | .wide | .lane | .word => inferInstance
scoped instance : Faithful (Cell X) := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
variable {Y : X.Ledger} [Y.Letters]
scoped instance : Faithful Y.Λ := ⟨fun _ _ e => Ledger.Letters.inj.1 (Val.num.inj e)⟩
scoped instance : Faithful Y.Dg := ⟨fun _ _ e => Ledger.Letters.inj.2.1 (Val.num.inj e)⟩
scoped instance : Faithful Y.Sm := ⟨fun _ _ e => Ledger.Letters.inj.2.2.1 (Val.num.inj e)⟩
scoped instance : Faithful Y.Γ.Sig := ⟨fun _ _ e => Ledger.Letters.inj.2.2.2 (Val.num.inj e)⟩
scoped instance (c : Ring) : Faithful (Y.carrier c) := match c with | .key | .wide | .lane | .word => inferInstance
end Coded
open Coded
open Cost (Faithful)

theorem codedKeys : CodedKeys := fun _ _ _ =>
  ⟨Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj,
    fun _ _ => move_inj, fun _ => rank_inj, size_number⟩

end RobustTables
