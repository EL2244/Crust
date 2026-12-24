import RobustTables.Proof.Coded.Keys
import RobustTables.Statement.Coded.Sworn.Replies

/-! # Replies have one-to-one codes -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Cost (Data Val Faithful code_inj)
open Cost.Data (code)
namespace Coded
open Firm
variable {p : Profile} {X : Firm p} [X.Letters]
set_option synthInstance.maxSize 2048

scoped instance : Faithful Sig := ⟨fun a b e => by cases a; cases b; cases code_inj (α := Bytes × Vec 5 Fq × Vec 6 Bool) e; rfl⟩
scoped instance (x : Call p) : Faithful x.Reply := by cases x <;> exact ⟨fun _ _ e => code_inj e⟩
scoped instance (y : Item) : Faithful (Hidden y) := by cases y <;> exact ⟨fun _ _ e => code_inj e⟩
scoped instance (l : Label p) : Faithful (l.Msg X.R) := by cases l <;> exact ⟨fun _ _ e => code_inj e⟩
scoped instance : Faithful (Message X.R) := ⟨fun ⟨l, m⟩ ⟨l', m'⟩ e => by
  have h := Val.pair.inj e
  cases code_inj (α := Label p) h.1
  cases code_inj h.2; rfl⟩
scoped instance : Faithful X.Claimed := ⟨fun a b e => by
  cases a; cases b
  have h := Val.pair.inj e
  cases code_inj h.1; cases code_inj h.2; rfl⟩
scoped instance (z : Wire.Hash X.R) : Faithful z.Val := by cases z <;> exact ⟨fun _ _ e => code_inj e⟩
scoped instance (z : X.Early) : Faithful z.Val := by cases z <;> exact ⟨fun _ _ e => code_inj e⟩
scoped instance (z : X.Late) : Faithful z.Val := by cases z <;> exact ⟨fun _ _ e => code_inj e⟩
scoped instance (x : X.Step) : Faithful x.Reply := by cases x <;> exact ⟨fun _ _ e => code_inj e⟩
scoped instance (x : X.Move) : Faithful x.Reply := by cases x <;> exact ⟨fun _ _ e => code_inj e⟩
namespace Sworn
variable {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
scoped instance (z : More Y C) : Faithful z.Val := by cases z <;> exact ⟨fun _ _ e => code_inj e⟩
scoped instance (z : Label Y C) : Faithful z.Val := by cases z <;> exact ⟨fun _ _ e => code_inj e⟩
scoped instance [Data Y.Γ.PK] [Data Y.Γ.SK] [Faithful Y.Γ.PK] [Faithful Y.Γ.SK] (x : Deed Y C) : Faithful x.Reply := by cases x <;> exact ⟨fun _ _ e => code_inj e⟩
end Sworn
end Coded
open Coded Coded.Sworn

theorem codedReplies : CodedReplies := ⟨fun _ _ _ _ _ _ _ _ h h' _ =>
  haveI : Faithful _ := ⟨h⟩; haveI : Faithful _ := ⟨h'⟩; Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj⟩

end RobustTables
