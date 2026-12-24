import RobustTables.Statement.Coded.Sworn.Calls

/-! # Robust Frazil with accounts, signatures and pair keys, on finite data: replies

What the adversary gets back is finite data too. Each reply has a code that is written part by part, as in `Coded/Codes`. A verdict is one bit. The keys of the scheme for claims get their
codes from the profile. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Cost (Data Val)
open Cost.Data (code)
namespace Coded
open Firm
variable {p : Profile} {X : Firm p} [X.Letters]
set_option synthInstance.maxSize 2048

/-- A signature of ML-DSA-65. -/
scoped instance : Data Sig := ⟨fun s => code (s.ct, s.z, s.h)⟩
scoped instance : (x : Call p) → Data x.Reply := fun x => by cases x <;> infer_instance
scoped instance : (y : Item) → Data (Hidden y) := fun y => by cases y <;> infer_instance
scoped instance : (l : Label p) → Data (l.Msg X.R) := fun l => by cases l <;> infer_instance
/-- A message with its label. -/
scoped instance : Data (Message X.R) := ⟨fun m => .pair (code m.1) (code m.2)⟩
scoped instance : Data X.Claimed := ⟨fun c => code (c.η, c.keys, c.shares, c.μ)⟩
scoped instance : (z : Wire.Hash X.R) → Data z.Val := fun z => by cases z <;> infer_instance
scoped instance : (z : X.Early) → Data z.Val := fun z => by cases z <;> infer_instance
scoped instance : (z : X.Late) → Data z.Val := fun z => by cases z <;> infer_instance
scoped instance : (x : X.Step) → Data x.Reply := fun x => by cases x <;> infer_instance
scoped instance : (x : X.Move) → Data x.Reply := fun x => by cases x <;> infer_instance
namespace Sworn
variable {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
scoped instance : (z : More Y C) → Data z.Val := fun z => by cases z <;> infer_instance
scoped instance : (z : Label Y C) → Data z.Val := fun z => by cases z <;> infer_instance
scoped instance [Data Y.Γ.PK] [Data Y.Γ.SK] : (x : Deed Y C) → Data x.Reply := fun x => by cases x <;> infer_instance
end Sworn
end Coded
open Coded Coded.Sworn Firm

/-- **Replies, the input and the output of the adversary have one-to-one codes,** if the keys of the scheme for claims have them. -/
def CodedReplies : Prop := (∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C : Finset p.Party) [Data Y.Γ.PK] [Data Y.Γ.SK],
  OneToOne Y.Γ.PK → OneToOne Y.Γ.SK → ∀ x : Deed Y C, OneToOne x.Reply) ∧ OneToOne Out ∧ OneToOne KeyShown ∧ OneToOne (Bytes × Sig)

end RobustTables
