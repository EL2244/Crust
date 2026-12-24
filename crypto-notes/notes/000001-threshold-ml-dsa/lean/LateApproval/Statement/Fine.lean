import LateApproval.Statement.Engine
import LateApproval.Statement.Keys
import MoulinTables.Statement.FineKeys

/-! # Frazil after a late approval: the calls of the key-only forger, counted by signing moves

`ForgerCalls` and the counts in the terms of the bounds charge every move, also calls of `H₊` and looks at names, at which the forger calls no hash. On the engine that count is
about `2^137` at the caps of `EngineNumbers`. Here the forgers of the bounds are counted as in `MoulinTables/Statement/Fine`, by `h` calls of the hash and `s` *signing
moves*, which are Commit, List and the later steps. The counts are those of the base forgers. Approvals are free, and for one key so are moves that the gate refuses.
Requests that a party refuses count, so `s` has no cap but `m`: the count is under `2^128.001` at `h = 2^128` and `s ≤ 2^100`, about `2^130.4` at the `2^120` moves of `EngineNumbers`, and `2^137` or more if
`2^128` moves all sign. The work of the forgers beside these calls is not counted. -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset SeedEngine SeedEngine.Setting
open MoulinTables (Asks Setup KeyShown roundings feigning)

namespace Three
open MoulinTables
/-- **Over the ideal steps,** for the forger of `Unforgeable`. -/
def FineCalls : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q m : ℕ) (A : Late p (Bytes × Sig)) (h s : ℕ), Law.Calls Sum.isLeft (door.shut A) h →
  Law.Calls (Sum.elim (fun _ => false) Call.signs) (door.shut A) s → Asks (forger C C' Q m (door.shut A)) (h + 544 * s)
/-- **On messages.** -/
def Wire.FineCalls : Prop := ∀ (p : Profile) (R : MoulinTables.Wire.Rings p) (C C' : Finset p.Party) (Q m : ℕ) (A : Wire.Late R (Bytes × Sig)) (h s : ℕ),
  Law.Calls Sum.isLeft (Wire.door.shut A) h → Law.Calls (Sum.elim (fun _ => false) MoulinTables.Wire.Move.signs) (Wire.door.shut A) s →
  Asks (forger C C' Q m (MoulinTables.Wire.translate C C' Q (Wire.door.shut A))) (h + 1088 * s)
open MoulinTables.Run MoulinTables.Run.Frame in
/-- **On the engine,** for the forgers of `Run.Unforgeable` and of `Run.Chained`. -/
def Run.FineCalls : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N m h s : ℕ),
  let Few (P : Run.Late F C C' (Bytes × Sig)) := (Run.door.shut P).Calls Sum.isLeft h ∧ (Run.door.shut P).Calls (Sum.elim (fun _ => false) Turn.signs) s
  (∀ P, Few P → Asks (forger C C'.1 N m (MoulinTables.Wire.translate C C'.1 N (translate X (through X (Run.door.shut P))))) (h + 1088 * s)) ∧
  ∀ P : KeyShown → _, (∀ w, Few (P w)) → Asks (forger C C'.1 N m (MoulinTables.Wire.translate C C'.1 N
    (MoulinTables.Wire.moving (roundings 17) (feigning fun w => translate X (through X (Run.door.shut (P w))))))) (h + 1088 * s)
end Three

namespace Two
open MoulinTables.Two
/-- **Over the ideal steps,** in two rounds. -/
def FineCalls : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q m : ℕ) (A : Late p (Bytes × Sig)) (h s : ℕ), Law.Calls Sum.isLeft (door.shut A) h →
  Law.Calls (Sum.elim (fun _ => false) Call.signs) (door.shut A) s → Asks (forger C C' Q m (door.shut A)) (h + 544 * s)
/-- **On messages,** in two rounds. -/
def Wire.FineCalls : Prop := ∀ (p : Profile) (R : MoulinTables.Two.Wire.Rings p) (C C' : Finset p.Party) (Q m : ℕ) (A : Wire.Late R (Bytes × Sig)) (h s : ℕ),
  Law.Calls Sum.isLeft (Wire.door.shut A) h → Law.Calls (Sum.elim (fun _ => false) MoulinTables.Two.Wire.Move.signs) (Wire.door.shut A) s →
  Asks (forger C C' Q m (MoulinTables.Two.Wire.translate C C' Q (Wire.door.shut A))) (h + 1632 * s)
end Two

/-- **For many keys,** where `n` counts the signing moves under all keys. -/
def FineKeyed : Prop := ∀ (G : ℕ) (s : Fin G → Setup) (A : Keys.Keyed s) (m h n : ℕ), Law.Calls Sum.isLeft A h →
  Law.Calls (Sum.elim (fun _ => false) fun x => Sum.elim (s x.1).signs (fun _ => false) x.2) A n →
  ∀ g, Asks (Keys.forger m (s g) ((Keys.door (s g)).shut (Keys.atKey s g A))) (h + 544 * n)

end LateApproval
