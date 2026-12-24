import LateApproval.Statement.Wire
import MoulinTables.Statement.Engine.Deployed

/-! # Frazil after a late approval: on the engine

Batches run on the messages of the engine on seeds, and Commit, List, Mask and Release are messages on the points that a party got at its own passes. The model, the
two translators, the engine's error and all limits are those of `MoulinTables/Statement/Engine`: three rounds, one key from a dealer, check fields with `ℓ = 256`.
The second claim adds noise from chains and the masked values of key generation, as `Engine/Joined` does. The engine in two rounds is not covered. The
counts of calls in the terms grow with `m'` as there, `Fine` counts the calls of the forger, and the first two terms lie above `2^-128` at the caps of `EngineNumbers`. All claims are on row 3, whose floor holds `2^-159` for each attempt. -/
noncomputable section
namespace LateApproval.Three.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame
open MoulinTables.Wire (Table)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
section
variable {Q Z β α : Type} {A : Q → Type} {B : Z → Type}
/-- The door of the ideal steps, read through the moves around the engine. -/
def door : Door p (Turn.Reply (F := F) (C := C) (C' := C') β B) where
  joins | .late x, r => Three.door.joins x r.1 | _, _ => none
  opens | .late x => (Three.door.opens x).map fun y => (y.1, y.2.1, y.2.2, none) | _ => none
variable (s : Shares → PMF Pair) (N : ℕ) (E : Ports F C C' Q A Z β B)
/-- A run under a key, in which a party draws its noise by `s`. -/
def played (key : Key) (υ : F.Dg → F.Rounds) (P : F.Player C C' Z β B α) : F.Code Q A (α × F.Home) :=
  P.serve (σ := F.Home) (fun | .inl z, t => (·, t) <$> hashed z | .inr x, t => turnWith s N E key υ x t) {}
/-- The game. The adversary gets a value of `first` at the start. -/
def play {W : Type} (first : Key → PMF W) (ν : Notion) (P : W → Announcer p (Turn.Reply (F := F) (C := C) (C' := C') β B) (Bytes × Sig)) : Prog Q A Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key); let w ← sample (first key); let υ ← sample (unif (F.Dg → F.Rounds))
    let (((msg, σ), G), t) ← played s N E key υ (door.gated (P w))
    pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ t.desk.book.key ≠ none ∧ ¬ Excused C t.desk.book G msg ν)
end
variable (F C C') in
abbrev Late := Announcer p (Turn.Reply (F := F) (C := C) (C' := C') (p.Party → F.Mac) fun z : F.Mail C C' => Call.Ans _ z.call)
variable (N : ℕ) (X : F.Rules C C') (ν : Notion)
/-- The chance of a forgery with exact noise. -/
def onMessages (P : Late F C C' (Bytes × Sig)) : ℝ :=
  (real X.profile).Pr (play (exactNoise 17 p.dev · 0) N (F.mailPorts C C') (fun _ => pure ()) ν fun _ => P)
/-- The chance of a forgery with noise from the chains `d` and the masked values of key generation. -/
def onChains (d : MoulinTables.Chains) (P : KeyShown → Late F C C' (Bytes × Sig)) : ℝ :=
  (real X.profile).Pr (play (drawn 17 d) N (F.mailPorts C C') (fun key => maskedKey key.2) ν P)

/-- `Three.Wire.Quiet`, on own points. -/
def Quiet : Prop := ∀ (p : Profile) (R : Wire.Rings p) (C : Finset p.Party) (m : Mine R) (j : p.Party) chals (Q : Type) (Y : Q → Type) A y (v : View p), ¬ Opening v →
  Leaves (fun u : Wire.Terms R × (Fin 16 → Vec 5 Fq) => u.1.1 = 0 ∧ u.1.2.2 = 0 ∧ u.2 = 0) (m.send (Q := Q) (Y := Y) C j chals A y (.step v))
/-- **The gate holds around the engine,** at each end of each run, whatever the engine answers. -/
def Holds : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (s : Shares → PMF Pair) (N : ℕ) (key : Key) υ (α : Type)
  (P : Late F C C' α), Leaves (fun r => Kept C r.2.desk.book r.1.2) (played s N (F.mailPorts C C') key υ (door.gated P))
/-- **The games hold the base ones.** -/
def Contains : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ) (ν : Notion), p.Ok → #C ≤ p.f → ν ≠ .released →
  (∀ P, Frame.onMessages N X P ≤ onMessages N X ν (door.prompt P)) ∧
  ∀ d P, onMessagesShown (drawn 17 d) N X P ≤ onChains N X ν d fun w => door.prompt (P w)
/-- **The joined bound,** from the messages of batches, of Commit and of signing to key-only forgery. `MoulinTables.Run.EngineNumbers` gives the first two terms in numbers. -/
def Unforgeable : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ) (ν : Notion)
  (P : Late F C C' (Bytes × Sig)) (k h h' h'' m b : ℕ) (ε : ℝ), Joined X k ε → N ≤ 2 ^ 65 → ν ≠ .released → MailCalls (door.shut P) h h' h'' m b →
  let m' := m + 6 * F.most * b; let A := Wire.translate C C'.1 N (translate X (through X (door.shut P)))
  Within (onMessages N X ν P) (F.error k h'' m + 2 * (h' + m') * ε) .three N (h + 544 * m') (33 * m') (World.rom.nma65 true (forger C C'.1 N (33 * m') A))
/-- **The same with the chains and the masked values,** in numbers. -/
def Chained : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ) (ν : Notion) (d : MoulinTables.Chains)
  (P : KeyShown → Late F C C' (Bytes × Sig)) (k h h' h'' m b : ℕ) (ε a : ℝ), Joined X k ε → ChainsFit d → p.dev = devs 17 d → N ≤ 2 ^ 65 → ν ≠ .released →
  (∀ w, MailCalls (door.shut (P w)) h h' h'' m b) →
  let m' := m + 6 * F.most * b; let A := Wire.moving (roundings 17) (feigning fun w => translate X (through X (door.shut (P w))))
  onChains N X ν d P ≤ F.error k h'' m + factors p.N * (2 * (h' + m') * ε +
    numbers .three N (h + 544 * m') (33 * m') a (World.rom.nma65 true (forger C C'.1 N (33 * m') (Wire.translate C C'.1 N A))))

end LateApproval.Three.Run
