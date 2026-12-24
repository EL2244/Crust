import MoulinTables.Statement.Engine.Translator
import SeedEngine.OnFamily.Statement

/-! # Frazil on the engine, with seeds on one family

The game of `Engine/Game` on the engine of `SeedEngine/OnFamily`. Here `p.f` is the degree `d`, only the members of a family of sets of `d` holders have a seed,
and any `T ≥ 2d + 1` holders sign. At all other sets honest parties read zero. The game still draws pieces `υ_U` for these sets and shows them, and no party reads them.

**Against the rows of specs/moulin-on-coverings.md.** `Profile.Ok` reads `d` in the widths of the noise, where the rows read the number of cheaters. So the
widths here are those for `T_a - d` honest senders. The count `p.seeds` stays that of all sets of `d`. Parts of replies, the second family, two rounds,
noise from chains, keys and the set-up are not covered. So no row is an instance. The limits of `Engine/Translator` hold here too. -/
noncomputable section
namespace MoulinTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire
open MoulinCores (bits smoothFactor)
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (𝒰 : Finset (Sets p.Party p.f)) (Φ : Finset (Finset p.Party)) {α : Type}
/-- The stream of zeros. -/
def nought : F.Sources × F.Values := (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0)
/-- The chance of a forgery with all steps on messages, if only members have seeds and only the sets in `Φ` have keys for covers. -/
def onFamily (N : ℕ) (X : F.Rules C C') (P : F.MailPlayer C C' (Bytes × Sig)) : ℝ :=
  (realOn (G := F.setting C C') 𝒰 nought Φ X.profile).Pr (play N (F.mailPorts C C') P)
/-- The adversary on all sets. It names zero at the other sets, and hands all other moves on. -/
def members (P : F.MailPlayer C C' α) : F.MailPlayer C C' α :=
  let R := Two (fun _ : Bytes => Out) (Turn.Reply (F := F) (C := C) (C' := C') (p.Party → F.Mac) fun z : F.Mail C C' => Call.Ans _ z.call)
  P.via fun
    | .inr (.fix k) => call (R := R) (.inr (.fix (Table.on (G := F.setting C C') 𝒰 nought Φ k)))
    | c => call (R := R) c
/-- The pieces of the wire on zeros are zero. -/
def Void {s : Sort' p} (w : F.Line C C' s) : Prop := ∀ U x e, w.piece U nought x e = 0
end Frame
open Frame

/-- **Sets with no seed add nothing:** to forms, masks and outputs (`MembersOnly`). -/
def Unseeded : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (o : F.Order) (L : F.Layout C C'),
  let P := o.program L
  (∀ x S φ, (P.role x = .kept S φ ∨ ∃ how, P.role x = .opened S φ how) → (∀ t ∈ φ.prods, Void t.1 ∧ Void t.2) ∧ ∀ w ∈ φ.lin, Void w) ∧
  (∀ x, (F.kind x.sort).up (P.mask x nought) = 0) ∧ ∀ s n u, P.out s n = some u → Void u.wire
/-- **The game on a family is the game on all sets** against the adversary that names zeros, with the same counts. -/
def ToAllSets : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (𝒰 : Finset (Sets p.Party p.f))
  (Φ : Finset (Finset p.Party)) (N : ℕ) (P : F.MailPlayer C C' (Bytes × Sig)), C' ∈ 𝒰 → Anchored (G := F.setting C C') Φ X.profile →
  onFamily 𝒰 Φ N X P = onMessages N X (members 𝒰 Φ P) ∧ ∀ h h' h'' m b, MailCalls P h h' h'' m b → MailCalls (members 𝒰 Φ P) h h' h'' m b
/-- **The joined bound on one family.** If a member holds the corrupt set and an anchor is honest, the bound of `UnforgeableOnEngine` holds. -/
def UnforgeableOnFamily : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C')
  (𝒰 : Finset (Sets p.Party p.f)) (Φ : Finset (Finset p.Party)) (N : ℕ) (P : F.MailPlayer C C' (Bytes × Sig)) (k h h' h'' m b : ℕ) (ε a : ℝ),
  Joined X k ε → C' ∈ 𝒰 → Anchored (G := F.setting C C') Φ X.profile → N ≤ 2 ^ 65 → MailCalls P h h' h'' m b →
  let m' := m + 6 * F.most * b; let A := Wire.translate C C'.1 N (translate X (through X (members 𝒰 Φ P)))
  onFamily 𝒰 Φ N X P ≤ F.error k h'' m + 2 * (h' + m') * ε + floor N (h + 544 * m') (33 * m') +
      smoothFactor ^ (3 * N) * Real.exp (N * Row.three.loss) * endTerm C C'.1 N A (h + 544 * m') (33 * m') ^ (1 - 1 / 256 : ℝ) ∧
    onFamily 𝒰 Φ N X P ≤ F.error k h'' m + 2 * (h' + m') * ε + floor N (h + 544 * m') (33 * m') +
      2 ^ (0.19 + a / 256) * max (endTerm C C'.1 N A (h + 544 * m') (33 * m')) (bits a)

end MoulinTables.Run
