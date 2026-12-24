import Rime.Estimates.Model.Rows
import Rime.Estimates.Proof.HashBytes.OneSpec
import Rime.Estimates.Repair.Proof.HashBytes.Code
import Rime.Proof.Encoding.OneSpec
open Common Rime.Estimates.Masked
noncomputable section
namespace Rime.Estimates.Repair.Encoding
open Rime.Estimates.Encoding
open Function Shared.Games
variable {G : Setting}
/-- The lengths that an entry can have for some party in a group of at most ten. -/
def SizedEntry : Entry G → Prop
  | .one e => e.deals.length < 18
  | .third e => e.tags.length < 10 ∧ e.pairIds.length = e.images.elim 0 (·.2.length) ∧ (∀ x ∈ e.images, x.2 ≠ []) ∧
      Entry.three e = .third e
  | _ => True
/-- The inputs whose fields fit their encoding: a name has under 256 bytes, entries and lists of identifiers have their
lengths, and numbers fit two bytes. An input other x is not among them. -/
def Sized : Point G → Prop
  | .other _ => False
  | .description p => p.name.length < 256
  | .entry e => SizedEntry e
  | .publicValues P => ∀ j, Listed j (P.ids j)
  | .draw _ _ (.m j _) | .mac _ _ j _ | .certify _ j _ | .view _ j _ _ | .mend _ _ (.kem j) => j < 2 ^ 16
  | .round _ i j _ | .pair _ _ i j _ | .wrap _ _ i j _ | .mend _ _ (.coin i j _) => i < 2 ^ 16 ∧ j < 2 ^ 16
  | _ => True
variable {ρ : Row} {W : World ρ.n}
export Rime.Estimates.Encoding (SizedFlags)
def allFlags (w : Wire (Masked.setting ρ W)) : Point (Masked.setting ρ W) ⊕ Masked.Point ρ W → Bytes := Sum.elim (input w) inputFlags
def OneFlags : Prop := ∀ ρ ∈ rows, ∀ W (w : Wire (Masked.setting ρ W)), w.Fits → w.pre = "rime/flags-65/" →
  Set.InjOn (allFlags w) {x | Sum.elim Sized SizedFlags x ∧ (allFlags w x).length < 2 ^ 64}
def Alias : Prop := ∀ (G : Setting) (w : Wire G) (e : ThirdEntry G), entryBytes w (.three e) = entryBytes w (.third e)
def Usual : Point (Masked.setting ρ W) ⊕ Masked.Point ρ W → Prop
  | .inl (.mac _ _ _ x) => 32 ∣ x.length | .inl (.certify _ _ b) => 32 ∣ b.1.length | .inl (.view _ _ _ c) => c = []
  | .inr (.session _ mu ..) => mu.length = 64 | _ => True
export Rime.Estimates.Encoding (barred)
def Lengths : Prop := ∀ ρ ∈ rows, ∀ W (w : Wire (Masked.setting ρ W)), w.Fits → (∀ x, (w.ct x).length = 1568) →
  w.pre = "rime/flags-65/" → ∀ x, Sum.elim Sized SizedFlags x → Usual x → 72 ≤ (allFlags w x).length ∧ (allFlags w x).length ∉ barred
def Apart : Prop := ∀ (ρ : Row) W (w : Wire (Masked.setting ρ W)) x, w.pre = "rime/flags-65/" → (∀ z, x ≠ .inl (.other z)) →
  ∀ pre ∈ ["rime/masked-65/", "rime/open-65/"], (allFlags w x).take pre.length ≠ ascii pre
def Needed : Prop := (∀ (G : Setting) (w : Wire G), (∃ e e' : ThirdEntry G, e ≠ e' ∧ Entry.three e = .third e ∧
      Entry.three e' = .third e' ∧ input w (.entry (.third e)) = input w (.entry (.third e'))) ∧
    ∃ (e : FirstEntry) (e' : ThirdEntry G), e.deals.length = 1 ∧ e'.tags.length = 2 ∧ e'.pairIds.length = 1 ∧ e'.images = none ∧
      input w (.entry (.one e)) = input w (.entry (.third e'))) ∧
  ∀ (ρ : Row) (W : World ρ.n), ρ.K = 51 → ∃ x : Masked.Point ρ W, SizedFlags x ∧ (inputFlags x).length ∈ barred
def Fitting : Prop :=
  ∀ ρ ∈ rows, ∃ W, ∃ w : Wire (Masked.setting ρ W), w.Fits ∧ (∀ x, (w.ct x).length = 1568) ∧ w.pre = "rime/flags-65/"
/-- The encoding is one to one on inputs that fit, an alias keeps its bytes, no input has a length of FIPS 204's inputs or
another form's prefix, the side conditions are needed, and each row has a wire. -/
def OneToOne : Prop := OneFlags ∧ Alias ∧ Lengths ∧ Apart ∧ Needed ∧ Fitting
end Rime.Estimates.Repair.Encoding
