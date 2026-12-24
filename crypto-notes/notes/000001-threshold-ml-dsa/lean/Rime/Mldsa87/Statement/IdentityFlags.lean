import Rime.Mldsa87.Statement.Flags
import Rime.Mldsa87.Statement.IdentityClaims
/-! # Rime at ML-DSA-87: hedged identity keys with accept bits first -/
open Rime.Mldsa87.MaskedForm.Bound
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
variable {ρ : Row} {W : World ρ.n}
/-- A premise on an adversary and its gains. -/
abbrev Premise := ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop
/-- The claim E for any gains that meet Pos and bound the adversary, for a classical adversary with counted calls, and for
a quantum adversary. -/
def Three (E : Premise → Prop) : Prop :=
  E (fun o A v => Pos v ∧ v.Bounds o A) ∧ E (fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q) ∧
  E fun {I Q α R} o A v => ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = looks q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h

/-- The bounds on the weak and the released win with accept bits first, with the new right sides at the lifted adversary.
An attempt counts as released once each honest signer has flagged it. -/
def FlagsEach (P : Premise) : Prop :=
  Bound.Each fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak (v : Gains) N, Rarely W.identity δ → x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      Flags.chance x (typed _) k False weak A ≤ onTyped δ d C' ld y weak (Flags.lifted A) v N) ∧
    ∀ w, Flags.Wired w → ∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      Flags.chance x (both (code w) whole) k False weak A ≤ onBoth δ d C' ld y weak (Flags.lifted A) v N ∧
      Flags.chance x (both (code w) whole) k True weak A ≤ onFewest δ d C' ld y weak (Flags.lifted A) v N
/-- The same on both hashes for the win that counts the adversary's calls itself. -/
def FlagsPrinted : Prop := Bound.Each fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak N, Rarely W.identity δ → x.Ok ρ → k.Under W →
  ∀ w, Flags.Wired w → ∀ whole A out, Sends Sum.isLeft A N →
  Flags.printed x (both (code w) whole) k True weak A ≤ onFewest δ d C' ld y weak (capped k out (Flags.lifted A)) (Gains.counted k.qH) N
/-- The claims together. -/
def FlagsClaims : Prop := Three FlagsEach ∧ FlagsPrinted
end Rime.Mldsa87.MaskedForm.Model.Identity
