import Rime.Mldsa87.Witness.Statement
/-! # Rime at ML-DSA-87: further witnesses for the forgery game

The frame, the toy primitives and the limits are those of Rime.Mldsa87.Witness.Statement. -/
open Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
variable {ρ : Row} {W : World ρ.n}
/-- The branch that the released notion is about. The honest signer i has bound a session on the message and answered with
the pick y, and the honest signer j has sent no answer. A signature at y is then a released win and no weak win. If
released read "some honest signer" in place of "each honest signer", this output would not win. -/
def Partial : Prop := InToyWorlds fun ρ W Φ x => ∀ S : SignerSet (setting ρ W), ∀ i ∈ S.1, i ∉ W.C → ∀ j ∈ S.1, j ∉ W.C → i ≠ j →
  May Φ x fun l s g f y => let L := under (G := setting ρ W) s.log g.gid
    Opened l s g S f.ctx f.msg (fun _ _ _ => True) ∧
    (∃ con pts k, (i, .bind S con (format f.ctx f.msg)) ∈ L ∧ (i, .answer con pts) ∈ L ∧ (k, y) ∈ pts) ∧
    (∀ con pts, (j, .answer con pts) ∉ L) ∧ ¬ Unbound s g f y ∧ Unreleased s g f y
/-- An adversary meets the hypotheses of Bound, Counted, Quantum and Printed and wins both notions on another message,
after key generation, Recover and a session that each honest signer answered. It makes one oracle call, which needs a
layer, and then sends the moves of l. It drops the answer of this call, so it shows no use of superposition. -/
def MetAfter : Prop := InToyWorlds fun ρ _ Φ x => ∀ S least, ∃ (F : QuantumAdversary Φ) (N : ℕ) (o : Φ.O) (l : Moves ρ _) (f : Output ρ _),
  (F.shadow = fun i => .ask (.inl o) fun _ => player Φ l f i) ∧ F.Caps Sum.isLeft 1 1 1 0 ∧ ¬ F.Caps Sum.isLeft 1 1 0 1 ∧
  Sends Sum.isLeft F.shadow N ∧ (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧
  (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
  0 < eventChance x Φ (counts ρ) least (fun s g f y => Keyed l s f.recoveryData ∧ (∃ ctx msg k z, Answered l s g S ctx msg k z) ∧
    Unbound s g f y ∧ Unreleased s g f y) F.shadow ∧
  ∀ weak, 0 < chance x Φ (counts ρ) least weak F.shadow ∧ 0 < printed x Φ (counts ρ) least weak F.shadow
/-- At each allowed row some setting of the checks is allowed, and for each corrupt set and honest party h some world
meets Fit, Under and Wired. In this world one move, which names the description, can win both notions with all counts
0, by luck on the oracles. So a win with a probability above 0 says nothing on honest parties unless its event names
their steps. -/
def Premised : Prop := ∀ ρ ∈ allowed, (∃ x : Tests, x.Ok ρ) ∧ ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C →
  ∃ W : World ρ.n, W.C = C ∧ W.h = h ∧ (∃ C' ld, Bound.Fit (G := setting ρ W) C' ld) ∧ (counts ρ).Under W ∧
    (∃ w : Encoding.Wire (setting ρ W), Wired w) ∧ Faces fun Φ : Face (signer ρ W) => ∀ x least weak, ∃ p f,
      0 < printed x Φ ⟨0, 0, 0, 0, 0, 0⟩ least weak (player Φ [⟨.name p, ()⟩] f)
/-- The values of a row apart from K. -/
def apartK (ρ : Row) : List ℤ := [ρ.t, ρ.n, (match ρ.dist with | .gauss a _ => a | .uniform => 0 : ℕ),
  (match ρ.dist with | .gauss _ b => b | .uniform => 0 : ℕ), ρ.V, ρ.hidden, ρ.lnMZ, ρ.nom, ρ.tilt, ρ.off, ρ.nb]
/-- Apart from K, the 22 rows with runs are 12 sets of parameters and the 48 rows are 38. Each row with runs has at most
five parties, and those with Gaussian pieces have T = 2 and at most three parties. -/
def Sets : Prop := liveListed.length = 22 ∧ (liveListed.map apartK).dedup.length = 12 ∧ (rows.map apartK).dedup.length = 38 ∧
  ∀ ρ ∈ liveListed, ρ.n ≤ 5 ∧ (ρ.dist = .uniform ∨ ρ.t = 2 ∧ ρ.n ≤ 3)
/-- The further witnesses together. -/
def Further : Prop := Partial ∧ MetAfter ∧ Premised ∧ Sets
end Rime.Mldsa87.MaskedForm.Witness
