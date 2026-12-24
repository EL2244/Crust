import Rime.Mldsa87.Model.WantedGame
import Rime.Mldsa87.Witness.Statement
/-! # Rime at ML-DSA-87 with wanted attempts: the claims on the weak win

Full and Raises say that a Sign that wants all attempts is the masked Sign, so an adversary of the masked game keeps
its chance here, and Drops says that each Sign gives the wanted part of the masked reply. Equal says that the weak win
has the same chance as in the masked game under the layer. Bound, Counted, Quantum and Printed follow for the weak
win, at each row and for each suite byte, and Met meets their hypotheses.

*Not claimed.* No claim bounds the win on an attempt that is not released, since under the layer the masked game
releases attempts that were not wanted. No claim here is on the strong form, adaptive corruption, the identity scheme
as code that calls the oracles, or bound sessions. -/
open Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.MaskedForm.Witness
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Wanted
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
variable {ρ : Row} {W : World ρ.n}

/-- A Sign that wants all attempts is answered as the masked Sign. -/
def Full : Prop := ∀ (ρ : Row) (W : World ρ.n) (x : Tests) m hd sd,
  answer (W := W) x (.request m (.sign hd sd fun _ => true)) = Model.answer x (.request m (.sign hd sd))
/-- On each table of the oracles, Sign gives the wanted part of the masked reply and the same kept states. -/
def Drops : Prop := ∀ (ρ : Row) (W : World ρ.n) table g a hd sd want (s : Store ρ W),
  fixed table ((fun r => (r.1, r.2.1)) <$> signStep g a hd sd want s) =
  fixed table ((fun r => (r.1.map fun z k => if want k then z k else none, r.2.1)) <$> Model.session g a (.sign hd sd) s)
/-- An adversary of the masked game keeps its chance in this game, for each verdict. -/
def Raises : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)) x (α : Type) last (B : Model.Player Φ α),
  (Game.on Φ.ν (setup.via Φ.text) (host x Φ) last).chance (raised B) =
    (Game.on Φ.ν (setup.via Φ.text) (Model.host x Φ) last).chance B
/-- The weak win has the chance that the adversary under drop has in the masked game, with and without the count of calls. -/
def Equal : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : Face (signer ρ W) => ∀ x k least A,
  chance x Φ k least true A = Model.chance x Φ k least true (dropped A) ∧
  printed x Φ k least true A = Model.printed x Φ k least true (dropped A)
/-- Bounds on the adversary's gains, moves and oracle calls hold under drop too. -/
def Passes : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)) (α : Type) (A : Player Φ α),
  (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (dropped A)) ∧
  (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (dropped A) N) ∧
  ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (dropped A i) q
/-- A claim on the weak win, for the adversaries and gains that meet P, with the premises and right sides of
Rime.Mldsa87.Statement.Claims at the adversary under drop. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  Bound.Each fun ρ W C' ld y => ∀ (x : Tests) (k : Counts) (v : Gains) N, x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (typed _) k False true A ≤ onTyped C' ld y true (dropped A) v N) ∧
    ∀ w, Wired w → ∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (both (code w) whole) k False true A ≤ onBoth C' ld y true (dropped A) v N ∧
      chance x (both (code w) whole) k True true A ≤ onFewest C' ld y true (dropped A) v N
/-- The bounds for each program whose gains from oracle calls are at most v. Pos asks that four of the gains are not
negative. -/
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
/-- The bounds for a classical adversary with at most q oracle calls. -/
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bounds for a quantum adversary with q quantum calls in d layers and h classical calls. Its moves are classical,
and its chance is that of its shadow. -/
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = looks q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- On both hashes, the weak win that counts the adversary's calls itself is at most the sum onFewest at the gains of qH
classical calls, for the adversary under drop cut at that count. -/
def Printed : Prop := Bound.Each fun ρ W C' ld y => ∀ (x : Tests) (k : Counts) N, x.Ok ρ → k.Under W → ∀ w, Wired w →
  ∀ whole A d, Sends Sum.isLeft A N →
  printed x (both (code w) whole) k True true A ≤ onFewest C' ld y true (capped k d (dropped A)) (Gains.counted k.qH) N
/-- The game answers an oracle call by one call of a random oracle, with no draw and no change of state. -/
def Host : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : Face (signer ρ W) => ∀ x k least weak o, ∃ (z : Φ.Z) (m : Φ.V z → Φ.Rep o),
  ∀ s, (game x Φ k least weak).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s)
/-- A quantum adversary of this game on a face. -/
abbrev Foe (Φ : Face (signer ρ W)) := _root_.Quantum.Attacker (Keys ρ W) (Φ.O ⊕ Move ρ W) (Replies Φ) (Output ρ W)
/-- The layer drop runs the adversary once, with each call and move answered by a host from a state, and ends by fin. The
host is pointwise on oracle calls: it answers one by at most one oracle call below, draws nothing for it and keeps its
state. The layer makes of a quantum adversary F the adversary of the masked game whose tree is F's tree under the same
host (Hosted.tree), with F's registers, first vector, acts and counts. If F writes each answer by a code, so does the
new adversary. -/
def Lifts : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)), ∃ (σ : Type) (s₀ : σ)
    (host : (x : Φ.O ⊕ Move ρ W) → σ → Prog (Φ.O ⊕ Model.Move ρ W) (Model.Replies Φ) (Replies Φ x × σ))
    (fin : Output ρ W → σ → Prog (Φ.O ⊕ Model.Move ρ W) (Model.Replies Φ) (Output ρ W)),
  (∀ (A : Player Φ (Output ρ W)) i, dropped A i = (A i).serve host s₀ >>= fun r => fin r.1 r.2) ∧
  Law.Pointwise Sum.isLeft Sum.isLeft 1 host ∧ ∀ (F : Foe Φ) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : QuantumAdversary Φ := ⟨F.S, F.start, fun i => Model.Hosted.tree host fin (F.tree i) s₀⟩
    F'.shadow = dropped F.shadow ∧ F'.Caps Sum.isLeft 1 q d h ∧ ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) →
      F.Usual Sum.isLeft enc q d h → F'.Usual Sum.isLeft enc' q d h
/-- In the toy worlds of Rime.Mldsa87.Witness.Statement, an adversary with at most one oracle call meets the hypotheses of
the bounds and wins with a probability above 0. -/
def Met : Prop := InToyWorlds fun ρ _ Φ x => ∀ least weak, ∃ (F : Foe Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧
  Sends Sum.isLeft F.shadow N ∧ (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧
  (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
  0 < chance x Φ (counts ρ) least weak F.shadow ∧ 0 < printed x Φ (counts ρ) least weak F.shadow
/-- The claims together. -/
def Claims : Prop := Full ∧ Drops ∧ Raises ∧ Equal ∧ Passes ∧ Bound ∧ Counted ∧ Quantum ∧ Printed ∧ Host ∧ Lifts ∧ Met
end Rime.Mldsa87.MaskedForm.Model.Wanted
