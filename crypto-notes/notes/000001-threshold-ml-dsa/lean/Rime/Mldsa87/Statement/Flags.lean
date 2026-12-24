import Rime.Mldsa87.Model.FlagsGame
import Rime.Mldsa87.Statement.Claims
/-! # Rime at ML-DSA-87 with accept bits first: the claims

Tie says that an adversary has the same chance in this game as the lifted adversary has in the masked game, at the
same row, on each steady face and for each verdict on the output and the base. Equal gives this for the weak win and
the win on an attempt that is not released. Passes and Lifts say that the layer keeps gains, calls, messages and
quantum adversaries. Records and Serves say what Sign and Respond use up, keep, record and send. Bound, Counted,
Quantum and Printed are the claims of the masked game under the heads rime/flags-87/, with its right sides for the
lifted adversary, where N counts each Respond as a move.

*Not claimed.* A forgery on an attempt that every honest signer flagged is no win, also if no response for it was
sent. This notion is weaker than that of the masked form, since a lone honest signer releases each attempt that it
flags and responds to four at most. No bound uses the cap of four responses. No claim here is on the strong form,
adaptive corruption, the identity scheme as code that calls the oracles, or bound sessions. -/
open Rime.Mldsa87.MaskedForm.Bound
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
variable {ρ : Row} {W : World ρ.n}

/-- The premise on encodings, under the prefix rime/flags-87/ and for each suite byte. -/
def Wired (w : Encoding.Wire (setting ρ W)) : Prop := Whole.Wired w w.suite "rime/flags-87/"
/-- P holds on typed oracles, and on both hashes for each encoding that meets Wired, with whole streams and without. -/
def Faces (P : Face (signer ρ W) → Prop) : Prop :=
  P (typed _) ∧ ∀ w, Wired w → ∀ whole, P (both (code w) whole)

/-- On each steady face and for each verdict on the output and the base, an adversary has the chance that its lift has in
the masked game. -/
def Tie : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)) (x : Tests) (α : Type)
  (last : α → Model.State ρ W → Prog Φ.Z Φ.V Bool) (A : Player Φ α), Φ.Steady →
  (Game.on Φ.ν (opening.via Φ.text) (host x Φ) fun f s => last f s.base).chance A =
    (Game.on Φ.ν (setup.via Φ.text) (Model.host x Φ) last).chance (lifted A)
/-- The same for the weak and the released win, with and without the count of calls. -/
def Equal : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : Face (signer ρ W) => ∀ x k least weak A,
  chance x Φ k least weak A = Model.chance x Φ k least weak (lifted A) ∧
  printed x Φ k least weak A = Model.printed x Φ k least weak (lifted A)
/-- Bounds on the adversary's gains, moves and oracle calls hold for its lift too. -/
def Passes : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)) (α : Type) (A : Player Φ α),
  (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (lifted A)) ∧
  (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (lifted A) N) ∧
  ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (lifted A i) q
/-- Sign uses up the state of Reveal. If it refuses, it records and keeps nothing. Otherwise it records a pick and keeps a
challenge at exactly the attempts whose flags it sends set. -/
def Records : Prop := ∀ (ρ : Row) (W : World ρ.n) g a hd sd (s : Store ρ W) f, Leaves (fun r => r.2.1.1.revealed hd = none ∧
  r.1.elim (r.2.2 = [] ∧ r.2.1.2 = f) fun b => (∃ e, r.2.1.2 = update f hd (some e) ∧ ∀ k, (e.c k).isSome = b k) ∧
    ∃ con pts, r.2.2 = [.answer con pts] ∧ ∀ k : ℕ, (∃ y, (k, y) ∈ pts) ↔ ∃ h : k < ρ.K, b ⟨k, h⟩) (signStep g a hd sd s f)
/-- Respond uses up its state. It replies exactly if it finds a state and want names at most four attempts, with a
response for each attempt that want names and whose challenge Sign kept. -/
def Serves : Prop := ∀ (ρ : Row) (W : World ρ.n) a hd want (f : Dig → Option (Flagged ρ W)), Leaves (fun r => r.2 = update f hd none ∧
  (r.1.isSome ↔ (f hd).isSome ∧ #{k | want k} ≤ 4) ∧ ∀ z ∈ r.1, #{k | (z k).isSome} ≤ 4 ∧ ∃ e ∈ f hd, ∀ k, (z k).isSome ↔ want k ∧ (e.c k).isSome) (respondStep a hd want f)

/-- A claim on the adversaries and gains that meet P, with the premises and right sides of Rime.Mldsa87.Statement.Claims
at the lifted adversary. Wired is the one of this module, so the prefix is rime/flags-87/. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  Bound.Each fun ρ W C' ld y => ∀ (x : Tests) (k : Counts) weak (v : Gains) N, x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (typed _) k False weak A ≤ onTyped C' ld y weak (lifted A) v N) ∧
    ∀ w, Wired w → ∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (both (code w) whole) k False weak A ≤ onBoth C' ld y weak (lifted A) v N ∧
      chance x (both (code w) whole) k True weak A ≤ onFewest C' ld y weak (lifted A) v N
/-- The bounds for each program whose gains from oracle calls are at most v. Pos asks that four of the gains are not
negative. -/
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
/-- The bounds for a classical adversary with at most q oracle calls. -/
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bounds for a quantum adversary with q quantum calls in d layers and h classical calls. Its moves are classical,
and its chance is that of its shadow. -/
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = looks q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- On both hashes, the win that counts the adversary's calls itself is at most the sum onFewest at the gains of qH
classical calls, for the lifted adversary cut at that count. -/
def Printed : Prop := Bound.Each fun ρ W C' ld y => ∀ (x : Tests) (k : Counts) weak N, x.Ok ρ → k.Under W → ∀ w, Wired w →
  ∀ whole A d, Sends Sum.isLeft A N →
  printed x (both (code w) whole) k True weak A ≤ onFewest C' ld y weak (capped k d (lifted A)) (Gains.counted k.qH) N
/-- The game answers an oracle call by one call of a random oracle, with no draw and no change of state. -/
def Host : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : Face (signer ρ W) => ∀ x k least weak o, ∃ (z : Φ.Z) (m : Φ.V z → Φ.Rep o),
  ∀ s, (game x Φ k least weak).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s)
/-- A quantum adversary of this game on a face. -/
abbrev Foe (Φ : Face (signer ρ W)) := _root_.Quantum.Attacker (Keys ρ W) (Φ.O ⊕ Move ρ W) (Replies Φ) (Output ρ W)
/-- The layer lift runs the adversary once, with each call and move answered by a host from a state, and ends by fin. The
host is pointwise on oracle calls: it answers one by at most one oracle call below, draws nothing for it and keeps its
state. The layer makes of a quantum adversary F the adversary of the masked game whose tree is F's tree under the same
host (Hosted.tree), with F's registers, first vector, acts and counts. If F writes each answer by a code, so does the
new adversary. -/
def Lifts : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)), ∃ (σ : Type) (s₀ : σ)
    (host : (x : Φ.O ⊕ Move ρ W) → σ → Prog (Φ.O ⊕ Model.Move ρ W) (Model.Replies Φ) (Replies Φ x × σ))
    (fin : Output ρ W → σ → Prog (Φ.O ⊕ Model.Move ρ W) (Model.Replies Φ) (Output ρ W)),
  (∀ (A : Player Φ (Output ρ W)) i, lifted A i = (A i).serve host s₀ >>= fun r => fin r.1 r.2) ∧
  Law.Pointwise Sum.isLeft Sum.isLeft 1 host ∧ ∀ (F : Foe Φ) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : QuantumAdversary Φ := ⟨F.S, F.start, fun i => Model.Hosted.tree host fin (F.tree i) s₀⟩
    F'.shadow = lifted F.shadow ∧ F'.Caps Sum.isLeft 1 q d h ∧ ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) →
      F.Usual Sum.isLeft enc q d h → F'.Usual Sum.isLeft enc' q d h
/-- The claims together. -/
def Claims : Prop := Tie ∧ Equal ∧ Passes ∧ Records ∧ Serves ∧ Bound ∧ Counted ∧ Quantum ∧ Printed ∧ Host ∧ Lifts
end Rime.Mldsa87.MaskedForm.Model.Flags
