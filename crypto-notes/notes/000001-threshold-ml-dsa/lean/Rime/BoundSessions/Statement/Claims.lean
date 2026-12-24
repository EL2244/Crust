import Rime.BoundSessions.Proof.Game.Base.Spec
import Rime.BoundSessions.Proof.Game.Sessions.Spec
import Rime.BoundSessions.Statement.Down
import Rime.BoundSessions.Statement.Inner
/-! # Bound sessions: the claims for any gains

The claims of Rime.Proof.Claims, for the game with bound sessions and locks, at one message below for each move. Not
claimed for this form: adaptive corruption, the identity scheme as code, other descriptions, counts by kinds of move,
and copied states or repeated fresh bytes. -/
open Rime.Encoding
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Wire members)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Pos calls work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model
export Rime.Model (Counts Counts.Under Drawless Tests Tests.Ok setting Keys Output Sound Wired claim rename counting wire)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Bound
export Rime.Bound (Choice EachMasked)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Bound

end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Whole
export Rime.Whole (Wired weight)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (Ask Ask.isOra hidden of zero)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen
variable {ρ : Row} {W : World ρ.n}

export Rime.Model (Drawless Counts.Under Sound Tests.Ok Wired wire)
abbrev code (w : Wire (setting ρ W)) := Whole.codeMasked w
/-- P holds on typed oracles, on bytes and on both functions. -/
def Faces (P : _root_.Rime.BoundSessions.Model.Face (signer ρ W) → Prop) : Prop :=
  P (_root_.Rime.BoundSessions.Model.typed _) ∧ ∀ w, Wired w → (∀ whole, P (_root_.Rime.BoundSessions.Model.bytes (code w) whole)) ∧ P (_root_.Rime.BoundSessions.Model.both (code w))

/-- With both extra checks on, the forgery game is won at most as often as the inner game under the layer down. -/
def Same : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (k : Counts) weak (A : Player Φ (Output ρ W)),
  Φ.Steady → Sound W → k.Under W →
  chance ⟨true, true⟩ Φ k False weak A ≤ (below Φ (claim weak)).chance ((down ρ W Φ.Rep).run A)
/-- To drop the check on zero outputs costs one term. -/
def Rare : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Faces fun Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W) => ∀ e k least weak A (v : Gains) N,
  v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
  chance ⟨false, e⟩ Φ k least weak A ≤ chance ⟨true, e⟩ Φ k least weak A + zero W v N
/-- At N = T + 1 the check on empty deals changes nothing. -/
def Empty : Prop := ∀ ρ ∈ allowed, ρ.n = ρ.t + 1 → ∀ (W : World ρ.n) r, answer (W := W) ⟨r, false⟩ = answer ⟨r, true⟩
def Steadies : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W) => Φ.Steady
/-- The inner game on a face is the game of that face in the proof. -/
def Renamed : Prop := ∀ (ρ : Row) (W : World ρ.n) c,
  (∀ B, (below (_root_.Rime.BoundSessions.Model.typed _) c).chance B = (BoundSessions.game (signer ρ W) c).chance ((toTyped ρ W).run B)) ∧ ∀ C : Whole.Coding (signer ρ W),
  (∀ whole B, (below (_root_.Rime.BoundSessions.Model.bytes C whole) c).chance B = (Whole.game C whole (BoundSessions.game _ c).last).chance ((toBytes C whole).run B)) ∧
  ∀ B, (below (_root_.Rime.BoundSessions.Model.both C) c).chance B = (Wide.both C (BoundSessions.game _ c).last).chance ((toBoth C).run B)
/-- Gains and calls pass unchanged through down and the renamings, and a move gives at most one message. -/
def Relayed : Prop := ∀ (ρ : Row) (W : World ρ.n),
  (∀ (O : Type) (Rep : O → Type) A (v : Gains) N, (v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft ((down ρ W Rep).run A)) ∧
    (Sends Sum.isLeft A N → Sends Sum.isLeft ((down ρ W Rep).run A) N) ∧
    ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft ((down ρ W Rep).run A i) q) ∧
  ∀ (I Q Q' α : Type) (R : Q → Type) (R' : Q' → Type) e back (o : Q → Bool) (o' : Q' → Bool), (∀ y, o' (e y) = o y) →
    ∀ (A : I → Prog Q R α) (v : Gains) N, (v.Bounds o A → v.Bounds o' ((rename R' e back).run A)) ∧
      (Sends o A N → Sends o' ((rename R' e back).run A) N)
/-- The adversary on both functions, in the world that counts the runs of the party h. -/
def moved {w : Wire (setting ρ W)} (h : Fin ρ.n) (A : Player (_root_.Rime.BoundSessions.Model.both (code w)) (Output ρ W)) :
    Player (_root_.Rime.BoundSessions.Model.both (code (wire h w))) (Output ρ (counting W h)) := move h A
/-- The win in which some honest party kept the count of runs is at most the sum over the honest parties of the wins for a
fixed party. -/
def Least : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (w : Wire (setting ρ W)) (A : Player (_root_.Rime.BoundSessions.Model.both (code w)) (Output ρ W)), Wired w →
  (∀ x k weak, chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, chance x _ k False weak (moved h A)) ∧
  ∀ h, Wired (wire h w) ∧ (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (moved h A)) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (moved h A) N

section
variable (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
/-- The right side on typed oracles. -/
def onTyped (A : Player (_root_.Rime.BoundSessions.Model.typed (signer ρ W)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  zero W v N + termsMasked solvers C' y (claim weak) ld ((toTyped ρ W).run ((down ρ W _).run A)) v N
/-- The right side on bytes, with the terms for inputs of FIPS 204's hash that begin like a head. -/
def onBytes {w : Wire (setting ρ W)} {whole : Bool} (A : Player (_root_.Rime.BoundSessions.Model.bytes (code w) whole) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  let B := (Whole.toTyped (code w) whole).run ((toBytes (code w) whole).run ((down ρ W _).run A))
  let u := v.under (Whole.weight whole) 0
  zero W v N + (termsMasked solvers C' y (claim weak) ld B u N + Whole.heading B u (2 * calls (setting ρ W) (Share.work ρ) N))
/-- The right side for the party h on both hashes: a term for zero outputs, one use of hiding for streams of SHAKE128 that
run out, the terms of key generation, sessions and the ideal box, and the terms for inputs of FIPS 204's hash that
begin like Rime's prefixes. -/
def onBoth {w : Wire (setting ρ W)} (A : Player (_root_.Rime.BoundSessions.Model.both (code w)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  let B := (Wide.toWide (code w)).run ((toBoth (code w)).run ((down ρ W _).run A)); let n := calls (setting ρ W) (Share.work ρ) N
  zero W v N + Wide.hidden v (30 * n) (Wide.whole _ (Share.work ρ) C' ld (masked C' y) (claim weak) B v N +
    Whole.heading ((Wide.toMat _).run B) (v.under (· + 1) 0) (2 * n))
/-- The sum of these right sides over the honest parties. -/
def onFewest {w : Wire (setting ρ W)} (A : Player (_root_.Rime.BoundSessions.Model.both (code w)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W.C, onBoth (W := counting W h) C' ld y weak (moved h A) v N
end

/-- The frame of the bounds, for the adversaries and gains that meet P. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachMasked fun ρ W C' ld y => ∀ (x : Tests) (k : Counts) weak (v : Gains) N, x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance x (_root_.Rime.BoundSessions.Model.typed _) k False weak A ≤ onTyped C' ld y weak A v N) ∧
    ∀ w, Wired w → (∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (_root_.Rime.BoundSessions.Model.bytes (code w) whole) k False weak A ≤ onBytes C' ld y weak A v N) ∧
    ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance x (_root_.Rime.BoundSessions.Model.both (code w)) k False weak A ≤ onBoth C' ld y weak A v N ∧
      chance x (_root_.Rime.BoundSessions.Model.both (code w)) k True weak A ≤ onFewest C' ld y weak A v N
/-- The bounds for any gains that bound the adversary. -/
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
/-- The bounds for classical adversaries with q oracle calls. -/
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bounds for the shadow of a quantum adversary with q calls in d layers and h classical calls. -/
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- The adversary that stops with the output d in place of a call past the qH-th. -/
def capped {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} (k : Counts) (d : Output ρ W) (A : Player Φ (Output ρ W)) : Player Φ (Output ρ W) :=
  fun vk => Roster.Core.cut Sum.isLeft d (A vk) k.qH
/-- The bound for the win that counts the adversary's hash calls itself, on both functions. -/
def Printed : Prop := EachMasked fun ρ W C' ld y => ∀ (x : Tests) (k : Counts) weak N, x.Ok ρ → k.Under W → ∀ w, Wired w →
  ∀ A d, Sends Sum.isLeft A N →
  printed x (_root_.Rime.BoundSessions.Model.both (code w)) k True weak A ≤ onFewest C' ld y weak (capped k d A) (Gains.counted k.qH) N
/-- The game answers an oracle call by one call of a random oracle, with no draw and no change of state. -/
def Host : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W) => ∀ x k least weak o, ∃ (z : Φ.Z) (m : Φ.V z → Φ.Rep o),
  ∀ s, (game x Φ k least weak).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s)

abbrev QuantumAdversary (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) := _root_.Quantum.Attacker (Keys ρ W) (Φ.O ⊕ Move ρ W) (Replies Φ) (Output ρ W)
/-- The layers L run the adversary once, on the keys inp i, answer each of its calls and moves by the host from the state
s₀, and end by fin. The host is pointwise on oracle calls: it answers one by at most one call that o marks, draws
nothing for it and keeps its state. The layers make of a quantum adversary F the one whose tree is F's tree under the
same host (Hosted.tree), with F's registers, first vector, acts and counts. A call z goes to the call e z, and its
answer r is read back as back z r. If F writes each answer by a code, so does the new adversary. -/
def Lifted {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} {I Q α : Type} {R : Q → Type} (o : Q → Bool) (e : Φ.O → Q) (back : (z : Φ.O) → R (e z) → Φ.Rep z)
    (L : Player Φ (Output ρ W) → I → Prog Q R α) : Prop :=
  ∃ (σ : Type) (inp : I → Keys ρ W) (s₀ : σ) (host : (x : Φ.O ⊕ Move ρ W) → σ → Prog Q R (Replies Φ x × σ))
    (fin : Output ρ W → σ → Prog Q R α), (∀ A i, L A i = (A (inp i)).serve host s₀ >>= fun r => fin r.1 r.2) ∧
  Law.Pointwise Sum.isLeft o 1 host ∧ ∀ (F : QuantumAdversary Φ) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : _root_.Quantum.Attacker I Q R α := ⟨F.S, F.start, fun i => Model.Hosted.tree host fin (F.tree (inp i)) s₀⟩
    F'.shadow = L F.shadow ∧ F'.Caps o 1 q d h ∧ ∀ enc enc', (∀ z r, enc' (e z) r = enc (.inl z) (back z r)) →
      F.Usual Sum.isLeft enc q d h → F'.Usual o enc' q d h
/-- The layers from the forgery game to the inner games, and the move to the party h, meet Lifted: each makes of a quantum
adversary the one whose tree is the adversary's tree under the layers' host, which is pointwise on oracle calls, with
the same registers, first vector, acts and counts. -/
def Lifts : Prop := ∀ (ρ : Row) (W : World ρ.n),
  Lifted (Φ := _root_.Rime.BoundSessions.Model.typed (signer ρ W)) Call.isOra .ora (fun _ r => r) (fun A => (toTyped ρ W).run ((down ρ W _).run A)) ∧
  ∀ w : Wire (setting ρ W), (∀ whole, Lifted (Φ := _root_.Rime.BoundSessions.Model.bytes (code w) whole) Whole.Ask.isOra .hash (fun _ r => r)
    fun A => (toBytes _ whole).run ((down ρ W _).run A)) ∧
  Lifted (Φ := _root_.Rime.BoundSessions.Model.both (code w)) (Wide.Ask.isOra Whole.Ask.isOra)
    (fun | .inl p => .x p | .inr y => .send (.hash (.o y)) fun _ h => by cases h) (fun | .inl _, r => r | .inr _, r => r)
    (fun A => (toBoth _).run ((down ρ W _).run A)) ∧
  ∀ h, Lifted (Φ := _root_.Rime.BoundSessions.Model.both (code w)) Sum.isLeft .inl (fun _ r => r) (moved h)
/-- The steps from the forgery game to the inner game. -/
def Ties : Prop := Same ∧ Rare ∧ Empty ∧ Steadies ∧ Renamed ∧ Relayed ∧ Least
/-- The claims together. -/
def Claims : Prop := Ties ∧ Bound ∧ Counted ∧ Quantum ∧ Printed ∧ Host ∧ Lifts
end Rime.BoundSessions.Model
