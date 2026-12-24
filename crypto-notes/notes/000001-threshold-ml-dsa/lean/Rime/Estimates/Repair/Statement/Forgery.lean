import Rime.Estimates.Repair.Proof.Forgery.Down
import Rime.Estimates.Repair.Statement.Bytes
import Rime.Proof.Claims
/-! # Keys from seeds and repair: the claims on the forgery game

Same ties the forgery game to the inner game with no loss. Bound, Counted and Quantum then give the exact bounds of
the inner game, at twice the moves and 2 qOff + 1 offers, for the weak, the released and the strong win at all 13
rows. They stand on three faces for the party h, and on both hashes for the honest party with the fewest runs, by a
sum over the honest parties. The terms are advantages of named reductions. The premise Fit asks that a returned
identity signature verifies, and no claim here takes ML-DSA-87 as code for that scheme. Identity keys enter here by
the game whose forger names the signer's randomness. -/
open Rime.Encoding Rime.Estimates.Repair.Bound
noncomputable section
namespace Rime.Estimates.Repair.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Bound (Choice Fit)
open Rime.Estimates.Keygen (Pos)
open Rime.Model (Drawless)
variable {ρ : Row} {W : World ρ.n}

/-- The answers are countable, and neither a call nor a reading draws. -/
def Face.Steady {G : Setting} {T : Signer G} (Φ : Face T) : Prop :=
  (∀ z, Countable (Φ.V z)) ∧ (∀ o, Drawless (Φ.shown o)) ∧ ∀ z, Drawless (Φ.text z)
/-- The caps of the world cover the counts on runs and sessions, with two offers of the inner game for one offer. -/
def Counts.Under (k : Counts) (W : World ρ.n) : Prop :=
  k.qRun ≤ W.qRun ∧ k.qG ≤ W.qG ∧ 2 * k.qOff + 1 ≤ W.qOff ∧ k.qC ≤ W.qC ∧ k.qS ≤ W.qS
/-- The caps on repair of the inner game are the counts of the forgery game. -/
abbrev Counts.caps (k : Counts) : Caps := ⟨k.devices, k.keys, k.messages, k.perKey, k.restores⟩
abbrev code (w : Wire (setting ρ W)) := Whole.codeFlags w
/-- The codes of public values are one to one and have the lengths of FIPS 203 and 204, and the prefix of the hash is that
of accept bits first. -/
def Wired (w : Wire (setting ρ W)) : Prop := Whole.Wired w "rime/flags-65/"
def Faces (P : Face (signer ρ W) → Prop) : Prop :=
  P (typed _) ∧ ∀ w, Wired w → (∀ whole, P (bytes (code w) whole)) ∧ P (both (code w))

/-- An adversary wins the forgery game, with qG read at the party h of the world, at most as often as down's adversary
wins the inner game. If h is corrupt the left side is 0, and the bounds ask for an honest h. -/
def Same : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)) (k : Counts) c (A : Player Φ), Φ.Steady → k.Under W →
  chance Φ k False c A ≤ (@below _ _ k.caps Φ c).chance ((down ρ W Φ.Rep).run A)
def Steadies : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : Face (signer ρ W) => Φ.Steady
/-- The inner game on a face is the inner game on typed oracles, on bytes or on both hashes. -/
def Renamed : Prop := ∀ [Caps] (ρ : Row) (W : World ρ.n) c,
  (∀ B, (below (typed _) c).chance B = (Plain.game (signer ρ W) c).chance ((toTyped ρ W).run B)) ∧ ∀ C : Whole.Coding (signer ρ W),
  (∀ whole B, (below (bytes C whole) c).chance B = (Plain.bytes C whole c).chance ((toBytes C whole).run B)) ∧
  ∀ B, (below (both C) c).chance B = (Plain.both C c).chance ((toBoth C).run B)
/-- down keeps the gains and the count of oracle calls, and sends at most two messages for a move. -/
def Relayed : Prop := ∀ (ρ : Row) (W : World ρ.n) (O : Type) (Rep : O → Type) A (v : Gains) N,
  (v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft ((down ρ W Rep).run A)) ∧
  (Sends Sum.isLeft A N → Sends Sum.isLeft ((down ρ W Rep).run A) (2 * N)) ∧
  ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft ((down ρ W Rep).run A i) q
def wire (h : Fin ρ.n) (w : Wire (setting ρ W)) : Wire (setting ρ (counting W h)) := ⟨w.suite, w.pre, w.vk, w.ek, w.ct, w.attempts⟩
def moved {w : Wire (setting ρ W)} (h : Fin ρ.n) (A : Player (both (code w))) : Player (both (code (wire h w))) := move h A
/-- The chance when some honest party keeps qG is at most the sum, over the honest parties h, of the chance when h keeps
it. -/
def Least : Prop := ∀ ρ ∈ rows, ∀ (W : World ρ.n) (w : Wire (setting ρ W)) (A : Player (both (code w))), Wired w →
  (∀ k c, chance _ k True c A ≤ ∑ h ∈ univ \ W.C, chance _ k False c (moved h A)) ∧
  ∀ h, Wired (wire h w) ∧ (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (moved h A)) ∧
    (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (moved h A) N) ∧
    ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (moved h A i) q

section
variable [Caps] (p : Wide.Route) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (y : Choice) (c : Win)
/-- The adversary of the inner game on typed oracles. -/
def inTyped (A : Player (typed (signer ρ W))) : Attacker (signer ρ W) := (toTyped ρ W).run ((down ρ W _).run A)
/-- The adversary of the inner game on bytes. -/
def inBytes {C : Whole.Coding (signer ρ W)} {whole : Bool} (A : Player (bytes C whole)) : Whole.Attacker C :=
  (toBytes C whole).run ((down ρ W _).run A)
/-- The adversary of the inner game on both hashes. -/
def inBoth {C : Whole.Coding (signer ρ W)} (A : Player (both C)) : Wide.Both C := (toBoth C).run ((down ρ W _).run A)
/-- The right side on typed oracles: the terms of key generation, repair, sessions and the ideal box, and a term for zero
outputs of the hash. -/
def onTyped (A : Player (typed (signer ρ W))) (v : Gains) (N : ℕ) : ℝ :=
  termsFlags p.toRoute C' y c ld (inTyped A) v (2 * N) + Plain.zero W v (2 * N)
/-- The right side on bytes, with the terms for inputs of FIPS 204's hash that begin like Rime's prefixes. -/
def onBytes {w : Wire (setting ρ W)} {whole : Bool} (A : Player (bytes (code w) whole)) (v : Gains) (N : ℕ) : ℝ :=
  let B := (Whole.toTyped (code w) whole).run (inBytes A); let u := v.under (Whole.weight whole) 0
  termsFlags p.toRoute C' y c ld B u (2 * N) + Whole.heading B u (2 * Keygen.calls (setting ρ W) (Rest.Share.work ρ) (2 * N)) +
    Plain.zero W v (2 * N)
/-- The right side on both hashes, with one use of hiding for streams of SHAKE128 that run out. -/
def onBoth {w : Wire (setting ρ W)} (A : Player (both (code w))) (v : Gains) (N : ℕ) : ℝ :=
  let B := (Wide.toWide (code w)).run (inBoth A); let n := Keygen.calls (setting ρ W) (Rest.Share.work ρ) (2 * N)
  Wide.hidden v (30 * n) (Wide.whole p _ (Rest.Share.work ρ) C' ld (Wide.restFlags C' y) c B v (2 * N) +
    Whole.heading ((Wide.toMat _).run B) (v.under (· + 1) 0) (2 * n)) + Plain.zero W v (2 * N)
/-- The sum of these right sides over the honest parties. -/
def onFewest {w : Wire (setting ρ W)} (A : Player (both (code w))) (v : Gains) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W.C, onBoth (W := counting W h) p C' ld y c (moved h A) v N
end

variable (p : ∀ [Caps], Wide.Route)
/-- The frame of the bounds, for adversaries and gains that meet P and for at most N moves. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachFlags fun _ W C' ld y => ∀ (k : Counts) c (v : Gains) N, k.Under W → letI := k.caps
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance (typed _) k False c A ≤ onTyped p C' ld y c A v N) ∧
    ∀ w, Wired w → (∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance (bytes (code w) whole) k False c A ≤ onBytes p C' ld y c A v N) ∧
    ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance (both (code w)) k False c A ≤ onBoth p C' ld y c A v N ∧
      chance (both (code w)) k True c A ≤ onFewest p C' ld y c A v N
/-- The bounds for any gains that cover the adversary's oracle calls. -/
def Bound : Prop := Each p fun o A v => Pos v ∧ v.Bounds o A
/-- The bounds for classical adversaries that make at most q oracle calls. -/
def Counted : Prop := Each p fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bounds for quantum adversaries with q queries in d layers and h classical calls. -/
def Quantum : Prop := Each p fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- The game answers an oracle call by one call of a random oracle, with no draw and no change of state. -/
def Host : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : Face (signer ρ W) => ∀ k least c o, ∃ (z : Φ.Z) (m : Φ.V z → Φ.Rep o),
  ∀ s, (game Φ k least c).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s)

abbrev QuantumAdversary (Φ : Face (signer ρ W)) := _root_.Quantum.Attacker (Keys ρ W) (Φ.O ⊕ Move ρ W) (Replies Φ) (Forgery (setting ρ W))
/-- The layers L run the adversary once, with each call and move answered by a host that is pointwise on oracle calls.
They make of a quantum adversary F the one whose tree is F's tree under this host, with F's registers, first vector,
acts and counts. -/
def Lifted {Φ : Face (signer ρ W)} {I Q α : Type} {R : Q → Type} (o : Q → Bool) (e : Φ.O → Q) (back : (z : Φ.O) → R (e z) → Φ.Rep z)
    (L : Player Φ → I → Prog Q R α) : Prop :=
  ∃ (σ : Type) (inp : I → Keys ρ W) (s₀ : σ) (host : (x : Φ.O ⊕ Move ρ W) → σ → Prog Q R (Replies Φ x × σ))
    (fin : Forgery (setting ρ W) → σ → Prog Q R α), (∀ A i, L A i = (A (inp i)).serve host s₀ >>= fun r => fin r.1 r.2) ∧
  Law.Pointwise Sum.isLeft o 1 host ∧ ∀ (F : QuantumAdversary Φ) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : _root_.Quantum.Attacker I Q R α := ⟨F.S, F.start, fun i => Model.Hosted.tree host fin (F.tree (inp i)) s₀⟩
    F'.shadow = L F.shadow ∧ F'.Caps o 1 q d h ∧ ∀ enc enc', (∀ z r, enc' (e z) r = enc (.inl z) (back z r)) →
      F.Usual Sum.isLeft enc q d h → F'.Usual o enc' q d h
/-- The layers to the inner games, and the move to the party h, meet Lifted. With the counts of moves in Below of
Rime/Estimates/Statement.lean, the rows of the solvers apply. -/
def Lifts : Prop := ∀ (ρ : Row) (W : World ρ.n),
  Lifted (Φ := typed (signer ρ W)) Call.isOra .ora (fun _ r => r) inTyped ∧
  ∀ w : Wire (setting ρ W), (∀ whole, Lifted (Φ := bytes (code w) whole) Whole.Ask.isOra .hash (fun _ r => r) inBytes) ∧
  Lifted (Φ := both (code w)) (Wide.Ask.isOra Whole.Ask.isOra)
    (fun | .inl p => .x p | .inr y => .send (.hash (.o y)) fun _ h => by cases h) (fun | .inl _, r => r | .inr _, r => r) inBoth ∧
  ∀ h, Lifted (Φ := both (code w)) Sum.isLeft .inl (fun _ r => r) (moved h)
def Ties : Prop := Same ∧ Steadies ∧ Renamed ∧ Relayed ∧ Least
def Through : Prop := Bound p ∧ Counted p ∧ Quantum p
/-- The ties, the bounds for both ways through key generation, Host and Lifts. -/
def Claims : Prop := Ties ∧ Through Wide.tested ∧ Through Wide.digested ∧ Host ∧ Lifts
end Rime.Estimates.Repair.Model
