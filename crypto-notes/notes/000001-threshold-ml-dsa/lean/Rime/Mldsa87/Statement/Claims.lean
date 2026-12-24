import Rime.Mldsa87.Masked.Statement.Bytes
import Rime.Mldsa87.Proof.Game.Down
import Rime.Proof.Core.Spec
import Rime.Statement.LiftTrees
/-! # Rime at ML-DSA-87: the claims on the forgery game, for any gains

Same ties the forgery game with both switches on to the inner game, with no loss. Rare pays for the four checks on
zero outputs, and Least for the choice of the honest party with the fewest runs. Bound, Counted and Quantum give the
bounds on typed oracles and on both hashes, at the 48 rows, each with its own K or fewer attempts. Printed bounds the
win that counts the adversary's calls itself. All rows are covered once the check on empty deals is on. The right
sides are not the terms of proofs/rime.md, and neither form implies the other. No claim here is on the strong win.
With Gaussian pieces a key has the format of ML-DSA-87 and less security, and it is not a category 5 key. The premises
are Fit, Tests.Ok, Counts.Under, Wired and a cap on the adversary's moves, refused ones too. -/
open Rime.Mldsa87.Encoding Rime.Mldsa87.MaskedForm.Bound
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
variable {ρ : Row} {W : World ρ.n}

/-- The program draws nothing: it makes calls alone. -/
def Drawless {Z β : Type} {V : Z → Type} : Prog Z V β → Prop
  | .ret _ => True | .draw .. => False | .ask _ f => ∀ r, Drawless (f r)
/-- The answers of the oracles are countable, and neither a call by the adversary nor a reading by honest code draws. -/
def Face.Steady {G : Setting} {T : Signer G} (Φ : Face T) : Prop :=
  (∀ z, Countable (Φ.V z)) ∧ (∀ o, Drawless (Φ.shown o)) ∧ ∀ z, Drawless (Φ.text z)
/-- The world's counts cover those of the win, with 2 j + 1 offers for j offers. -/
def Counts.Under (k : Counts) (W : World ρ.n) : Prop :=
  k.qRun ≤ W.qRun ∧ k.qG ≤ W.qG ∧ 2 * k.qOff + 1 ≤ W.qOff ∧ k.qC ≤ W.qC ∧ k.qS ≤ W.qS
/-- Each signature that the identity scheme returns verifies. -/
def Sound (W : World ρ.n) : Prop :=
  ∀ y c m rnd s, W.identity.sign (W.identity.gen y).2 c m rnd = some s → W.identity.verify (W.identity.gen y).1 c m s
/-- The check on empty deals is on, or N = T + 1. -/
def Tests.Ok (x : Tests) (ρ : Row) : Prop := x.emptyDeals ∨ ρ.n = ρ.t + 1
/-- How the masked form writes the inputs of the hash as bytes and reads the answers, under the encoding w. -/
abbrev code (w : Wire (setting ρ W)) := Joined.code w
/-- Public values have one encoding each, with the lengths of ML-DSA-87 and ML-KEM-1024, under the prefix rime/masked-87/
or rime/flags-87/. -/
def Wired (w : Wire (setting ρ W)) : Prop := Whole.WiredMasked w
/-- P holds on typed oracles, and on both hashes for each encoding that meets Wired, with whole streams and without. -/
def Faces (P : Face (signer ρ W) → Prop) : Prop :=
  P (typed _) ∧ ∀ w, Wired w → ∀ whole, P (both (code w) whole)

/-- On a steady face, under Sound and Counts.Under and with both switches of Tests on, the chance in the forgery game is
at most the chance in the inner game on the same face, for the adversary under the layer down. The cap on runs is that
of the party h. -/
def Same : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (Φ : Face (signer ρ W)) (k : Counts) weak (A : Player Φ (Output ρ W)),
  Φ.Steady → Sound W → k.Under W →
  chance ⟨true, true⟩ Φ k False weak A ≤ (below Φ (claim weak)).chance ((down ρ W Φ.Rep).run A)
/-- The price of a zero output of at least 32 bytes: the gain of a search at the rate 2^-256, over the adversary's calls
and the calls of honest code for N moves. -/
def zero (W : World ρ.n) (v : Gains) (N : ℕ) : ℝ := max 0 (v.search 1 (calls (setting ρ W) (Share.work ρ) N) (1 / 2 ^ 256))
/-- The game without the four checks on zero outputs is won at most as often as the game with them, plus the term zero at
the adversary's gains and count of moves. -/
def Rare : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Faces fun Φ : Face (signer ρ W) => ∀ e k least weak A (v : Gains) N,
  v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
  chance ⟨false, e⟩ Φ k least weak A ≤ chance ⟨true, e⟩ Φ k least weak A + zero W v N
/-- At N = T + 1 the check on empty deals changes no answer. -/
def Empty : Prop := ∀ ρ ∈ allowed, ρ.n = ρ.t + 1 → ∀ (W : World ρ.n) r, answer (W := W) ⟨r, false⟩ = answer ⟨r, true⟩
/-- Both faces are steady. -/
def Steadies : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : Face (signer ρ W) => Φ.Steady
/-- An adversary has the same chance in the inner game on a face as in the inner game of Rime.Mldsa87.Model.Protocol, or
in its form on both hashes, once its calls are renamed. -/
def Renamed : Prop := ∀ (ρ : Row) (W : World ρ.n) c,
  (∀ B, (below (typed _) c).chance B = (Mldsa87.game (signer ρ W) c).chance ((toTyped ρ W).run B)) ∧ ∀ (C : Whole.Coding (signer ρ W)) whole B,
  (below (both C whole) c).chance B = (Wide.both C whole (Mldsa87.game _ c).last).chance ((toBoth C whole).run B)
/-- The layer down keeps bounds on gains and on oracle calls, and it makes at most two messages of a move. A renaming that
sends oracle calls to oracle calls and messages to messages keeps bounds on gains and on messages. -/
def Relayed : Prop := ∀ (ρ : Row) (W : World ρ.n),
  (∀ (O : Type) (Rep : O → Type) A (v : Gains) N, (v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft ((down ρ W Rep).run A)) ∧
    (Sends Sum.isLeft A N → Sends Sum.isLeft ((down ρ W Rep).run A) (2 * N)) ∧
    ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft ((down ρ W Rep).run A i) q) ∧
  ∀ (I Q Q' α : Type) (R : Q → Type) (R' : Q' → Type) e back (o : Q → Bool) (o' : Q' → Bool), (∀ y, o' (e y) = o y) →
    ∀ (A : I → Prog Q R α) (v : Gains) N, (v.Bounds o A → v.Bounds o' ((rename R' e back).run A)) ∧
      (Sends o A N → Sends o' ((rename R' e back).run A) N)
/-- The encoding w in the world that counts the runs of the party h. -/
def wire (h : Fin ρ.n) (w : Wire (setting ρ W)) : Wire (setting ρ (counting W h)) := ⟨w.suite, w.pre, w.vk, w.ek, w.ct, w.attempts⟩
/-- The adversary on both hashes, in the world that counts the runs of the party h. -/
def moved {w : Wire (setting ρ W)} {whole : Bool} (h : Fin ρ.n) (A : Player (both (code w) whole) (Output ρ W)) :
    Player (both (code (wire h w)) whole) (Output ρ (counting W h)) := move h A
/-- On both hashes, the win where some honest party kept the cap on runs has a chance of at most the sum, over the honest
parties h, of the wins where h kept it. The move to the world of h keeps Wired, the bounds on gains and the count of
moves. -/
def Least : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (w : Wire (setting ρ W)) whole (A : Player (both (code w) whole) (Output ρ W)),
  Wired w → (∀ x k weak, chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, chance x _ k False weak (moved h A)) ∧
  ∀ h, Wired (wire h w) ∧ (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (moved h A)) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (moved h A) N

section
variable (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
/-- The right side for the party h on typed oracles: the term for zero outputs, and the terms of the inner game at twice
the count of moves. -/
def onTyped (A : Player (typed (signer ρ W)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  zero W v N + termsMasked solvers C' y (claim weak) ld ((toTyped ρ W).run ((down ρ W _).run A)) v (2 * N)
/-- The right side for the party h on both hashes: a term for zero outputs, one use of hiding for streams of SHAKE128 that
run out, the terms of key generation, sessions and the ideal box, and the terms for inputs of FIPS 204's hash that
begin like Rime's prefixes. -/
def onBoth {w : Wire (setting ρ W)} {whole : Bool} (A : Player (both (code w) whole) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  zero W v N + Joined.terms w whole C' ld y (claim weak) ((toBoth (code w) whole).run ((down ρ W _).run A)) v (2 * N) 0
/-- The sum of these right sides over the honest parties. -/
def onFewest {w : Wire (setting ρ W)} {whole : Bool} (A : Player (both (code w) whole) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W.C, onBoth (W := counting W h) C' ld y weak (moved h A) v N
end

/-- A claim on the adversaries and gains that meet P, at each allowed row and choice, under Fit, Tests.Ok, Counts.Under
and a cap N on moves. It bounds the weak and the released win for the party h on each face. On both hashes it also
bounds the win where some honest party kept the cap on runs, by the sum onFewest. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  Bound.Each fun ρ W C' ld y => ∀ (x : Tests) (k : Counts) weak (v : Gains) N, x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance x (typed _) k False weak A ≤ onTyped C' ld y weak A v N) ∧
    ∀ w, Wired w → ∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (both (code w) whole) k False weak A ≤ onBoth C' ld y weak A v N ∧
      chance x (both (code w) whole) k True weak A ≤ onFewest C' ld y weak A v N
/-- The bounds for each program whose gains from oracle calls are at most v. Pos asks that four of the gains are not
negative. -/
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
/-- The bounds for a classical adversary with at most q oracle calls. -/
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bounds for a quantum adversary with q quantum calls in d layers and h classical calls. Its moves are classical,
and its chance is that of its shadow. -/
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = looks q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- The adversary that stops with the output d in place of an oracle call past the first qH. -/
def capped {Φ : Face (signer ρ W)} (k : Counts) (d : Output ρ W) (A : Player Φ (Output ρ W)) : Player Φ (Output ρ W) :=
  fun vk => Roster.Core.cut Sum.isLeft d (A vk) k.qH
/-- On both hashes, the win that counts the adversary's calls itself is at most the sum onFewest at the gains of qH
classical calls, for the adversary cut at that count. No other cap on oracle calls is asked. -/
def Printed : Prop := Bound.Each fun ρ W C' ld y => ∀ (x : Tests) (k : Counts) weak N, x.Ok ρ → k.Under W → ∀ w, Wired w →
  ∀ whole A d, Sends Sum.isLeft A N →
  printed x (both (code w) whole) k True weak A ≤ onFewest C' ld y weak (capped k d A) (Gains.counted k.qH) N
/-- The game answers an oracle call by one call of a random oracle, with no draw and no change of state. -/
def Host : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : Face (signer ρ W) => ∀ x k least weak o, ∃ (z : Φ.Z) (m : Φ.V z → Φ.Rep o),
  ∀ s, (game x Φ k least weak).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s)

/-- A quantum adversary of the forgery game on a face. -/
abbrev QuantumAdversary (Φ : Face (signer ρ W)) := _root_.Quantum.Attacker (Keys ρ W) (Φ.O ⊕ Move ρ W) (Replies Φ) (Output ρ W)
/-- The layers L run the adversary once, on the keys inp i, answer each of its calls and moves by the host from the state
s₀, and end by fin. The host is pointwise on oracle calls: it answers one by at most one call that o marks, draws
nothing for it and keeps its state. The layers make of a quantum adversary F the one whose tree is F's tree under the
same host (Hosted.tree), with F's registers, first vector, acts and counts. A call z goes to the call e z, and its
answer r is read back as back z r. If F writes each answer by a code, so does the new adversary. -/
def Lifted {Φ : Face (signer ρ W)} {I Q α : Type} {R : Q → Type} (o : Q → Bool) (e : Φ.O → Q) (back : (z : Φ.O) → R (e z) → Φ.Rep z)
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
  Lifted (Φ := typed (signer ρ W)) Call.isOra .ora (fun _ r => r) (fun A => (toTyped ρ W).run ((down ρ W _).run A)) ∧
  ∀ (w : Wire (setting ρ W)) whole,
  Lifted (Φ := both (code w) whole) (Wide.Ask.isOra Whole.Ask.isOra)
    (fun | .inl p => .x p | .inr y => .send (.hash (.o y)) fun _ h => by cases h) (fun | .inl _, r => r | .inr _, r => r)
    (fun A => (toBoth _ whole).run ((down ρ W _).run A)) ∧
  ∀ h, Lifted (Φ := both (code w) whole) Sum.isLeft .inl (fun _ r => r) (moved h)
/-- The steps from the forgery game to the inner game. -/
def Ties : Prop := Same ∧ Rare ∧ Empty ∧ Steadies ∧ Renamed ∧ Relayed ∧ Least
/-- The claims together. -/
def Claims : Prop := Ties ∧ Bound ∧ Counted ∧ Quantum ∧ Printed ∧ Host ∧ Lifts
end Rime.Mldsa87.MaskedForm.Model
