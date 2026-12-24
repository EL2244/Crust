import Rime.Proof.Core.Spec
import Rime.Proof.ExpandA.Spec
import Rime.Proof.Game.Down
/-! # Rime: the claims on the forgery game, for any gains

Same ties the forgery game with both switches on to the inner game, with no loss. Rare pays for the four checks on
zero outputs, and Least for the choice of the honest party with the fewest runs. Bound, Counted and Quantum give the
bounds on three faces of the oracles. Printed bounds the win that counts the adversary's calls itself. All rows are
covered once the check on empty deals is on. The right sides are not the terms of proofs/rime.md, and neither form
implies the other. -/
open Rime.Encoding Rime.Whole
noncomputable section
namespace Rime.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n}

def Drawless {Z β : Type} {V : Z → Type} : Prog Z V β → Prop
  | .ret _ => True | .draw .. => False | .ask _ f => ∀ r, Drawless (f r)
def Face.Steady {G : Setting} {T : Signer G} (Φ : Face T) : Prop :=
  (∀ z, Countable (Φ.V z)) ∧ (∀ o, Drawless (Φ.shown o)) ∧ ∀ z, Drawless (Φ.text z)
def Counts.Under (k : Counts) (W : World ρ.n) : Prop :=
  k.qRun ≤ W.qRun ∧ k.qG ≤ W.qG ∧ 2 * k.qOff + 1 ≤ W.qOff ∧ k.qC ≤ W.qC ∧ k.qS ≤ W.qS
def Sound (W : World ρ.n) : Prop :=
  ∀ y c m rnd s, W.identity.sign (W.identity.gen y).2 c m rnd = some s → W.identity.verify (W.identity.gen y).1 c m s
def Tests.Ok (x : Tests) (ρ : Row) : Prop := x.emptyDeals ∨ ρ.n = ρ.t + 1
abbrev code (w : Wire (setting ρ W)) := codeMasked w
def Wired (w : Wire (setting ρ W)) : Prop := WiredMasked w
def Faces (P : Face (signer ρ W) → Prop) : Prop :=
  P (typed _) ∧ ∀ w, Wired w → (∀ whole, P (bytes (code w) whole)) ∧ P (both (code w))

def Same : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (Φ : Face (signer ρ W)) (k : Counts) weak (A : Player Φ (Output ρ W)),
  Φ.Steady → Sound W → k.Under W →
  chance ⟨true, true⟩ Φ k False weak A ≤ (below Φ (claim weak)).chance ((down ρ W Φ.Rep).run A)
def zero (W : World ρ.n) (v : Gains) (N : ℕ) : ℝ := max 0 (v.search 1 (calls (setting ρ W) (Share.work ρ) N) (1 / 2 ^ 256))
def Rare : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Faces fun Φ : Face (signer ρ W) => ∀ e k least weak A (v : Gains) N,
  v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
  chance ⟨false, e⟩ Φ k least weak A ≤ chance ⟨true, e⟩ Φ k least weak A + zero W v N
def Empty : Prop := ∀ ρ ∈ allowed, ρ.n = ρ.t + 1 → ∀ (W : World ρ.n) r, answer (W := W) ⟨r, false⟩ = answer ⟨r, true⟩
def Steadies : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : Face (signer ρ W) => Φ.Steady
def Renamed : Prop := ∀ (ρ : Row) (W : World ρ.n) c,
  (∀ B, (below (typed _) c).chance B = (Rime.game (signer ρ W) c).chance ((toTyped ρ W).run B)) ∧ ∀ C : Whole.Coding (signer ρ W),
  (∀ whole B, (below (bytes C whole) c).chance B = (Whole.game C whole (Rime.game _ c).last).chance ((toBytes C whole).run B)) ∧
  ∀ B, (below (both C) c).chance B = (Wide.both C (Rime.game _ c).last).chance ((toBoth C).run B)
def Relayed : Prop := ∀ (ρ : Row) (W : World ρ.n),
  (∀ (O : Type) (Rep : O → Type) A (v : Gains) N, (v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft ((down ρ W Rep).run A)) ∧
    (Sends Sum.isLeft A N → Sends Sum.isLeft ((down ρ W Rep).run A) (2 * N)) ∧
    ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft ((down ρ W Rep).run A i) q) ∧
  ∀ (I Q Q' α : Type) (R : Q → Type) (R' : Q' → Type) e back (o : Q → Bool) (o' : Q' → Bool), (∀ y, o' (e y) = o y) →
    ∀ (A : I → Prog Q R α) (v : Gains) N, (v.Bounds o A → v.Bounds o' ((rename R' e back).run A)) ∧
      (Sends o A N → Sends o' ((rename R' e back).run A) N)
def wire (h : Fin ρ.n) (w : Wire (setting ρ W)) : Wire (setting ρ (counting W h)) := ⟨w.suite, w.pre, w.vk, w.ek, w.ct, w.attempts⟩
def moved {w : Wire (setting ρ W)} (h : Fin ρ.n) (A : Player (both (code w)) (Output ρ W)) :
    Player (both (code (wire h w))) (Output ρ (counting W h)) := move h A
def Least : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (w : Wire (setting ρ W)) (A : Player (both (code w)) (Output ρ W)), Wired w →
  (∀ x k weak, chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, chance x _ k False weak (moved h A)) ∧
  ∀ h, Wired (wire h w) ∧ (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (moved h A)) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (moved h A) N

section
variable (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
def onTyped (A : Player (typed (signer ρ W)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  zero W v N + termsMasked solvers C' y (claim weak) ld ((toTyped ρ W).run ((down ρ W _).run A)) v (2 * N)
def onBytes {w : Wire (setting ρ W)} {whole : Bool} (A : Player (bytes (code w) whole) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  let B := (Whole.toTyped (code w) whole).run ((toBytes (code w) whole).run ((down ρ W _).run A))
  let u := v.under (Whole.weight whole) 0
  zero W v N + (termsMasked solvers C' y (claim weak) ld B u (2 * N) + Whole.heading B u (2 * calls (setting ρ W) (Share.work ρ) (2 * N)))
/-- The right side for the party h on both hashes: a term for zero outputs, one use of hiding for streams of SHAKE128 that
run out, the terms of key generation, sessions and the ideal box, and the terms for inputs of FIPS 204's hash that
begin like Rime's prefixes. -/
def onBoth {w : Wire (setting ρ W)} (A : Player (both (code w)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  let B := (Wide.toWide (code w)).run ((toBoth (code w)).run ((down ρ W _).run A)); let n := calls (setting ρ W) (Share.work ρ) (2 * N)
  zero W v N + Wide.hidden v (30 * n) (Wide.whole _ (Share.work ρ) C' ld (masked C' y) (claim weak) B v (2 * N) +
    Whole.heading ((Wide.toMat _).run B) (v.under (· + 1) 0) (2 * n))
/-- The sum of these right sides over the honest parties. -/
def onFewest {w : Wire (setting ρ W)} (A : Player (both (code w)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W.C, onBoth (W := counting W h) C' ld y weak (moved h A) v N
end

def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachMasked fun ρ W C' ld y => ∀ (x : Tests) (k : Counts) weak (v : Gains) N, x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance x (typed _) k False weak A ≤ onTyped C' ld y weak A v N) ∧
    ∀ w, Wired w → (∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (bytes (code w) whole) k False weak A ≤ onBytes C' ld y weak A v N) ∧
    ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance x (both (code w)) k False weak A ≤ onBoth C' ld y weak A v N ∧
      chance x (both (code w)) k True weak A ≤ onFewest C' ld y weak A v N
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
def capped {Φ : Face (signer ρ W)} (k : Counts) (d : Output ρ W) (A : Player Φ (Output ρ W)) : Player Φ (Output ρ W) :=
  fun vk => Roster.Core.cut Sum.isLeft d (A vk) k.qH
def Printed : Prop := EachMasked fun ρ W C' ld y => ∀ (x : Tests) (k : Counts) weak N, x.Ok ρ → k.Under W → ∀ w, Wired w →
  ∀ A d, Sends Sum.isLeft A N →
  printed x (both (code w)) k True weak A ≤ onFewest C' ld y weak (capped k d A) (Gains.counted k.qH) N
/-- The game answers an oracle call by one call of a random oracle, with no draw and no change of state. -/
def Host : Prop := ∀ (ρ : Row) (W : World ρ.n), Faces fun Φ : Face (signer ρ W) => ∀ x k least weak o, ∃ (z : Φ.Z) (m : Φ.V z → Φ.Rep o),
  ∀ s, (game x Φ k least weak).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s)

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
    let F' : _root_.Quantum.Attacker I Q R α := ⟨F.S, F.start, fun i => Hosted.tree host fin (F.tree (inp i)) s₀⟩
    F'.shadow = L F.shadow ∧ F'.Caps o 1 q d h ∧ ∀ enc enc', (∀ z r, enc' (e z) r = enc (.inl z) (back z r)) →
      F.Usual Sum.isLeft enc q d h → F'.Usual o enc' q d h
/-- The layers from the forgery game to the inner games, and the move to the party h, meet Lifted: each makes of a quantum
adversary the one whose tree is the adversary's tree under the layers' host, which is pointwise on oracle calls, with
the same registers, first vector, acts and counts. -/
def Lifts : Prop := ∀ (ρ : Row) (W : World ρ.n),
  Lifted (Φ := typed (signer ρ W)) Call.isOra .ora (fun _ r => r) (fun A => (toTyped ρ W).run ((down ρ W _).run A)) ∧
  ∀ w : Wire (setting ρ W), (∀ whole, Lifted (Φ := bytes (code w) whole) Whole.Ask.isOra .hash (fun _ r => r)
    fun A => (toBytes _ whole).run ((down ρ W _).run A)) ∧
  Lifted (Φ := both (code w)) (Wide.Ask.isOra Whole.Ask.isOra)
    (fun | .inl p => .x p | .inr y => .send (.hash (.o y)) fun _ h => by cases h) (fun | .inl _, r => r | .inr _, r => r)
    (fun A => (toBoth _).run ((down ρ W _).run A)) ∧
  ∀ h, Lifted (Φ := both (code w)) Sum.isLeft .inl (fun _ r => r) (moved h)
def Ties : Prop := Same ∧ Rare ∧ Empty ∧ Steadies ∧ Renamed ∧ Relayed ∧ Least
def Claims : Prop := Ties ∧ Bound ∧ Counted ∧ Quantum ∧ Printed ∧ Host ∧ Lifts
end Rime.Model
