import MoulinUnaided.Statement.Wire
import Common.Channels.Statement.Prf
import Common.Channels.Statement.Exchanged
/-! # Unaided Moulin on real messages, down to a PRF under one key and a KEM

`OnWire` ends at the PRF under many keys, and it takes the key of each honest pair as ideal. Here the first term is split into one
term for each key, and the keys come from two encapsulations for each pair, as in `Common/Channels/Statement/Keys`. The two halves
of a key add in any group on 32 bytes, exclusive or among them. The solvers draw their tables as they read them, and they draw
one key pair for each host and one ciphertext for each slot at the start. No claim here counts their calls, and slots, oracle calls and decapsulations have no cap. The terms under one key number up to `1280 n`, which is `2^82.3` at `2^72` steps, since a party with no run reads under a new key for each session that the coordinator names. At `2^-76` a key their sum passes 1 there, and with no such read it is about `2^-38.7` at `2^22` resharings.

*Left out*, beside what `Wire` lists: the step from changed ciphertexts to a failed echo, since the keys of honest pairs rest on
ciphertexts delivered as sent, and keys that the PRF derives from the key of an earlier session. The map from handles
to slots is fixed before the game, and a handle that names no slot keeps an ideal key. In `Exchanges` the adversary starts each
exchange as the game goes. *Differences:* both parties read the key that the sender of the slot derives, the context names a slot, and its type keeps a corrupt
sender apart from an honest pair. No witness reads a stream under an exchanged key in this game. -/
noncomputable section
namespace MoulinUnaided
open Classical Common Common.Threshold Common.Channels Moulin Finset
open IdealSigner (Oracle)

/-- The advantages of the solvers for the first `k` keys that `D` uses. A solver for a key that `D` never reaches gains nothing. -/
def oneKey {O H K X Y : Type} {RO : O → Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (E : Env O RO) (F : K → X → Y)
    (D : Prog (O ⊕ H × X) (Two RO fun _ => Y) Prop) (k : ℕ) : ℝ := ∑ m ∈ range k, prf E (fun k x => pure (F k x)) (toOneKey F m D)

/-! ## Keys from two encapsulations, for any protocol -/
section
variable {τ : Types} [LinearOrder τ.Id] {O K₀ X α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  {κ : Capsule K₀} {σ : Slots}
/-- An adversary on real messages that may also ask the public side of the exchange of keys. -/
abbrev Keyed (P : Protocol τ O RO ρ) (Γ : Suite ρ) (κ : Capsule K₀) (σ : Slots) (X α : Type) := τ.Pub × (τ.Id → Option (Real P Γ).State) →
  Prog (Move (Real P Γ) ⊕ Public κ σ X) (Two Move.Reply (Public.Ans κ σ Γ.K)) α
/-- The real game, with the streams of honest pairs and the public side of the exchange left open as calls. -/
def openKeyed (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) (A : Keyed P Γ κ σ X α) : OpenGame O RO κ σ X Γ :=
  (wired (ora := fun x => .ask (.inl (.inl x)) .ret) (src := ⟨Unit, (), fun h x _ => .ask (.inr (h, x)) fun y => .ret (y, ())⟩) M).game
    C win.onWire fun w => (A w).via fun
      | .inl x => carry x
      | .inr y => .ask (.oracle (.inl (.inr y))) .ret
variable [AddCommGroup Γ.K] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ X → Γ.K)
/-- The public side of the ideal exchange on the drawn keys and ciphertexts `w`. Other calls pass on. -/
def publicSide {Q : Type} {R : Q → Type} (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) : (y : Q ⊕ Public κ σ X) →
    Origins κ σ X Γ.K → Prog Q R (Two R (Public.Ans κ σ Γ.K) y × Origins κ σ X Γ.K)
  | .inl y, T => (·, T) <$> call y
  | .inr .keys, T => pure (fun j => (w.1 j).1, T)
  | .inr (.send s), T => pure ((w.2 s).1, T)
  | .inr (.half j c x), T => byOrigin F₀ (fun s => (w.2 s).1) (fun j => (w.1 j).2) (.inr (.half j c x)) T
/-- The adversary against ideal pair keys that runs this public side itself. -/
def alone (A : Keyed P Γ κ σ X α) : Adversary (Real P Γ) α := fun w => do
  Prod.fst <$> (A w).serve (publicSide F₀ (← sample drawAll)) fun _ => none
end

/-! ## Claims -/
variable (f : Functions) (Q : Caps) (C : Finset ℕ)
/-- The adversary makes `n` steps and `2^180` calls of the hash of commitments at most. -/
def Steps (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ)) (n : ℕ) : Prop := n ≤ 2 ^ 72 ∧
  (∀ w, (A w).Calls (· matches .step ..) n) ∧ ∀ w, (A w).Calls (· matches .ideal _ (.inr (.G ..))) (2 ^ 180)
/-- What real messages cost, with one term for each key of an honest pair. A step reads 1,280 streams at most. -/
def wireTerms (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ)) (n : ℕ) : ℝ :=
  oneKey (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f Q C A)) (1280 * n) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (toHash f Q C A) + 1 / 2 ^ 149
/-- **A forger on real messages gives one over the board**, or a solver against the PRF under one key or against the hash. -/
def WireOneKey : Prop := ∀ f Q C A n, Steps f Q A n → wireForgery f Q C A ≤ forgery Q C (simulator 2 A) + wireTerms f Q C A n
section
variable {K₀ X : Type} [Fintype K₀] [Inhabited K₀] [AddCommGroup (Octets 32)] {κ : Capsule K₀} {σ : Slots}
  (F₀ : K₀ → Half κ σ X → Octets 32) (slot : (suite f).Handle → Option (Fin σ.n)) (A : Keyed (protocol Q) (suite f) κ σ X (Forgery τ))
/-- The real game as the network of the exchange. The key of a handle is that of its slot. -/
def network : Network κ σ Oracle Oracle.Answer X (Octets 32) := exchanged (τ := τ) (Γ := suite f) slot
  (openKeyed (model Q) C (onLog ((model Q).unanswered 4) (fun _ => .init, (.empty, 0), .init _)) A)
/-- The chance of a forgery on real messages under exchanged keys, in the notion of `forgery`. -/
def keyedForgery : ℝ := (Env.random Oracle.law).Pr (realKeys F₀ (network f Q C slot A))
/-- What the exchange costs for each slot: a failure of decapsulation, IND-CCA of the KEM, and the PRF under one key. -/
def keyTerms : ℝ := let E := Env.random Oracle.law; let N := network f Q C slot A
  σ.n * κ.failure + ∑ m, κ.kem.cca E (toCca F₀ N m) + oneKey E F₀ (toPrfOfSlots F₀ N) σ.n
end
/-- **A forger under exchanged keys gives one under ideal keys**, to which the claims of `Wire` apply, and so one over the board.
Distinct handles name distinct pairs of slots. `ExchangedMoves` gives the counts of moves that `WireSecure` asks for. -/
def WireExchanged : Prop := ∀ f Q C (K₀ X : Type) [Fintype K₀] [Inhabited K₀] [AddCommGroup (Octets 32)] (κ : Capsule K₀) (σ : Slots)
  (F₀ : K₀ → Half κ σ X → Octets 32) (slot : (suite f).Handle → Option (Fin σ.n)) (A : Keyed (protocol Q) (suite f) κ σ X (Forgery τ)),
  (∀ h h', ∀ s ∈ slot h, ∀ s' ∈ slot h', min s (σ.back s) = min s' (σ.back s') → h = h') →
  let B := alone (τ := τ) (Γ := suite f) F₀ A
  keyedForgery f Q C F₀ slot A ≤ wireForgery f Q C B + keyTerms f Q C F₀ slot A ∧ ∀ n, n ≤ 2 ^ 72 →
    (∀ w, (A w).Calls (· matches .inl (.step ..)) n) → (∀ w, (A w).Calls (· matches .inl (.ideal _ (.inr (.G ..)))) (2 ^ 180)) →
    Steps f Q B n ∧ keyedForgery f Q C F₀ slot A ≤ forgery Q C (simulator 2 B) + wireTerms f Q C B n + keyTerms f Q C F₀ slot A
end MoulinUnaided
