import MoulinUnaided.Statement.OneKey
import MoulinUnaided.Statement.KeyChain
/-! # Unaided Moulin on real messages, with the keys of pairs made by a KEM and the PRF

The game of `OneKey`, where the keys of honest pairs are made. The key of a pair comes from two encapsulations, one to the KEM key of
each membership, on a context with the task, the pair and both ciphertexts. The stored key is the PRF under it at the label that
names the pair and the session. These keys serve the engine's rounds and the later rounds.

*Less than the protocol gives the adversary,* as `KeyChain` lists it: both ciphertexts arrive as sent, both parties hold one key,
exchanges use encapsulations that are laid out for each membership before the game, and a run is lost if it needs more or reads under a key that no exchange has made. Sessions
share encapsulations only in pairs and on one task, so a network that reroutes honest ciphertexts between tasks, runs or pairs is left out. A run
is also lost if two names read one input under one key. By `OneKey.OneHandle` such a run holds a collision of the hash, which no term
prices. KEM keys are known from the start, and the context holds the task whole and not its hash, with a mark for a corrupt sender that the specification does
not have. All else is as `OneKey` lists it.
`Active` has the claims for an active network, with a key for each party, a term for that collision and one key for each encapsulation.

*Sizes.* A pair uses two encapsulations in a session. If the number for each membership is known ahead, `2^22` sessions of 256 parties
need fewer than `2^38`, and a layout for any schedule over `2^29` memberships has `2^59`. The cap on tries binds the first honest party
alone, so runs within the caps can ask for more, and these are lost. The bound loses that factor on IND-CCA and on failures,
38 or 59 bits, and it gives no number for equal ciphertexts. Read key by key (`KeyChain.Counts`), a search with `2^180` evaluations gives
the first two terms for the PRF `2^-37` and `2^-16` at these two sizes. The third has a key for each start of an exchange. No premise
caps the starts, and runs within the caps can read about `2^69` stored keys, which gives `2^-7`. Read under many keys, the three terms
give about `2^-74`, since an input serves one key, but no claim states that step. -/
noncomputable section
namespace MoulinUnaided.MadeKeys
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.OneKey
open Moulin.Engine (Piece)
open EngineWire (Limits)
open IdealSigner (Oracle)

/-- The game `Model.game` for an adversary with further calls, which are left open. -/
def beside {τ : Types} {O X α : Type} {RO : O → Type} {RX : X → Type} {S : Scheme τ O RO} (M : Model S) (C : Finset τ.Id) (win : Goal S α)
    (A : τ.Pub × (τ.Id → Option S.State) → Prog (Move S ⊕ X) (Two Move.Reply RX) α) : Prog (O ⊕ X) (Two RO RX) Prop := do
  let (pub, state, shared) ← S.setup.via fun y => .ask (.inl y) .ret
  let (a, g) ← (A (pub, fun i => if i ∈ C then some (state i) else none)).serve
    (fun | .inl x, g => (M.answer x g).via fun y => .ask (.inl y) .ret | .inr y, g => .ask (.inr y) fun r => .ret (r, g))
    ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩
  (win a g).via fun y => .ask (.inl y) .ret
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) {L : Limits} {n : ℕ} {α K₀ X : Type}
/-- A session of a pair is a name and the pair, and its origin drops the nonces. A stored share points to the session that its number
names. -/
@[reducible] def plan : KeyChain.Plan where
  H := PairKey T
  S := EngineWire.Name (Z.setup C R) × Fin Z.n × Fin Z.n
  Org := Job Z C R × Fin Z.n × Fin Z.n
  Id := Fin Z.n
  Lab := Fin Z.n × Fin Z.n × Piece
  root | .inl (.inr s, p) => some ((s, p), false) | .inl (.inl (_, no), p) => some ((T.name no, p), true) | .inr _ => none
  origin s := (s.1.1, s.2)
  ends o := o.2
  label s := (s.2.1, s.2.2, T.hash (.inl (.inl (.inl s.1))))
/-- The PRF of `T` with one more label, whose stream is read as a key. -/
structure Storing where
  (prf : Octets 32 → (Early (Z.setup C R) ⊕ Late) ⊕ (plan T).Lab → Stream × Octets 32) (agrees : ∀ k x, (prf k (.inl x)).1 = T.prf k x)
variable (Q L n) (κ : Capsule K₀) (σ : Slots)
/-- An adversary that also starts exchanges and reads their public side. -/
abbrev Starting (X α : Type) := τ.Pub × (ℕ → Option (Real (closed Q T L n) T.suite).State) →
  Prog (Move (Real (closed Q T L n) T.suite) ⊕ KeyChain.Asks (plan T) κ σ X) (Two Move.Reply (KeyChain.Asks.Ans (plan T) κ σ X (Octets 32))) α
variable {Q T L n κ σ}
/-- The game of `OneKey`, with these calls and all streams left open. -/
def game (win : Goal (opened Q T L n).onBoard α) (A : Starting Q T L n κ σ X α) :
    KeyChain.Reader (plan T) κ σ Oracle Oracle.Answer X (Octets 32) (Early (Z.setup C R) ⊕ Late) Stream :=
  (beside (RO := Two (Ora.Ans _) fun _ : T.suite.Handle × T.suite.Input => T.suite.Stream) (wired (τ := τ) (Γ := T.suite)
    (ora := fun x => .ask (.inl x) .ret) (src := ⟨Unit, (), fun h x _ => .ask (.inr (h, x)) fun y => .ret (y, ())⟩) (board Q T L n))
    C (logged win).onWire fun w => (A w).via fun
      | .inl x => ((up x).via (carry (τ := τ))).via fun y => .ask (.inl y) .ret
      | .inr y => .ask (.inr y) .ret).via fun
    | .inl y => (merged T y).via fun | .inl z => .ask (.inl (.inl z)) .ret | .inr z => .ask (.inr z) .ret
    | .inr y => .ask (.inl (.inr y)) .ret
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T)
instance : Inhabited Stream := ⟨(((default, 0), 0), 0, 0, default)⟩
def chance (win : Goal (opened Q T L n).onBoard α) (A : Starting Q T L n κ σ X α) : ℝ :=
  KeyChain.chance party F₀ Ψ.prf (game win A) (.random Oracle.law)
variable (A : Starting Q T L n κ σ X (Forgery τ))
/-- **The chance of a forgery on real messages under made keys**, and what the keys cost. -/
def forgery : ℝ := chance party F₀ Ψ ((board Q T L n).unanswered 4) A
def keyTerms : ℝ := KeyChain.faults κ σ + KeyChain.terms party F₀ Ψ.prf (game ((board Q T L n).unanswered 4) A) (.random Oracle.law)
def passing (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) : (y : Move (Real (closed Q T L n) T.suite) ⊕ KeyChain.Asks (plan T) κ σ X) →
    Origins κ σ (KeyChain.Context (plan T) κ σ X) (Octets 32) → Prog (Move (Real (closed Q T L n) T.suite)) Move.Reply
      (Two Move.Reply (KeyChain.Asks.Ans (plan T) κ σ X (Octets 32)) y × Origins κ σ (KeyChain.Context (plan T) κ σ X) (Octets 32))
  | .inl y, U => (·, U) <$> call y
  | .inr (.inl y), U => KeyChain.publicSide F₀ w y U
  | .inr (.inr _), U => pure ((), U)
/-- The adversary of `OneKey` that runs the public side of the ideal exchange itself and passes its moves on. -/
def alone : Player Q T L n (Forgery τ) := fun x => do Prod.fst <$> (A x).serve (passing F₀ (← sample drawAll)) fun _ => none
abbrev Always (p : ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ),
    (forgery keyTerms : ℝ) → (alone : Player Q T L n (Forgery τ)) → Prop) : Prop :=
  ∀ Q Z C R T L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] party F₀ Ψ
    (A : Starting Q T L n κ σ X (Forgery τ)), p Q Z C R T L n (forgery party F₀ Ψ A) (keyTerms party F₀ Ψ A) (alone F₀ A)

/-- **A forger under made keys gives one in the game of `OneKey` on a random function.** -/
def ToRandom : Prop := Always fun _ _ _ _ _ _ _ forgery keyTerms B => forgery ≤ random B + keyTerms
/-- That forger makes the same moves. -/
def SameMoves : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀]
  [Inhabited K₀] F₀ (A : Starting Q T L n κ σ X (Forgery τ)) (o : Move (Real (closed Q T L n) T.suite) → Bool) m,
  (∀ x, (A x).Calls (Sum.elim o fun _ => false) m) → ∀ x, (alone F₀ A x).Calls o m
/-- **And so solvers for the KEM, the PRF, the hash, the engine's LWE problems and ML-DSA-65's own problems.** -/
def Secure : Prop := Always fun Q Z C _ _ _ _ forgery keyTerms B => ∀ k s m w p α, OneKey.Bounded B k s m w p → Z.Ok C → Q.names = 1 →
  IdealSigner.Range Q.signer α → k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256 → let D := reduction Q C (reduce B); let M := 5 * s + 2 * m
  let bound (signer : ℝ) := OneKey.total B m (w + p) (signer + Q.extra k M) + keyTerms
  forgery ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  forgery ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k M / 2 ^ 512))
/-- **In numbers**, at the caps of `OneKey.Figure`. The terms of the keys stay outside the figure. -/
def Figure : Prop := Always fun Q Z C _ _ L n forgery keyTerms B => ∀ k s m w p, OneKey.Bounded B k s m w p → Z.Ok C →
  AtCaps Q Z L n k m w p → let D := reduction Q C (reduce B)
  forgery ≤ keyTerms + lattices B + collisions B + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 68 ∧
  forgery ≤ keyTerms + lattices B + collisions B + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ) + 1 / 2 ^ 68
end MoulinUnaided.MadeKeys
