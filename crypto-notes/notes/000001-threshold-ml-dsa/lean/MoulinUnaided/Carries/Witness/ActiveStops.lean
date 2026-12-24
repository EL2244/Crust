import MoulinUnaided.Carries.Statement.Active
import MoulinUnaided.Carries.Witness.WholePlay
import MoulinUnaided.Witness.ActiveStops
/-! # A changed ciphertext stops a key generation or a resharing

The network runs the exchange of two honest parties for one session. It hands `j` the ciphertext that `i` sent, and it hands `i` the value of a map
`f` at the ciphertext that `j` sent. Then it makes any moves, under the watcher of `EngineCut`, and its word is whether `i` went on in this session.
On the true ciphertext a key generation goes on with a positive chance. On a changed or crossed one no network makes it go on, but for guesses and
the terms of the keys. The
positive chance has no size, so the two claims show no gap. The map that changes a ciphertext is fixed before the keys, so the network does not encapsulate this one itself, and the
control speaks of the party with the changed ciphertext alone.
Each definition repeats the one whose name lacks the last letter `C`. No claim says that a carry on these paths is other than 0. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Played
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools closedC)
open OneKey.Played (G₃ trio caps limits made MovesC resourceC inEngineC)
open EngineWire (Limits)
open EngineWire.Played (sessionC nonces)
open EngineWire.Apart.Witness (Noted)
open IdealSigner (Oracle)

section
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  (s : EngineWire.Name (Z.setup C R)) (i j : Fin Z.n)
/-- The goal that reads the adversary's word alone. -/
def saidC : Goal (heardC Q T L n).onBoard Prop := fun a _ => pure a
/-- The watcher notes the moves in the engine that the game answers. -/
def notedC : (y : Move (Real (closedC Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X) →
    Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) y → Noted (Z.setup C R) → Noted (Z.setup C R)
  | .inl (.ideal _ (.inl (.engine y))), r, w => r.join.elim w (w.note i s y)
  | _, _, w => w
/-- Party `i` encapsulates in slot `a` and party `j` in slot `b`. Then `A` moves. -/
def alteringC (f : κ.CT → κ.CT) (a b : Fin σ.n) (A : PlayerC Q T L n κ σ X α) : PlayerC Q T L n κ σ X Prop := fun x =>
  let e : (plan T).S := (s, min i j, max i j)
  .ask (.inr (.inl (.send a))) fun c => .ask (.inr (.inl (.send b))) fun c' => .ask (.inr (.inr ((e, i < j), b, σ.host a, c))) fun _ =>
    .ask (.inr (.inr ((e, j < i), a, σ.host b, f c'))) fun _ =>
      (·.2.went) <$> (A x).serve (fun y w => .ask y fun r => .ret (r, notedC s i y r w)) .init
/-- The network hands `i` the ciphertext of a third slot `e`, such as an honest one of another session. It gives up if this is the true one. -/
def crossingC (e a b : Fin σ.n) (A : PlayerC Q T L n κ σ X α) : PlayerC Q T L n κ σ X Prop := fun x =>
  .ask (.inr (.inl (.send b))) fun c => .ask (.inr (.inl (.send e))) fun c' =>
    if c' = c then pure False else alteringC s i j (fun y => if y = c' then c else c') a b A x
end
/-- **Control.** If the ciphertext is changed or crossed, `i` goes on with at most the chance of the guesses, of a collision of hashed inputs and of the terms
of the keys. This holds for any two honest parties that make a key in the session, and for any network. -/
def StopsC : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  [Fintype K₀] [Inhabited K₀] party F₀ (Ψ : MadeKeys.Storing T) (A : PlayerC Q T L n κ σ X α) k t m w p d (s : EngineWire.Name (Z.setup C R)) i j a b x₀ B,
  BoundedC A k t m w p d → Z.Ok C → Injective party → j ∈ (s.1.old ∪ s.1.new).erase i \ (Z.setup C R).C → EngineWire.keyOf s i j = .inr s →
  party (σ.host a) = j → party (σ.host b) = i → (∃ f, (∀ c, f c ≠ c) ∧ B = alteringC s i j f a b A) ∨ (∃ e, B = crossingC s i j e a b A) →
  let D := gameC saidC B; let E := Env.random Oracle.law
  chanceC party F₀ Ψ saidC B ≤ EngineWire.guesses T.engine m (w + p) + 1 / 2 ^ 149 + (t + 256 * m) / 2 ^ 256 +
    collision E (fun x => pure (flat T x)) (Crossed.toClash (flat T) (Crossed.apart (Crossed.judged party F₀ D)) x₀) +
    Crossed.faults κ σ + Crossed.terms party F₀ Ψ.prf (flat T) D E
/-- The relay of `WholePlay` in the engine's rounds of the key generation. -/
def generatingC (T : Tools G₃) : MovesC T Unit := do
  let some s ← resourceC (.inl .crs) | pure ()
  let _ ← (sessionC T.wider made 0 s (rules 4) 21 fun _ => (⟨0, keyOf 0 0, 0, 0⟩ : Entry)).via inEngineC
/-- **On the true ciphertext the same key generation goes on** at party 0 with a positive chance, if the KEM fails with a chance below one half. The goal is
that of the control, which a second answered reply already meets. -/
def GoesC : Prop := ∀ T (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b,
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 → 0 < chanceC (Q := caps) (L := limits) (n := 4) party F₀ Ψ saidC
    (alteringC (made, nonces made 0) (0 : Fin 3) (1 : Fin 3) id a b fun _ => (generatingC T).via fun y => .ask (.inl y) .ret)
/-- **This relay meets the premises of `Stops`** on the session and the counts, and a KEM with two ciphertexts has a map that changes each one.
`Meets` gives the members, a layout and a KEM. -/
def SuitsC : Prop := (1 : Fin 3) ∈ (made.old ∪ made.new).erase 0 \ G₃.C ∧
  EngineWire.keyOf (G := G₃) (made, nonces made 0) 0 1 = .inr (made, nonces made 0) ∧ ∀ T (K₀ X : Type) (κ : Capsule K₀) (σ : Slots),
  BoundedC (κ := κ) (σ := σ) (X := X) (fun _ => (generatingC T).via fun y => .ask (.inl y) .ret) 0 0 70 264 264 0 ∧
  ∀ c₀ c₁ : κ.CT, c₀ ≠ c₁ → ∃ f : κ.CT → κ.CT, ∀ c, f c ≠ c
end MoulinUnaided.Active.Played
