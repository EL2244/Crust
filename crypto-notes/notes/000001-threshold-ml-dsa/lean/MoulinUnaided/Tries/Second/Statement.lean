import MoulinUnaided.Tries.Statement
import MoulinUnaided.Witness.WholePlay
/-! # A second try of key generation can make the attacked key

Three parties at `T = 2`, of which party 2 is corrupt, as in `WholePlay`. The forger runs a key generation on the engine past its final check and drops it.
It then runs a second one, opens its key and bets that `t₁ = 0`. Each try has keys of its own, from two encapsulations. With two tries the chance is positive
along one path, which shows that each step can run in turn and nothing on how often. With one try the same forger never wins. On the path the key and the matrix are 0 and
the hash is constant. Not played: later rounds of the first try, two keys that are both made, and a batch or a signature under the second key. -/
noncomputable section
namespace MoulinUnaided.Active.Tries.Second
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools closed AtCaps)
open OneKey.Played (G₃ trio caps limits made Moves Net oracle resource inEngine need keygen mine)
open EngineWire.Played (nonces)
open Moulin.Engine (Piece)
open IdealSigner (Oracle)

/-- The limits of `WholePlay`, with two starts of key generation. -/
def twice : EngineWire.Limits := ⟨0, 2⟩
variable (T : Tools G₃) (num : EngineWire.Name G₃ → Piece → ℕ) {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
/-- The number codes the name of the session. -/
def Codes : Prop := ∀ s d, T.name (num s d) = s
/-- A key generation on the engine, whose honest runs have the numbers from `o`. It gives the number and what party 2 holds. -/
def attempt (s : Moulin.Engine.Crs G₃) (o : ℕ) : Net T (ℕ × Fetched) := do
  let (passed, k, d, _) ← OptionT.lift
    ((EngineWire.Played.session T.wider made o s (rules 4) 21 fun d => (⟨num (made, nonces made o) d, keyOf 0 0, 0, 0⟩ : Entry)).via inEngine)
  need passed
  pure (num (made, nonces made o) d, mine s (k 2))
/-- Two tries on the engine, and the rounds that open the second key. -/
def opening : Net T Key := do
  let s ← OptionT.mk (resource (.inl .crs))
  let _ ← attempt T num s 0
  let (sid, me) ← attempt T num s 2
  keygen sid me
/-- The bet of the forger of `WholePlay`, on the second key. -/
def forger (msg : Bytes) : Moves T (Forgery τ) := do
  let key := (← (opening T num).run).getD (keyOf 0 0)
  let A ← oracle (.expandA key.1)
  let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨⟨key, OneKey.Played.com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩
variable {T}
/-- The same move under the limits `twice`. -/
def recast : (x : Move (Real (closed caps T limits 4) T.suite)) → Prog (Move (Real (closed caps T twice 4) T.suite) ⊕ Crossed.Asks (plan T) κ σ X)
    (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) x.Reply
  | .oracle z => .ask (.inl (.oracle z)) .ret
  | .step i k x => .ask (.inl (.step i k x)) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.inl (.ideal c x)) .ret
/-- For the try with runs from `o`, party 0 encapsulates in slot `a` and party 1 in slot `b`, and each gets the ciphertext of the other. -/
def hand (o : ℕ) (a b : Fin σ.n) : Prog (Move (Real (closed caps T twice 4) T.suite) ⊕ Crossed.Asks (plan T) κ σ X)
    (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) Unit :=
  let s : (plan T).S := ((made, nonces made o), 0, 1)
  .ask (.inr (.inl (.send a))) fun c => .ask (.inr (.inl (.send b))) fun c' => .ask (.inr (.inr ((s, false), a, σ.host b, c'))) fun _ =>
    .ask (.inr (.inr ((s, true), b, σ.host a, c))) .ret
def handing (a b a' b' : Fin σ.n) (p : Moves T α) : Player caps T twice 4 κ σ X α := fun _ => do hand 0 a b; hand 2 a' b'; p.via recast

/-- **With two tries the forger wins under the second key**, on any four encapsulations between parties 0 and 1, if the KEM fails with a chance below a quarter. -/
def Wins : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b a' b', Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → party (σ.host a') = 1 → party (σ.host b') = 0 → a ≠ a' → b ≠ b' → κ.failure < 1 / 4 →
  0 < forgery 2 party F₀ Ψ (handing a b a' b' (forger T num msg))
/-- **Control.** With one try the second session is not handed over, no party makes a key, and the same forger never wins. -/
def Loses : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b a' b', Codes T num →
  forgery 1 party F₀ Ψ (handing a b a' b' (forger T num msg)) = 0
/-- **The forger meets the premises** of the claims and of the figure that speak of no advantage. -/
def Meets : Prop := trio.Ok {2} ∧ IdealSigner.Range caps.signer 4096 ∧ AtCaps caps trio twice 4 0 256 1024 1024 ∧
  (∃ T num, Codes T num ∧ Nonempty (MadeKeys.Storing T)) ∧
  (∃ (κ : Capsule (Octets 32)) (σ : Slots) (party : Fin σ.U → Fin 3) (a b a' b' : Fin σ.n), Injective party ∧ party (σ.host a) = 1 ∧ party (σ.host b) = 0 ∧
    party (σ.host a') = 1 ∧ party (σ.host b') = 0 ∧ a ≠ a' ∧ b ≠ b' ∧ σ.n ≤ 2 ^ 38 ∧ κ.failure ≤ 1 / 2 ^ 174 ∧ Crossed.Spread κ (1 / 2 ^ 240)) ∧
  ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) (a b a' b' : Fin σ.n),
    Level.Wide (handing (κ := κ) (X := X) a b a' b' (forger T num msg)) 8 32 256 1024 1024
end MoulinUnaided.Active.Tries.Second
