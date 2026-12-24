import Graupel.Adaptive.Keygen.Witness.PadSpec
/-! # The run on dummy secrets reaches a store, and the forger with no guess can win

The adversary is the coordinator with pads of PadSpec, followed by a search with unbounded time. No test on loading is run, and
fewer than T parties fall by a fixed schedule in rounds 21 to 30, the first carrier among them if the schedule says so.

The chances are shown to be positive and no more, along paths with simple values. On the path of the first two claims the dummy key
is the key of the challenge, so the offset is 0 and a guess would win as well. On the path of the third claim the two keys differ
and the first carrier falls, but the weights of all claims are 0, so no digit is moved. No claim plays a second fall with such an
offset (PadSpec has single states for it), a fall in round 31 or after the store, or a step of signing. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Dummy
open Classical Finset Function Common Common.Threshold
variable (T N : ℕ) {E : Evaluator} (F : Primitives E)

/-- A plain host for the calls of the ideal game. It keeps the fallen parties and notes the change. -/
def noting : (x : After.Call After.ideal F T N) → Finset Party × Bool → Code (After.Reply After.ideal F T N x × Finset Party × Bool)
  | .inl (.inl (.oracle z)), s => (·, s) <$> call (Sum.inl z)
  | .inl (.inl (.corrupt i)), s => pure (if i ∉ s.1 ∧ #s.1 + 1 < T then (some (blank T N i), insert i s.1, s.2) else (none, s))
  | .inl (.inl x), s => pure (refusal T N F x, s)
  | .inl (.inr _), s => pure ((), s.1, true)
  | .inr _, s => pure (some 0, s)
/-- A table with the seeds of one coin and the vector t of a stock key. -/
def challenge : Code Table := do
  let ω ← sample (unif Keygen.Whole.Coin); let ρ := ω.bytes 10; let seed := ω.bytes 12
  let ask (z : Oracle) : Code z.Ans := call (Sum.inl (Sum.inl z))
  let A ← ask (.expandA ρ); let s ← sample Stock.key
  pure ⟨⟨ρ, image A s, seed, 0, 0⟩, A, ← ask (.halvesSk seed), ← ask (.halvesOk seed)⟩
def Planned (p : ∀ (_ _ : ℕ) (_ : Tape) (E : Evaluator), Primitives E → (Party → ℕ) → Bytes → Prop) : Prop :=
  Each fun T N D E F when => #(falling N when) < T → (∀ j, when j ≠ 31 ∧ when j ≠ 32) → ∀ msg, p T N D E F when msg
/-- **The store.** The falls of the schedule are served, a party stores, and the view holds the public key of the challenge. -/
def Stores : Prop := Planned fun T N D _ F when msg => 0 < (Env.random (laws Query.law Keygen.Whole.Stream.dist)).Pr do
  let W ← challenge; let κ ← sample (given Keygen.Whole.Made.law (·.bit = 1))
  let r ← (Back.dummy T N (fun _ => True) D F κ (Padding.signer T N D F when msg) (W, fun _ => none)).serve (noting T N F) (∅, false)
  pure (r.2 = (falling N when, true) ∧ r.1.origin.key = W.pk)
/-- **The win** in the game of key-only forgery. -/
def Wins : Prop := Planned fun T N D _ F when msg => ∀ c,
  0 < World.rom.nma65 true (Back.oblivious T N (fun _ => True) D F c (Padding.signer T N D F when msg))
/-- **The carry.** The same store on a dummy key with another public key, where party 0 alone falls, before or after it sends in round 23. -/
def Carried : Prop := ∀ T N D (E : Evaluator) (F : Primitives E) ι msg, 2 ≤ T → T ≤ N → N ≤ 128 → 21 ≤ ι → ι ≤ 30 →
  0 < (Env.random (laws Query.law Keygen.Whole.Stream.dist)).Pr do
    let W ← challenge; let κ ← sample (given Keygen.Whole.Made.law (·.bit = 1))
    let r ← (Back.dummy T N (fun _ => True) D F κ (Padding.signer T N D F (Pi.single 0 ι) msg) (W, fun _ => none)).serve (noting T N F) (∅, false)
    pure (high (image W.A κ.s) ≠ high W.t ∧ r.2 = ({0}, true) ∧ r.1.origin.key = W.pk)
def Claims : Prop := Stores ∧ Wins ∧ Carried
end Graupel.Adaptive.Keygen.Control.Dummy
