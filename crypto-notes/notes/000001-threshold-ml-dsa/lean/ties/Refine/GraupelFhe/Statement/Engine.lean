import Refine.Graupel.Statement.Engine
/-!
# The engine on ciphertexts is an evaluator of the model

The crate's engine is Assembled of a circuit and of the arithmetic under the opening key. The circuit is not
translated. Returns says all that this claim asks of it: on every table its calls return words of the right lengths and
ranges, and bounds, digest and nonce ciphertexts are read from the block alone.
The security theorem asks more of that code, and no theorem here gives it: Evaluator.Correct for the evaluator below, and
that no two blocks with one digest are found. Lock::load and Fhe::load are not translated, so IsLock is a premise.
-/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.Graupel

/-- Both halves have six limbs of 15,360 words, each below its prime. -/
def InRange (c : graupel_fhe.opening.Ciphertext) : Prop := Reduced 1 15360 c.c0.val.val ∧ Reduced 1 15360 c.c1.val.val

/-- The circuit c T of the table T returns. Taken b k says that the first k attempts of the block b were taken, and
Part a that a was taken from a block. Bounds, digest and nonce ciphertexts are read from the block alone. -/
structure Returns {C Blk Att : Type} (J : assembled.Circuit C Blk Att) (c : Table → C) (σ : Reading) where
  Taken : Blk → ℕ → Prop
  Part : Att → Prop
  evaluate : ∀ T v α, nats v.val = vals (σ.symm α) → J.evaluate (c T) v ⦃ b => Taken b 0 ⦄
  bounds : ∀ b, Taken b 0 → ∃ y, ∀ T, J.bounds (c T) b = .ok y
  digest : ∀ b, Taken b 0 → ∃ d, ∀ T, J.digest (c T) b = .ok d
  nonces : ∀ b, Taken b 0 → ∃ v, Reduced 4 61440 v.val ∧ ∀ T, J.nonces (c T) b = .ok v
  attempt : ∀ T b (n : Usize), n.val < 7 → Taken b n.val → J.attempt (c T) b n ⦃ y => Part y.1 ∧ Taken y.2 (n.val + 1) ⦄
  statistic : ∀ T a x w γ, Part a → GoodChallenge γ → IntsAre x.val γ → IntsAre w.val (autocorrelation γ) →
    J.statistic (c T) a x w ⦃ InRange ⦄
  reject_bit : ∀ T a refused, Part a → J.reject_bit (c T) a refused ⦃ InRange ⦄

/-! ## The evaluator that a circuit defines -/
section
open Classical
variable {C Blk Att : Type} (J : assembled.Circuit C Blk Att) (c : Table → C) (σ : Reading)

/-- The value that meets p, if there is one, and else d. -/
def the {α : Type} (d : α) (p : α → Prop) : α := if h : ∃ x, p x then h.choose else d
/-- The block b is β after its first k attempts were taken. -/
def After (T : Table) (β : Blk) : ℕ → Blk → Prop
  | 0, b => b = β
  | k + 1, b => ∃ b' a, ∃ n : Usize, n.val = k ∧ After T β k b' ∧ J.attempt (c T) b' n = .ok (a, b)
/-- The value a is attempt k of β. -/
def PartOf (T : Table) (β : Blk) (k : ℕ) (a : Att) : Prop :=
  ∃ b' b, ∃ n : Usize, n.val = k ∧ After J c T β k b' ∧ J.attempt (c T) b' n = .ok (a, b)
/-- The constant parts of the mask and of E, which the circuit leaves out of its statistic, scaled by Q / P ^ 4. The
first is half of mask 4095 modulo P ^ 4 (offset_mask in Witness), since a bit is (1 - s) / 2 for a sign s. -/
def offset : RQ := ((2 * Q * ((349665143377 + 7661000000) % P4) + P4) / (2 * P4) : ℕ)
/-- What the sampler reads, on the pairs of a noise and a modulus that the protocol takes. Other pairs are not read. -/
def scaledOf (k m : ℕ) (x : ZQ) : ℤ :=
  if ∃ d : Noise, d.bits = k ∧ Rounds d m then centre k m (fraction x) else ⌊(2 : ℝ) ^ k * (m * (x.val / Q))⌋
/-- scaledOf keeps the distance that the model asks of Evaluator.scaled. -/
def Near : Prop := ∀ k m x, ∃ j : ℤ, |(scaledOf k m x : ℝ) - 2 ^ k * (m * (x.val / Q + j))| ≤ 2
/-- Each part is what the circuit returns, and the statistic takes the offset. A block is an Option, so that eval has a
value also where the circuit is not known to return. -/
def evaluator (near : Near) : Evaluator where
  Block := Option Blk
  eval T α := the none fun β => ∃ v b, nats v.val = vals (σ.symm α) ∧ J.evaluate (c T) v = .ok b ∧ β = some b
  passes β := ∃ b y, β = some b ∧ (∀ T, J.bounds (c T) b = .ok y) ∧ BoundsPass (bytes y.val)
  ctNonce β := the 0 fun ct => ∃ b v, β = some b ∧ (∀ T, J.nonces (c T) b = .ok v) ∧ HoldsNonces v.val ct
  ctValue T β k γ := the 0 fun ct => ∃ b a x w y z, β = some b ∧ PartOf J c T b k a ∧ IntsAre x.val γ ∧
    IntsAre w.val (autocorrelation γ) ∧ J.statistic (c T) a x w = .ok y ∧ HoldsCiphertext y z ∧ ct = (z.1 + offset, z.2)
  ctReject T β k g := the 0 fun ct => ∃ b a x y, β = some b ∧ PartOf J c T b k a ∧
    x.val = List.ofFn (fun cell : Fin 32 => !window (128 * cell) g) ∧ J.reject_bit (c T) a x = .ok y ∧ HoldsCiphertext y ct
  scaled := scaledOf
  scaled_near := near
/-- The digest that the circuit returns for a block. -/
def digestOf (β : Option Blk) : Digest := the 0 fun d => ∃ b y, β = some b ∧ (∀ T, J.digest (c T) b = .ok y) ∧ d = dig y
end

/-- If the circuit returns, then on each table the assembled engine meets the law of an engine for the evaluator that the
circuit defines, and for each hash that takes the circuit's digest on blocks. -/
def Assembles : Prop :=
  ∀ {C Blk Att : Type} (J : assembled.Circuit C Blk Att) (c : Table → C) (σ : Reading), Returns J c σ →
    ∃ near : Near, ∀ H : HashInput (evaluator J c σ near) → Digest, (∀ β, H (.block β) = digestOf J c β) → ∀ T l, IsLock l T →
      assembled.Assembled.new (c T) l ⦃ e =>
        Nonempty (Law (assembled.Assembled.Insts.GraupelEngineEngine J) e (evaluator J c σ near) σ H T) ⦄

end Refine.GraupelFhe
