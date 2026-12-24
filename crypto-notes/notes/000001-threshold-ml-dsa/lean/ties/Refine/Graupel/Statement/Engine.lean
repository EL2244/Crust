import Refine.Graupel.Statement.Oracles
import Refine.GraupelFhe.Statement.Values
/-! # An engine as the model's evaluator

The protocol is generic over the trait Engine. Law says what the protocol needs of an engine: its calls return, and
they compute the parts of an evaluator E on the table T. -/
noncomputable section
namespace Refine.Graupel
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe

/-- The integer that the sampler reads for 2 ^ bits m x / 2 ^ 128, from a fraction x of 128 bits. -/
def centre (bits m x : ℕ) : ℤ :=
  let product := m * (x / 2 ^ 64) + m * (x % 2 ^ 64) / 2 ^ 64
  (product / 2 ^ 64 * 2 ^ bits + (product % 2 ^ 64 / 2 ^ (63 - bits) + 1) / 2 : ℕ)
/-- The modulus in which each noise is added. -/
def Rounds : Noise → ℕ → Prop
  | .wide, m | .narrow, m => m = q
  | .lock, m => m = 2 ^ 11
  | .flood, m => m = 2 ^ 8 * P4 ∨ m = 2 ^ 8 * q

/-- The engine e computes E on the table T, and its digest is the hash H of a block. Holds b β k says that b holds the
block β after its first k attempts were taken, and Part a β k that a is attempt k of β. The engine forms the
specification's products with the lock secrets, and all parties of the model E form the same ciphertexts as the engine. -/
structure Law {Eng Blk Att : Type} (I : engine.Engine Eng Blk Att) (e : Eng) (E : Evaluator) (σ : Reading)
    (H : HashInput E → Digest) (T : Table) where
  Holds : Blk → E.Block → ℕ → Prop
  Part : Att → E.Block → Fin 7 → Prop
  evaluate : ∀ v α, nats v.val = vals (σ.symm α) → I.evaluate e v ⦃ b => Holds b (E.eval T α) 0 ⦄
  bounds : ∀ b β, Holds b β 0 → I.bounds e b ⦃ y => (BoundsPass (bytes y.val) ↔ E.passes β) ⦄
  digest : ∀ b β, Holds b β 0 → I.digest e b ⦃ d => dig d = H (.block β) ⦄
  nonce_shares : ∀ b β share x first, Holds b β 0 → Slots share.val x →
    I.nonce_shares e b share first ⦃ f => Fractions (7 * 2816) f.val.val fun n => readNonce (.ofNat 7 (n / 2816))
      (fun j => (E.ctNonce β j).2 * x + if first then (E.ctNonce β j).1 else 0) (.ofNat _ (n % 2816)) ⦄
  attempt : ∀ b β n (k : Fin 7), n.val = k.val → Holds b β k →
    I.attempt e b n ⦃ y => Part y.1 β k ∧ Holds y.2 β (k + 1) ⦄
  statistic : ∀ a β k c w γ, Part a β k → GoodChallenge γ → IntsAre c.val γ → IntsAre w.val (autocorrelation γ) →
    I.statistic e a c w ⦃ ct => HoldsCiphertext ct (E.ctValue T β k γ) ⦄
  reject_bit : ∀ a β k refused g, Part a β k → refused.val = List.ofFn (fun cell : Fin 32 => !window (128 * cell) g) →
    I.reject_bit e a refused ⦃ ct => HoldsCiphertext ct (E.ctReject T β k g) ⦄
  lock_products : ∀ x y δ ρ first, HoldsCiphertext x δ → HoldsCiphertext y ρ →
    I.lock_products e x y first ⦃ z => ∀ j : Fin 5, ∀ c ∈ z.val[j.val]?,
      HoldsHalves first c (T.timesLockSecret j (if j = 4 then ρ else δ)) ⦄
  alike : E.Alike
  scaled : ∀ d m x, Rounds d m → E.scaled d.bits m x = centre d.bits m (fraction x)
end Refine.Graupel
