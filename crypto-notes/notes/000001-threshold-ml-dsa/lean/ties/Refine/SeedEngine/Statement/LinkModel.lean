import Refine.SeedEngine.Statement.Link
import SeedEngine.Statement.Moduli
/-! # The link and its model

Two claims on the specification alone: its factors, numbers and exponents are those of SeedEngine, and an honest dealer meets
its first claim. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open _root_.SeedEngine (claimed exponent hat Modulus)

/-- For vector l, with the weights w of its wires and the factors a of its lanes, the exponents of the leaves and the numbers are
the model's. A direct factor is the model's for a number that stands in the tie of its own lane alone. Modulo p the join is thin: the
clause on numbers unfolds etaBase and names no term of the model, and the other two read only p and the weights of Modulus.small. These
equal those of Modulus.short, which has the 31 bits of quotients that the code uses, where Modulus.small has 43. -/
def LinkModel : Prop := ∀ (P : Plan) (y : Linked) (x : Mem) (χ : ℕ → Expo) (l : ℕ),
  let n := numbersAt P l
  let m := n.modulus.val
  let w (_ : Fin n.count.val) (b : Fin n.bits.val.length) : ℕ := n.bits.val[b].2.val
  let η := exponent q w (fun (t : Fin 9) i => factor P y l t i) fun t => χ t
  (m = 0 → ∀ i b, η (.inl (i, b)) = w i b * etaBase P y χ l i) ∧ (∀ t i, η (.inr (.inl (t, i))) = etaN 0 χ (23 * t + i)) ∧
  (∀ t i, η (.inr (.inr (t, i))) = etaK 0 χ (43 * t + i)) ∧
  (m = 1 → ∀ i, etaBase P y χ l i = ∑ t : Fin 20, χ (9 + t) * factor P y l t i) ∧
  (∀ t (i : Fin 10), etaN 1 χ (10 * t + i) = -((Modulus.small 20).weight i * χ (9 + t))) ∧
  (∀ t, ∀ i < 31, etaK 1 χ (31 * t + i) = -((Modulus.small 20).p * 2 ^ i * χ (9 + t))) ∧
  (∀ i : Fin n.count.val, numberAt P x l i = SeedEngine.number (w i) fun b => decide ((x.values n.bits.val[b].1.val).ks.getD i 0 = 1)) ∧
  ∀ j a t (i : Fin n.count.val), n.factors = .Direct j a → factor P y l t i =
    hat (fun ι : Fin n.count.val => (((y.weights[j.val]!)[t]!).getD ι 0 : ZMod (modValue m))) fun ι => if ι = i then a.val else 0

/-- The leaves of a dealer that entered N and k by the rule multiply to the claim of its notes. So its list passes (HonestParts). -/
def LinkHonest : Prop := ∀ P s x y χ, Linking P s x → Shaped P y → ∀ d ∈ dealers P,
  (∀ u ∈ d.sums.val, x.values u.nu_bits.val = bitsOfN x u ∧ x.values u.quotients.val = bitsOfK P y x d u) →
  ∏ b : List.Vector Bool d.depth.val, leaves P y χ x d b.toList = claimOf χ d (noteE P y x d)

end Refine.SeedEngine.Batch
