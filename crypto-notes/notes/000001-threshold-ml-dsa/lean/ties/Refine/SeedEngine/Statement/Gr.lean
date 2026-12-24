import Refine.SeedEngine.Statement.Galois
import Rust.SeedEngineRings.Funs.Lifts
/-! # The calls on the Galois ring and on lifted bits

An element is eight words, and a vector of count points is m planes of count words. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Finset Classical

/-- The value at x of the polynomial with zeros at the points of U and the value 1 at a. -/
def phiG (m n U x a : ℕ) : GR m n := ∏ u ∈ members U, (inG m n x - pointG m n u) * Ring.inverse (inG m n a - pointG m n u)

/-- **Single elements.** A product, an inverse and a weight are right at every width up to 64. The inverse of an element that is no
unit is zero. Holders lie under h, and h under 2^m. -/
def InG : Prop := (∀ n : Usize, n.val < 64 → gr.mask n ⦃ r => r.val = 2 ^ n.val - 1 ⦄) ∧
  (∀ a : U8, gr.lift a ⦃ r => nats r.val = (List.range 8).map fun c => (a.val.testBit c).toNat ⦄) ∧
  (∀ a b : Array U64 8#usize, gr.sub a b ⦃ r => nats r.val = List.zipWith (fun x y => (x + 2 ^ 64 - y) % 2 ^ 64) (nats a.val) (nats b.val) ∧
    ∀ m ≤ 8, ∀ n ≤ 64, elG m n r = elG m n a - elG m n b ⦄) ∧
  ∀ e m, IsSmall e m → IsG m gr.ONE (fun _ => 1) ∧ (∀ a : U8, a.val < 2 ^ m → gr.lift a ⦃ r => IsG m r fun n => inG m n a.val ⦄) ∧
    (∀ a b : Array U64 8#usize, gr.mul e a b ⦃ r => IsG m r fun n => elG m n a * elG m n b ⦄ ∧
      gr.double e a ⦃ r => IsG m r fun n => genG m n * elG m n a ⦄ ∧
      gr.inverse e a ⦃ r => IsG m r fun n => Ring.inverse (elG m n a) ⦄ ∧
      gr.columns e a ⦃ r => r.val[0]! = a ∧ ∀ d, 1 ≤ d → d < 8 → IsG m r.val[d]! fun n => if d < m then elG m n a * genG m n ^ d else 0 ⦄) ∧
    ∀ (h : ℕ) (U : U32) (x a : U8) (j : Usize), h < 2 ^ m → U.val < 2 ^ h → a.val < 2 ^ m →
      (x.val < 2 ^ m → gr.phi e U x a ⦃ r => IsG m r fun n => phiG m n U.val x.val a.val ⦄) ∧
      (j.val < h → j.val < 32 → gr.lagrange e U j a ⦃ r => IsG m r fun n => weight (pointG m n) (inG m n a.val) U.val j.val ⦄)

/-- **Vectors of points.** add_scaled adds a x at the width n, and first gives coordinate 0 of a x at every width. -/
def ScaledG : Prop := ∀ e m, IsSmall e m → ∀ (count : ℕ) (out x : Slice U64) (a : Array U64 8#usize), x.val.length = m * count →
  (∀ n : Usize, n.val ≤ 64 → out.val.length = m * count → gr.add_scaled e out x a n ⦃ r => r.val.length = m * count ∧
    ∀ w ≤ n.val, ∀ i < count, laneG m w count r.val i = laneG m w count out.val i + elG m w a * laneG m w count x.val i ⦄) ∧
  gr.first e x a ⦃ r => r.val.length = count ∧
    ∀ n, 1 ≤ n → n ≤ 64 → ∀ i < count, (nats r.val)[i]! % 2 ^ n = prG m n (elG m n a * laneG m n count x.val i) ⦄

/-- The lifted wire e + (1 - 2e)(ρ - ρ₀) / (-1 - 2ρ₀), for the even root ρ₀ of X² + X = θ. -/
def liftedG {m n : ℕ} (ρ : GR m n) (θ : Zn n) (e : Bool) : GR m n :=
  (e.toNat : GR m n) + (1 - 2 * (e.toNat : GR m n)) * (ρ - AdjoinRoot.of _ (evenRoot n θ)) * AdjoinRoot.of _ (Ring.inverse (-1 - 2 * evenRoot n θ))
/-- Bit i of a reply, or zero if there is none. -/
def keptBit (kept : Option (Slice U64)) (i : ℕ) : Bool := match kept with
  | some e => bit e.val i
  | none => false

/-- **Lifted bits.** cut keeps the low n bits. add refuses an odd square and then changes nothing, and else adds the weight times the
lifted wire to each point, at every width. The squares come from the coordinator, so the claim holds for all values, on lists that are not empty and hold one square for each point. -/
def Lifts : Prop := (∀ (v : Slice U64) (n : Usize), n.val < 64 → lifts.cut v n ⦃ r => nats r.val = (nats v.val).map (· % 2 ^ n.val) ⦄) ∧
  ∀ m, Degree m → ∀ (into rho squares : Slice U64) (kept : Option (Slice U64)) (weight : U64), 0 < squares.val.length →
    into.val.length = m * squares.val.length → rho.val.length = m * squares.val.length →
    (∀ e, kept = some e → squares.val.length ≤ 64 * e.val.length) →
    lifts.add into rho squares kept weight ⦃ r out => if ∃ θ ∈ nats squares.val, Odd θ then r = .Err .Test ∧ out = into else
      r = .Ok () ∧ out.val.length = into.val.length ∧ ∀ n, 1 ≤ n → n ≤ 64 → ∀ i < squares.val.length,
        laneG m n squares.val.length out.val i = laneG m n squares.val.length into.val i +
          (weight.val : GR m n) * liftedG (laneG m n squares.val.length rho.val i) ((nats squares.val)[i]! : ℕ) (keptBit kept i) ⦄

end Refine.SeedEngine
