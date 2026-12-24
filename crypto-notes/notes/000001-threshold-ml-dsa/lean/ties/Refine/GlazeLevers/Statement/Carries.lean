import Refine.GlazeLevers.Statement.Session
/-! # What sums, quotients and carries mean (section 4 of specs/glaze-lasting-levers.md)

These claims are on the text. None says which integer T the shares of Multiply hide or that it lies in the room that its carry needs, so none says that the shares of
products add up. A member tests the range of quotients and carries alone, so zeros pass. -/
noncomputable section
namespace Refine.GlazeLevers.Carried
open Rust Classical
open GlazeLasting (Q ZQ)
open Session (takeSums upload uploaded multiplied)

/-- **A member reads what the coordinator packs for its rank**, and finds each place of its elements at an entry of its own. -/
def Read : Prop := (∀ (σ : Sess) (v : List ℕ) count bits bound, σ.pairs.place < σ.size → v.length = 256 * count → (∀ x ∈ v, x < bound) → bound ≤ 2 ^ bits →
    ∃ w, σ.ownRank count bits bound (byRank v σ.size bits)[σ.pairs.place]! = .ok w ∧ ∀ k, σ.Owns count k → w[σ.within k]! = v[k]!) ∧
  ∀ (σ : Sess) count k k', σ.Owns count k → σ.Owns count k' → σ.within k = σ.within k' → k = k'
/-- **What the coordinator makes of s lists passes** the tests on sums, quotients and carries. -/
def Passed [glaze_lasting_levers.Ext] : Prop := ∀ σ : Sess, σ.plan.Fits → 2 ≤ σ.size → σ.size ≤ 32 → σ.pairs.place < σ.size →
  (∀ su : List ℕ, su.length = σ.plan.n → (∀ v ∈ su, v ≤ σ.size * (2 ^ σ.plan.sb - 1)) →
    ∃ τ, takeSums σ (σ.plan.closeSums σ.size su).1 (σ.plan.closeSums σ.size su).2[σ.pairs.place]! = .ok τ) ∧
  ∀ c : List ℕ, σ.stage = 7 → c.length = 256 * σ.plan.products.length → (∀ v ∈ c, v ≤ σ.size * (2 ^ cb σ.size - 1)) →
    ∃ y, (multiplied σ (closeCarries σ.size c).2[σ.pairs.place]!).run = some (.ok y)
/-- **The quotient makes up for the cut sum**: 2^cut times the sum modulo 2^sb is 2^cut times the sum less 10,239 qu, modulo Q. -/
def Quotient : Prop := ∀ cut sb su : ℕ, cut + sb = 132 → ((2 ^ cut * (su % 2 ^ sb) : ℕ) : ZQ) = ((2 ^ cut * su : ℕ) : ZQ) - 10239 * ((su / 2 ^ sb : ℕ) : ZQ)
/-- The carry that the coordinator forms from the top b bits of the shares X. -/
def carry (b : ℕ) (X : List ℕ) : ℕ := (2 * (X.map fun x => 2 ^ b * x / Q).sum + X.length + 2 ^ b) / 2 ^ (b + 1)
/-- 2^(b + 1) times the sum of T and the rounding, which is s Q / 2^(b + 1) less what the top b bits cut off the s shares X. -/
def slip (b : ℕ) (X : List ℕ) (T : ℤ) : ℤ := 2 * 2 ^ b * T + X.length * Q - 2 * ((X.map fun x => 2 ^ b * x % Q).sum : ℕ)
/-- **The carry is true just inside its room**, where T and the rounding add up to a value in [-Q / 2, Q / 2), for shares that add up to T + Q c. There the
sum of top bits plus s / 2 lies at this share of 2^(b - 1) from 2^b c (`used` in tests/caps.rs). If |T| < Q (1/2 - s / 2^(b + 1)), the carry is true on all shares. -/
def Carry : Prop := ∀ (b c : ℕ) (X : List ℕ) (T : ℤ), (X.sum : ℤ) = T + Q * c →
  (carry b X = c ↔ -(2 ^ b * Q : ℤ) ≤ slip b X T ∧ slip b X T < 2 ^ b * Q) ∧
  (carry b X = c → slip b X T = Q * ((((2 * (X.map fun x => 2 ^ b * x / Q).sum + X.length + 2 ^ b) % 2 ^ (b + 1) : ℕ) : ℤ) - 2 ^ b)) ∧
  (2 * 2 ^ b * |T| + X.length * Q < 2 ^ b * Q → carry b X = c)
/-- **Past this last bound T alone does not fix the outcome.** At two signers the first positive integer T past it gives a false carry on the shares T and 0. At 17,
25 and 32 signers T = 2 Q / 5 lies past it: the carry is false on T and zeros, and true on shares of which all but one are cut near the middle of a step. -/
def Decides : Prop :=
  (let T := (3 * Q + 7) / 8; 2 * 2 ^ cb 2 * (T - 1) + 2 * Q < 2 ^ cb 2 * Q ∧ ¬ 2 * 2 ^ cb 2 * T + 2 * Q < 2 ^ cb 2 * Q ∧ 2 * T < Q ∧ carry (cb 2) [T, 0] ≠ 0) ∧
  ∀ s ∈ [17, 25, 32], let T := 2 * Q / 5; let x := Q / 2 + Q / 2 ^ (cb s + 1); let X := (T + Q * (s / 2) - (s - 1) * x) :: List.replicate (s - 1) x
    ¬ 2 * 2 ^ cb s * T + s * Q < 2 ^ cb s * Q ∧ X.length = s ∧ (∀ y ∈ X, y < Q) ∧ X.sum = T + Q * (s / 2) ∧ carry (cb s) X = s / 2 ∧
      carry (cb s) (T :: List.replicate (s - 1) 0) ≠ 0
/-- **The coordinator forms this carry** from the sums of the top bits of the shares. -/
def Formed : Prop := ∀ (s : ℕ) (Xs : List (List ZQ)), (∀ X ∈ Xs, X.length = s) → let cy := Xs.map fun X => carry (cb s) (X.map ZMod.val)
  closeCarries s (Xs.map fun X => (X.map (Ring.top · (cb s))).sum) = (Ring.carried cy, byRank cy s (yb s))
/-- **On the coordinator's reply to Upload** ct is that of the whole sum, less 10,239 qu before the last samples, and the owner moves its phase by just this. -/
def Moved [glaze_lasting_levers.Ext] : Prop := ∀ (σ : Sess) (su : List ℕ), σ.plan.Fits → 2 ≤ σ.size → σ.size ≤ 32 → σ.pairs.place < σ.size → su.length = σ.plan.n →
  (∀ v ∈ su, v ≤ σ.size * (2 ^ σ.plan.sb - 1)) → σ.phase.length = σ.plan.n →
  ∃ τ, takeSums σ (σ.plan.closeSums σ.size su).1 (σ.plan.closeSums σ.size su).2[σ.pairs.place]! = .ok τ ∧ ∀ k < σ.plan.n,
    τ.ct[k]! = ((2 ^ σ.kind.cut * su[k]! + σ.size * 2 ^ (σ.kind.cut - 1) : ℕ) : ZQ) - (if k / 256 < σ.plan.last then 10239 * ((su[k]! / 2 ^ σ.plan.sb : ℕ) : ZQ) else 0) ∧
    τ.phase[k]! = σ.phase[k]! - if σ.Owns σ.plan.last k then 10239 * ((su[k]! / 2 ^ σ.plan.sb : ℕ) : ℤ) else 0
/-- **On the coordinator's reply to Multiply** the owner takes off slot k of Q cy, as the coordinator forms it. -/
def Taken [glaze_lasting_levers.Ext] : Prop := ∀ (σ : Sess) (c : List ℕ), 2 ≤ σ.size → σ.size ≤ 32 → σ.pairs.place < σ.size → σ.stage = 7 →
  c.length = 256 * σ.plan.products.length → (∀ v ∈ c, v ≤ σ.size * (2 ^ cb σ.size - 1)) → σ.products.length = c.length →
  ∃ y, (multiplied σ (closeCarries σ.size c).2[σ.pairs.place]!).run = some (.ok y) ∧ ∀ k < c.length,
    y.2.products[k]! = σ.products[k]! - if σ.Owns σ.plan.products.length k then (closeCarries σ.size c).1[k]! else 0
/-- **The reply to Upload leaves the slots of the last samples** as Upload made them. -/
def Stays [glaze_lasting_levers.Ext] : Prop := ∀ l π p sid dg key x σ, (upload l π p sid dg key).run = some (.ok (x, σ)) →
  ∀ l' dg' y i u q b τ, (uploaded σ l' dg' y i u q b).run = some (.ok τ) → ∀ k, p.last ≤ k / 256 → τ.2.slots[k]! = σ.slots[k]!

end Refine.GlazeLevers.Carried
