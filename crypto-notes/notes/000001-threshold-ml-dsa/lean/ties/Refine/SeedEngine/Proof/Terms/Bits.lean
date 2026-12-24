import Refine.SeedEngine.Proof.Terms.Pieces
import Refine.SeedEngine.Proof.Terms.Products
import Refine.Mldsa.Proof.Wipe
/-! # Terms of bits -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
namespace Terms
variable {m c : ℕ} {L : K}

theorem lies_inE (hm : Degree m) (a : ℕ) : Lies m (inE m a) := by
  unfold inE digits
  exact .sum fun i _ => (Lies.zeta hm).pow hm i
theorem lies_weight {t : keys.Terms} (hm : Degree (degreeOf t)) (panel j s : ℕ) : Lies (degreeOf t) (weightE t panel j s) := by
  have sub : ∀ {x y}, Lies (degreeOf t) x → Lies (degreeOf t) y → Lies (degreeOf t) (x - y) := fun hx hy => by
    rw [CharTwo.sub_eq_add]; exact hx.add hy
  unfold weightE weight pointE
  refine Finset.prod_induction _ _ (fun _ _ => Lies.mul hm) (.one hm) fun l _ => Lies.mul hm (sub ?_ (lies_inE hm _)) ?_
  · unfold slotE; split
    exacts [.zero, lies_inE hm _]
  · obtain ⟨a, ha, e⟩ := sub (lies_inE hm (j + 1)) (lies_inE hm (l + 1))
    obtain ⟨b, hb, e'⟩ := Rings.inverse_inE hm ha
    exact ⟨b, hb, by rw [← e', e]⟩

/-- The words hold pr(L S) in c lanes. -/
def Acc (m : ℕ) (L : K) (c : ℕ) (l : List U64) (S : ℕ → K) : Prop :=
  l.length = (c + 63) / 64 ∧ ∀ i < c, Lies m (S i) ∧ bitK (bit l i) = bitK (pr m (L * S i))
theorem Acc.add (hm : Degree m) (hL : Lies m L) {l l' S} {u : ℕ → K} (h : Acc m L c l S) (hl : l'.length = l.length)
    (hu : ∀ i < c, Lies m (u i) ∧ bitK (bit l' i) = bitK (bit l i) + bitK (pr m (L * u i))) : Acc m L c l' fun i => S i + u i :=
  ⟨hl.trans h.1, fun i hi => ⟨(h.2 i hi).1.add (hu i hi).1, by
    rw [(hu i hi).2, (h.2 i hi).2, mul_add, pr_add hm (hL.mul hm (h.2 i hi).1) (hL.mul hm (hu i hi).1), bitK_xor]⟩⟩

theorem testBit_le {n k i : ℕ} (h : i < 8 * n) : (number (le n k)).testBit i = k.testBit i := by
  rw [number_le, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and]
theorem wipe_words (v : alloc.vec.Vec U64) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  obtain ⟨l, h⟩ := Refine.Mldsa.each_returns _ Refine.Mldsa.u64_returns v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, h]

end Terms
end Refine.SeedEngine.Batch.Proof
