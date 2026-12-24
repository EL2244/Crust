import Refine.SeedEngine.Proof.Gr
/-! # The calls on the Galois ring that bundles make -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Rings
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof

abbrev Eight := Array U64 8#usize
/-- The words a are the element y at every width. -/
def G (m : ℕ) (a : Eight) (y : (n : ℕ) → GR m n) : Prop := ∀ n ≤ 64, elG m n a = y n
variable {e : small.Small} {m : ℕ}

theorem G.of {a : Eight} {x y} (h : IsG m a x) (e : ∀ n ≤ 64, x n = y n) : G m a y := fun n hn => (h.2 n hn).trans (e n hn)
theorem g_one (he : IsSmall e m) : G m gr.ONE fun _ => 1 := .of (inG_holds.2.2.2 e m he).1 fun _ _ => rfl
theorem g_lift (he : IsSmall e m) (a : U8) (h : a.val < 2 ^ m) : gr.lift a ⦃ r => G m r fun n => inG m n a.val ⦄ :=
  spec_mono ((inG_holds.2.2.2 e m he).2.1 a h) fun _ h => .of h fun _ _ => rfl
theorem g_sub (he : IsSmall e m) {a b : Eight} {x y} (ha : G m a x) (hb : G m b y) : gr.sub a b ⦃ r => G m r fun n => x n - y n ⦄ :=
  spec_mono (inG_holds.2.2.1 a b) fun _ h n hn => by rw [h.2 m he.1.bounds.2.1 n hn, ha n hn, hb n hn]
theorem g_mul (he : IsSmall e m) {a b : Eight} {x y} (ha : G m a x) (hb : G m b y) : gr.mul e a b ⦃ r => G m r fun n => x n * y n ⦄ :=
  spec_mono ((inG_holds.2.2.2 e m he).2.2.1 a b).1 fun _ h => .of h fun n hn => by rw [ha n hn, hb n hn]
theorem g_inverse (he : IsSmall e m) {a : Eight} {x} (ha : G m a x) : gr.inverse e a ⦃ r => G m r fun n => Ring.inverse (x n) ⦄ :=
  spec_mono ((inG_holds.2.2.2 e m he).2.2.1 a a).2.2.1 fun _ h => .of h fun n hn => by rw [ha n hn]
theorem g_columns (he : IsSmall e m) {a : Eight} {x} (ha : G m a x) :
    gr.columns e a ⦃ r => ∀ d < m, G m r.val[d]! fun n => x n * genG m n ^ d ⦄ :=
  spec_mono ((inG_holds.2.2.2 e m he).2.2.1 a a).2.2.2 fun _ h d hd => by
    rcases Nat.eq_zero_or_pos d with rfl | c
    · rw [h.1]; exact fun n hn => by simpa using ha n hn
    · exact .of (h.2 d c (hd.trans_le he.1.bounds.2.1)) fun n hn => by rw [if_pos hd, ha n hn]
theorem g_lagrange (he : IsSmall e m) {h : ℕ} (U : U32) (j : Usize) (a : U8) (hh : h < 2 ^ m) (hU : U.val < 2 ^ h) (ha : a.val < 2 ^ m)
    (hj : j.val < h) (hj' : j.val < 32) : gr.lagrange e U j a ⦃ r => G m r fun n => weight (pointG m n) (inG m n a.val) U.val j.val ⦄ :=
  spec_mono (((inG_holds.2.2.2 e m he).2.2.2 h U a a j hh hU ha).2 hj hj') fun _ h => .of h fun _ _ => rfl
theorem g_scaled (he : IsSmall e m) {count : ℕ} (out x : Slice U64) {a : Eight} {y} (ha : G m a y) (n : Usize) (hn : n.val ≤ 64)
    (hx : x.val.length = m * count) (ho : out.val.length = m * count) : gr.add_scaled e out x a n ⦃ r => r.val.length = m * count ∧
      ∀ i < count, laneG m n.val count r.val i = laneG m n.val count out.val i + y n.val * laneG m n.val count x.val i ⦄ :=
  spec_mono ((scaledG_holds e m he count out x a hx).1 n hn ho) fun _ h => ⟨h.1, fun i hi => by rw [h.2 _ le_rfl i hi, ha _ hn]⟩

end Refine.SeedEngine.Batch.Words.Rings
