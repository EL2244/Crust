import Refine.MoulinMajorityFull.Proof.CheckField
import Refine.MoulinMajorityFull.Proof.FieldKpAt
import Rust.MoulinMajorityFull.Funs.EngineCheck
import MoulinMajority.Proof.Packed.Base
open Moulin MoulinMajority moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
variable {P : Plan}

@[step] theorem none_spec {T : Type} (z : zeroize.DefaultIsZeroes T) : check.none z ⦃ r => r.val = [] ⦄ := by
  unfold check.none; step as ⟨r, e⟩; simp [e]
theorem kp_at {l : Slice U64} {n : ℕ} {f : ℕ → Moulin.Fp} (hl : Tab IsP l.val n f) (i : Usize) (hi : 8 * i.val + 8 ≤ n) :
    field.Ext.at 8#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar l i ⦃ r => Is4 r (quadAt f (8 * i.val)) ⦄ := by
  have := hl.1
  refine spec_mono (kp_at_spec l i (by omega) fun x hx => ?_) fun r ⟨h, e⟩ => ⟨h, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact (hl.2 k hk).1
  · unfold kpOf quadAt; congr 1; funext c
    exact (congrArg fpOf (e c)).trans (hl.2 _ _).2
theorem pieces_spec (p : Usize) (hp : p.val = P.products) (hP : Sized P) :
    check.pieces p ⦃ r => ∃ a b, r.val = [a, b] ∧ a.val = P.k1 ∧ b.val = P.k2 ⦄ := by
  have hb := hP.2
  have per_le (k : ℕ) (hk : 0 < k) : Check.ceilDiv p.val k ≤ 2 ^ 24 := Nat.div_le_of_le_mul (by
    have := hP.1; nlinarith [Nat.sub_add_cancel (show 1 ≤ p.val + k by omega)])
  unfold check.pieces check.pieces_loop
  refine spec_bind (span_loop _ (fun n k => k.val = best p.val n) (fun k => k.val = best p.val 17) _ _ _ (by decide) rfl ?_ ?_) ?_
  · intro i it it' k h1 h2 e hk
    have h1 : 1 ≤ i.val := h1
    have h2 : i.val < 17 := h2
    have b1 := best_le p.val (i.val - 1)
    rw [Nat.sub_add_cancel h1, ← hk] at b1
    have b2 : 2 ^ (i.val - 1) ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos (by omega)
    have b3 : 2 ^ i.val ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos (by omega)
    have b4 := Nat.two_pow_pos i.val
    have b5 : i.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
    simp only [check.pieces_loop.body, e, bind_tc_ok]
    step as ⟨next, hn⟩
    have hn : next.val = 2 ^ i.val := by
      rw [hn, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have := per_le next.val (by omega); have := per_le k.val b1.1
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩
    rw [best_succ _ h1, ← hk, ← hn]
    split <;> rename_i c <;> simp only [spec_ok] <;> refine ⟨_, rfl, ?_⟩
    · rw [if_pos (by scalar_tac)]
    · rw [if_neg (by scalar_tac)]
  · intro it it' k e hk
    simp only [check.pieces_loop.body, e, bind_tc_ok]; exact ⟨_, rfl, hk⟩
  · intro k hk
    rw [hp, best_k1] at hk
    have := P.k1_pos
    step as ⟨b, hb⟩
    exact ⟨k, b, rfl, hk, by rw [hb, hp, hk]; rfl⟩
theorem sums_spec (p : Usize) (hp : p.val = P.products) (hP : Sized P) :
    check.sums p ⦃ r => ∃ a b, r.val = [a, b] ∧ a.val = 2 * P.k1 - 2 ∧ b.val = 2 * P.k2 ⦄ := by
  have := hP.bounds
  unfold check.sums
  step with pieces_spec p hp hP as ⟨a, b, r, e, ha, hb⟩
  step as ⟨i, hi⟩; simp only [e] at hi; obtain rfl : i = a := hi
  step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
  step as ⟨j, hj⟩; simp only [e] at hj; obtain rfl : j = b := hj
  step as ⟨i4, h4⟩
  exact ⟨_, _, rfl, by omega, by omega⟩
theorem values_spec (p : Usize) (hp : p.val = P.products) (hP : Sized P) :
    check.values p ⦃ r => r.val = 32 + 16 * P.k1 + 16 * P.k2 ⦄ := by
  have := hP.bounds
  unfold check.values check.COINS check.PAIR
  step with sums_spec p hp hP as ⟨a, b, r, e, ha, hb⟩
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩; simp only [e] at h1; obtain rfl : i1 = a := h1
  step as ⟨i2, h2⟩
  step as ⟨j, hj⟩; simp only [e] at hj; obtain rfl : j = b := hj
  step*
theorem starts_spec (c : check.Check) (hp : c.products.val = P.products) (hP : Sized P) :
    check.Check.starts c ⦃ r => ∃ a b d, r.val = [a, b, d] ∧ a.val = 3 ∧ b.val = 2 * P.k1 + 1 ∧ d.val = 2 * P.k1 + 3 ⦄ := by
  have := hP.bounds
  unfold check.Check.starts check.COINS check.PAIR
  step with sums_spec _ hp hP as ⟨a, b, r, e, ha, hb⟩
  step as ⟨i1, h1⟩; simp only [e] at h1; obtain rfl : i1 = a := h1
  step as ⟨i, hi⟩; step as ⟨j, hj⟩
  exact ⟨_, _, _, rfl, rfl, by omega, by omega⟩
open Classical in
theorem misses_spec {r : Kp} {ρ : E4} (hr : Is4 r ρ) (k : Usize) (hk : k.val ≤ 2 ^ 24) :
    check.misses r k ⦃ b => b = decide (∀ e ∈ Icc 1 k.val, ρ ≠ (e : E4)) ⦄ := by
  unfold check.misses check.misses_loop
  step as ⟨n, hn⟩
  refine span_loop _ (fun n b => b = decide (∀ e ∈ Ico 1 n, ρ ≠ (e : E4))) _ _ _ _ (by scalar_tac) (by simp) ?_ ?_
  · intro i it it' b h1 h2 e hb
    simp only [check.misses_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have hj : j.val = i.val := by rw [hj]; exact hcast_small i (by scalar_tac)
    step as ⟨f, hf⟩; step as ⟨g, hg⟩; step as ⟨t, ht⟩
    congr 2
    have h1 : 1 ≤ i.val := h1
    rw [hb, ht, hj, ← Bool.decide_and, decide_eq_decide, ← Finset.insert_Ico_right_eq_Ico_add_one h1]
    simp [and_comm]
  · intro it it' b e hb
    simp only [check.misses_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [hb, hn]; rfl⟩
theorem joined_spec (a b : Slice U8) (h : a.val.length + b.val.length ≤ Usize.max) :
    check.joined a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold check.joined
  step as ⟨i, hi⟩
  refine spec_bind (extend_spec core.clone.CloneU8 (fun _ => rfl) _ _ (by show 0 + _ ≤ _; omega)) fun o ho => ?_
  replace ho : o.val = a.val := ho
  have : o.val.length = a.val.length := by simp [ho]
  step with extend_spec core.clone.CloneU8 (fun _ => rfl) as ⟨o', ho'⟩
  simp [ho', ho]
theorem inner_spec {a b : Slice Kp} {n m : ℕ} {f g : ℕ → E4} (ha : Tab Is4 a.val n f) (hb : Tab Is4 b.val m g) (h : n ≤ m) :
    check.inner a b ⦃ r => Is4 r (∑ i ∈ range n, f i * g i) ⦄ := by
  have := ha.1
  unfold check.inner check.inner_loop
  refine spec_bind is4_zero fun z hz => ?_
  refine span_loop _ (fun k s => Is4 s (∑ i ∈ range k, f i * g i)) _ _ _ _ (by scalar_tac) (by simpa using hz) ?_ ?_
  · intro i it it' s h1 h2 e hs
    simp only [check.inner_loop.body, e, bind_tc_ok]
    step with tab_slice a i ha as ⟨x, hx⟩; step with tab_slice b i hb as ⟨y, hy⟩
    step as ⟨z, hz⟩; step as ⟨w, hw⟩
    exact ⟨_, rfl, by rwa [sum_range_succ]⟩
  · intro it it' s e hs
    simp only [check.inner_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [this] using hs⟩
theorem less_spec {z : Kp} {v : E4} {a : Slice Kp} {n : ℕ} {f : ℕ → E4} (hz : Is4 z v) (ha : Tab Is4 a.val n f) :
    check.less z a ⦃ r => Is4 r (v - ∑ i ∈ range n, f i) ⦄ := by
  have := ha.1
  unfold check.less check.less_loop
  refine span_loop _ (fun k s => Is4 s (v - ∑ i ∈ range k, f i)) _ _ _ _ (by scalar_tac) (by simpa using hz) ?_ ?_
  · intro i it it' s h1 h2 e hs
    simp only [check.less_loop.body, e, bind_tc_ok]
    step with tab_slice a i ha as ⟨x, hx⟩
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rwa [sum_range_succ, ← sub_sub]⟩
  · intro it it' s e hs
    simp only [check.less_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [this] using hs⟩
theorem part_quads (x : ℕ → E4) (e i : ℕ) (hi : i < 8) : flatten x (8 * e + i) = part (x e) i := by
  rw [flatten, show (8 * e + i) / 8 = e by omega, ← part_fin]; congr 1; show (8 * e + i) % 8 = i; omega
variable (c : check.Check) {N : ℕ} {ch : ℕ → Moulin.Fp} (hc : Tab IsP c.points.plain.val N ch)
include hc
theorem masked_spec [MoulinMajority.Rust.Ext] (link1 : link.Link) {products : Slice Kp} {n : ℕ} {H : ℕ → E4} (hp : Tab Is4 products.val n H)
    (masks : Usize) (hm : 8 * (masks.val + n) ≤ N) {post : alloc.vec.Vec U8 → Prop}
    (pad : ∀ v, Tab IsP v.val (8 * n) (flatten fun m => H m - quadAt ch (8 * (masks.val + m))) → engine.padded link1 v ⦃ post ⦄) :
    check.Check.masked c link1 products masks ⦃ post ⦄ := by
  have hl := hp.1; have := hc.1
  unfold check.Check.masked check.Check.masked_loop
  step as ⟨i, hi⟩; step as ⟨v, hv⟩
  refine spec_bind (span_loop _ (fun k v => Tab IsP v.val (8 * k) (flatten fun m => H m - quadAt ch (8 * (masks.val + m))))
    (fun v => Tab IsP v.val (8 * n) (flatten fun m => H m - quadAt ch (8 * (masks.val + m)))) _ _ _ (by scalar_tac)
    (by rw [hv]; exact Tab.nil _) ?_ ?_) pad
  · intro i it it' s h1 h2 e hs
    have := hs.1
    simp only [check.Check.masked_loop.body, e, bind_tc_ok]
    step with tab_slice products i hp as ⟨x, hx⟩; step as ⟨w, hw⟩; subst hw; step as ⟨j, hj⟩
    step with kp_at hc.deref as ⟨y, hy⟩; step as ⟨z, hz⟩; step as ⟨u, hu⟩; step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho, hu, Nat.mul_succ, Array.val_to_slice]
    refine hs.append ((is4_iff.1 hz).congr fun k hk => ?_)
    rw [part_quads _ _ _ hk, hj]
  · intro it it' s e hs
    simp only [check.Check.masked_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [hl] using hs⟩
theorem unmasked_spec {sums : Slice field.Fp} {n : ℕ} {τ : ℕ → Moulin.Fp} (hs : Tab IsP sums.val (8 * n) τ) (masks : Usize)
    (hm : 8 * (masks.val + n) ≤ N) : check.Check.unmasked c sums masks ⦃ r =>
      Tab Is4 r.val n fun e => quadAt τ (8 * e) + quadAt ch (8 * (masks.val + e)) ⦄ := by
  have := hs.1; have := hc.1
  unfold check.Check.unmasked check.Check.unmasked_loop
  step as ⟨i, hi⟩; step as ⟨v, hv⟩; step as ⟨k, hk⟩
  have hk : k.val = n := by scalar_tac
  refine span_loop _ (fun k v => Tab Is4 v.val k fun e => quadAt τ (8 * e) + quadAt ch (8 * (masks.val + e))) _ _ _ _
    (by scalar_tac) (by rw [hv]; exact Tab.nil _) ?_ ?_
  · intro i it it' s h1 h2 e hv
    have := hv.1
    simp only [check.Check.unmasked_loop.body, e, bind_tc_ok]
    step with kp_at hs as ⟨x, hx⟩; step as ⟨w, hw⟩; subst hw; step as ⟨j, hj⟩
    step with kp_at hc.deref as ⟨y, hy⟩; step as ⟨z, hz⟩; step as ⟨o, ho⟩
    exact ⟨_, rfl, ho ▸ hv.push (hj ▸ hz)⟩
  · intro it it' s e hv
    simp only [check.Check.unmasked_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hk ▸ hv⟩
end Refine.MoulinMajorityFull.Check
