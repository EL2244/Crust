import Refine.GlazeKeygen.Proof.Worker.Grid
import Refine.GlazeKeygen.Proof.Draws
import Refine.GlazeKeygen.Proof.Points
import Refine.GlazeKeygen.Proof.Algebra
/-! # tally and carry -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open ControlFlow
open Refine.Pingo.Sto (cell sget aget vget hcast32)

theorem block_iff {p u E : ℕ} (hp : 0 < p) : (256 * (u * p) ≤ E ∧ E < 256 * (u * p + p)) ↔ E / (256 * p) = u := by
  rw [Nat.div_eq_iff (by omega), show u * (256 * p) = 256 * (u * p) by ring]; omega
theorem block_mod {p u E : ℕ} (h : E / (256 * p) = u) : E - 256 * (u * p) = E % (256 * p) := by
  have := Nat.div_add_mod E (256 * p)
  rw [h, show 256 * p * u = 256 * (u * p) by ring] at this; omega
theorem bmod_mod (a : ℤ) (n : ℕ) : a.bmod (2 ^ n) ≡ a [ZMOD 2 ^ n] := by
  have := @Int.bmod_emod a (2 ^ n); push_cast at this; exact this
theorem modEq_of_eq {a b n : ℤ} (h : a = b) : a ≡ b [ZMOD n] := h ▸ Int.ModEq.refl _
theorem polys_le {c : Class} (h : Facts c) : 11 ≤ c.polys ∧ c.polys ≤ 15 := by
  have := h.sizes; unfold Class.polys; omega
theorem low_spec (x : U32) (h : x.val ≠ 0) : core.num.U32.trailing_zeros x ⦃ u => u.val < 32 ∧ x.val.testBit u.val ∧ ∀ v < u.val, x.val.testBit v = false ⦄ := by
  have hx : x.val < 2 ^ 32 := by scalar_tac
  have hlt : (List.range 32).findIdx x.val.testBit < (List.range 32).length := by
    refine List.findIdx_lt_length_of_exists ?_
    obtain ⟨v, hv⟩ := Nat.exists_testBit_of_ne_zero h
    refine ⟨v, List.mem_range.2 (by_contra fun c => ?_), hv⟩
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hv
    exact absurd hv (by simp)
  have h32 : (List.range 32).findIdx x.val.testBit < 32 := by simpa using hlt
  have e : (⟨.ofNat 32 ((List.range 32).findIdx x.val.testBit)⟩ : U32).val = (List.range 32).findIdx x.val.testBit :=
    Nat.mod_eq_of_lt (by omega)
  rw [core.num.U32.trailing_zeros, spec_ok, e]
  refine ⟨h32, by simpa using List.findIdx_getElem (w := hlt), fun v hv => ?_⟩
  simpa using List.not_of_lt_findIdx hv
theorem clear_low {n u : ℕ} (h1 : n.testBit u) (h0 : ∀ v < u, n.testBit v = false) (p : ℕ) : (n &&& (n - 1)).testBit p ↔ n.testBit p ∧ p ≠ u := by
  rw [Pingo.Kg.clear_bit, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun hp => ⟨?_, fun c => ⟨u, ?_, h1⟩⟩
  · rintro ⟨v, a, b⟩ rfl; simp [h0 v a] at b
  · by_contra n; simp [h0 p (by omega)] at hp
namespace Held
variable (k : Held) (L L' : List ℕ)
theorem dealtOf_append : k.dealtOf (L ++ L') = k.dealtOf L + k.dealtOf L' := by simp [dealtOf]
theorem weighedOf_append (e) : k.weighedOf (L ++ L') e = k.weighedOf L e + k.weighedOf L' e := by simp [weighedOf]
theorem commonOf_append (x) : k.commonOf (L ++ L') x = k.commonOf L x + k.commonOf L' x := by simp [commonOf]
theorem early (h : ∀ w ∈ L', pop w + 1 ≠ k.c.m) : k.dealtOf (L ++ L') = k.dealtOf L ∧ k.weighedOf (L ++ L') = k.weighedOf L := by
  refine ⟨?_, funext fun e => ?_⟩
  all_goals
    simp only [dealtOf_append, weighedOf_append, add_eq_left]
    refine List.sum_eq_zero ?_
    simp only [List.mem_map]; rintro _ ⟨w, hw, rfl⟩; simp [h w hw]
end Held
theorem take_snoc (l : List ℕ) {n : ℕ} (h : n < l.length) : l.take (n + 1) = l.take n ++ [l[n]!] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, getElem!_pos l n h]; rfl
theorem nats_bang {ty} (l : List (UScalar ty)) {n : ℕ} (h : n < l.length) : (nats l)[n]! = (l[n]!).val := by
  rw [getElem!_pos l n h, getElem!_pos _ n (by simpa [nats] using h)]; simp [nats]
variable [pingo.Keys]
/-- One draw is added to the block of each set bit. -/
theorem tally_one (hw : Words64) (p : Usize) (hp : 0 < p.val ∧ p.val ≤ 15) (N : ℕ) (hN : N ≤ 25) (drawn s : Slice Short) (hs : s.val.length = N * p.val)
    (x : Usize) (hx : x.val < 16 ∧ p.val * (x.val + 1) ≤ drawn.val.length) (left : U32) (hl : left.val < 2 ^ N) :
    rests.tally_loop0_loop0 p drawn s x left ⦃ r => r.val.length = N * p.val ∧ ∀ E < 256 * (N * p.val), (at' r.val E).val ≡ (at' s.val E).val +
      (if left.val.testBit (E / (256 * p.val)) then (at' drawn.val (256 * p.val * x.val + E % (256 * p.val))).val else 0) [ZMOD 2 ^ 32] ⦄ := by
  have big := Pingo.Words64.max hw
  unfold rests.tally_loop0_loop0
  refine loop.spec_decr_nat (fun y => y.2.val) (fun y => y.1.val.length = N * p.val ∧ (∀ b, y.2.val.testBit b → left.val.testBit b) ∧
    ∀ E < 256 * (N * p.val), (at' y.1.val E).val ≡ (at' s.val E).val + (if left.val.testBit (E / (256 * p.val)) ∧ ¬ y.2.val.testBit (E / (256 * p.val))
      then (at' drawn.val (256 * p.val * x.val + E % (256 * p.val))).val else 0) [ZMOD 2 ^ 32]) _ _ _ ?_ ⟨hs, fun _ h => h, fun E _ => by simp⟩
  rintro ⟨y, l⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [rests.tally_loop0_loop0.body]
  split
  · rename_i c
    have c : l.val ≠ 0 := by simpa [UScalar.eq_equiv] using c
    step with low_spec l c as ⟨u, u1, u2, u3⟩
    have uN : u.val < N := by
      by_contra n
      have := h2 _ u2
      rw [Nat.testBit_lt_two_pow (hl.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
      exact absurd this (by simp)
    have vu : (UScalar.cast .Usize u).val = u.val := by scalar_tac
    have b1 : u.val * p.val + p.val ≤ N * p.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ uN
    have b2 : N * p.val ≤ 25 * 15 := Nat.mul_le_mul hN hp.2
    have b3 : p.val * (x.val + 1) ≤ 15 * 16 := Nat.mul_le_mul hp.2 hx.1
    have b4 : p.val * (x.val + 1) = p.val * x.val + p.val := by ring
    simp only [lift, bind_tc_ok]
    step as ⟨a, ea⟩
    rw [vu] at ea
    step as ⟨b, eb⟩
    step as ⟨dst, back, d1, d2, d3⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    rw [e4] at e5
    step as ⟨src, s1, s2⟩
    have l1 : dst.length = p.val := by rw [d2]; omega
    have l2 : src.length = p.val := by rw [s2]; omega
    step with add_short_spec dst src (by omega) as ⟨z, z1, z2⟩
    step as ⟨m, em, _⟩
    have lz : z.val.length = p.val := z1.trans l1
    have vl : (l &&& m).val = l.val &&& (l.val - 1) := by rw [UScalar.val_and, em]
    refine ⟨by rw [d3]; simpa using h1, fun b hb => h2 b ((clear_low u2 u3 b).1 (vl ▸ hb)).1, fun E hE => ?_, by
      rw [vl]; have := @Nat.and_le_right l.val (l.val - 1); omega⟩
    have := h3 E hE
    rw [d3, Slice.setSlice!_val, at_put _ _ _ _ (by omega), lz, ea, vl]
    simp only [block_iff hp.1, clear_low u2 u3]
    split
    · rename_i q
      have m1 : E % (256 * p.val) < 256 * p.val := Nat.mod_lt _ (by omega)
      have m2 := (block_iff hp.1).2 q
      have m3 := block_mod q
      rw [m3, z2 _ (by omega), d1, s1, at_slice _ (by omega) (by omega), at_slice _ (by omega) (by omega)]
      rw [ea, e3, show 256 * (u.val * p.val) + E % (256 * p.val) = E by omega, ← mul_assoc, if_pos ⟨q ▸ h2 _ u2, by simp [q]⟩]
      rw [if_neg (by simp [q, u2]), add_zero] at this
      exact (bmod_mod _ 32).trans (this.add_right _)
    · rename_i q
      simpa [q] using this
  · rename_i c
    have c : l.val = 0 := by simpa [UScalar.eq_equiv] using c
    exact (spec_ok _).2 ⟨h1, fun E hE => by simpa [c] using h3 E hE⟩
section
variable (hw : Words64) {k : Held} (hf : Facts k.c) (p : Usize) (hp : p.val = k.c.polys) (batch : Slice U32) (hl : batch.length ≤ 16) (drawn : Slice Short)
  (hd : k.c.polys * batch.length ≤ drawn.length ∧ ∀ n < batch.length, ∀ e < 256 * k.c.polys,
    (at' drawn.val (256 * k.c.polys * n + e)).val = k.val (nats batch.val)[n]! e) (L : List ℕ)
include hw hf hp hl hd
theorem tally_spec (hb : ∀ w ∈ nats batch.val, w < 2 ^ (k.c.N - 1)) (s : Slice Short)
    (hs : Wraps 32 s.val (k.c.N * k.c.polys) (stack k.c.polys (k.commonOf L))) : rests.tally p batch drawn s ⦃ r =>
      Wraps 32 r.val (k.c.N * k.c.polys) (stack k.c.polys (k.commonOf (L ++ nats batch.val))) ⦄ := by
  have hz := hf.sizes
  have pp := polys_le hf
  have ln : (nats batch.val).length = batch.val.length := by simp [nats]
  unfold rests.tally
  step as ⟨n, en⟩
  have vn : n.val = k.c.N := by rw [en, show s.len.val = s.val.length from rfl, hs.1, hp, Nat.mul_div_cancel _ (by omega)]
  step as ⟨n1, e1, _⟩
  step as ⟨alone, ea, _⟩
  have va : alone.val = 2 ^ (k.c.N - 1) := by
    rw [ea, e1, vn, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (show _ ≤ 24 by omega)) (by simp [U32.size, U32.numBits]))
  unfold rests.tally_loop0
  refine index_loop _ (fun n (y : Slice Short) => Wraps 32 y.val (k.c.N * k.c.polys) (stack k.c.polys (k.commonOf (L ++ (nats batch.val).take n))))
    _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
  · intro x it it' y hx e h
    have hx : x.val < batch.val.length := hx
    simp only [rests.tally_loop0.body, e, bind_tc_ok]
    step with sget batch x hx as ⟨w, ew⟩
    have vw : (nats batch.val)[x.val]! = w.val := by rw [nats_bang _ hx, ew]
    have lw := hb w.val (vw ▸ Pingo.Sto.bang_mem (by omega))
    have : (if w = 0#u32 then ok alone else Slice.index_usize batch x) ⦃ l => l.val = if w.val = 0 then 2 ^ (k.c.N - 1) else w.val ⦄ := by
      split
      · rename_i c; simp [c, va]
      · rename_i c
        exact spec_mono (sget batch x hx) fun l el => by rw [el, ← ew, if_neg (by simpa [UScalar.eq_equiv] using c)]
    step with this as ⟨l, el⟩
    have p2 : 2 ^ (k.c.N - 1) < 2 ^ k.c.N := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have b1 : k.c.polys * (x.val + 1) ≤ k.c.polys * batch.length := Nat.mul_le_mul_left _ hx
    step with tally_one hw p (by omega) k.c.N (by omega) drawn y (hp ▸ h.1) x ⟨by simp at hl; omega, by rw [hp]; exact b1.trans hd.1⟩ l
      (by rw [el]; split <;> omega) as ⟨z, z1, z2⟩
    rw [hp] at z1 z2
    refine ⟨_, rfl, z1, fun E hE => (z2 E hE).trans ?_⟩
    rw [take_snoc _ (by omega), ← List.append_assoc, stack, Held.commonOf_append, Pi.add_apply, hd.2 _ hx _ (Nat.mod_lt _ (by omega)), vw]
    refine (h.2 E hE).add (modEq_of_eq ?_)
    have hB : E / (256 * k.c.polys) < k.c.N := Nat.div_lt_of_lt_mul (by rw [mul_assoc, mul_comm k.c.polys]; exact hE)
    generalize E / (256 * k.c.polys) = B at hB
    have bit : l.val.testBit B ↔ if B = k.c.N - 1 then w.val = 0 else w.val.testBit B := by
      rw [el]
      by_cases c : w.val = 0
      · simp [c, Nat.testBit_two_pow, eq_comm]
      · by_cases d : B = k.c.N - 1
        · simp [c, d, Nat.testBit_lt_two_pow lw]
        · simp [c, d]
    simp only [Held.commonOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← bit]
    split <;> rfl
  · intro it it' y e h
    simp only [rests.tally_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by rw [ln]; rfl)] at h⟩
/-- The pieces of a batch are added to p and f. -/
theorem carry_spec {s} (h : IsSource s k) {pl} (hq : IsPlan pl k) (f : Slice U32) (hf' : f.val = pl.factors.val)
    (hb : ∀ w ∈ nats batch.val, w ∈ k.level (k.c.m - 1)) (t : Slice Ints) (ht : t.val.length = 2 * k.c.polys ∧ ∀ e < 256 * k.c.polys,
      (at' t.val e).val ≡ k.dealtOf L e [ZMOD 2 ^ 64] ∧ let y := (at' t.val (256 * k.c.polys + e)).val; 0 ≤ y ∧ y ≤ (1 : ℕ) * q ∧ (y : Fq) = k.weighedOf L e) :
    rests.carry s f batch drawn t ⦃ r => r.val.length = 2 * k.c.polys ∧ ∀ e < 256 * k.c.polys,
      (at' r.val e).val ≡ k.dealtOf (L ++ nats batch.val) e [ZMOD 2 ^ 64] ∧
      let y := (at' r.val (256 * k.c.polys + e)).val; 0 ≤ y ∧ y ≤ (1 : ℕ) * q ∧ (y : Fq) = k.weighedOf (L ++ nats batch.val) e ⦄ := by
  clear hp p
  have big := Pingo.Words64.max hw
  have hz := hf.sizes
  have pp := polys_le hf
  have hm : 1 ≤ k.c.m := by unfold Class.m; omega
  have ln : (nats batch.val).length = batch.val.length := by simp [nats]
  have qv : (q : ℤ) = 8380417 := rfl
  unfold rests.carry
  step with IsClass.polys h.cls as ⟨p, hp⟩
  have : rests.carry_loop s ⟨0#usize, batch.len⟩ s.class f batch drawn t p ⦃ r => r.val.length = 2 * k.c.polys ∧ ∀ e < 256 * k.c.polys,
      (at' r.val e).val ≡ k.dealtOf (L ++ nats batch.val) e [ZMOD 2 ^ 64] ∧
      |(at' r.val (256 * k.c.polys + e)).val| < 2 ^ 50 ∧ ((at' r.val (256 * k.c.polys + e)).val : Fq) = k.weighedOf (L ++ nats batch.val) e ⦄ := by
    unfold rests.carry_loop
    refine index_loop _ (fun n (r : Slice Ints) => r.val.length = 2 * k.c.polys ∧ ∀ e < 256 * k.c.polys,
      (at' r.val e).val ≡ k.dealtOf (L ++ (nats batch.val).take n) e [ZMOD 2 ^ 64] ∧ |(at' r.val (256 * k.c.polys + e)).val| ≤ (n + 1) * 2 ^ 36 ∧
      ((at' r.val (256 * k.c.polys + e)).val : Fq) = k.weighedOf (L ++ (nats batch.val).take n) e) _ _ _ _ (by simp) ⟨ht.1, fun e he => ?_⟩ ?_ ?_
    · obtain ⟨a, b, c, d⟩ := ht.2 e he
      refine ⟨by simpa using a, ?_, by simpa using d⟩
      rw [abs_le]; push_cast at c; simp only [show (0#usize).val = 0 from rfl]; omega
    · intro x it it' y hx e ⟨g1, g2⟩
      have hx : x.val < batch.val.length := hx
      have x16 : x.val < 16 := by simp at hl; omega
      simp only [rests.carry_loop.body, e, bind_tc_ok, lift]
      step with sget batch x hx as ⟨w, ew⟩
      have vw : (nats batch.val)[x.val]! = w.val := by rw [nats_bang _ hx, ew]
      have mw := hb w.val (vw ▸ Pingo.Sto.bang_mem (by omega))
      obtain ⟨lw, pw⟩ := (mem_lex_range (by omega)).1 mw
      have vl := val_lt h.cls.listed h.i.2 (w := w.val) (List.mem_flatMap.2 ⟨_, List.mem_range.2 (by omega), mw⟩)
      step with with_spec s.i w (by have := h.i; omega) (lw.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) as ⟨H, eH⟩
      rw [h.i.1] at eH
      step with IsClass.n h.cls as ⟨n, en⟩
      have mH : H.val ∈ k.c.ordered := List.mem_of_mem_filter (show H.val ∈ k.held by
        rw [held_eq (by omega) h.i.2 hm, eH]; exact List.mem_map_of_mem mw)
      step with dealer_spec (by omega) hm n en H mH as ⟨d, ed⟩
      step with weight_spec hq (by omega) f hf' H as ⟨u, u1, u2⟩
      have b1 : k.c.polys * (x.val + 1) ≤ k.c.polys * batch.length := Nat.mul_le_mul_left _ hx
      have b3 : k.c.polys * (x.val + 1) ≤ 15 * 16 := Nat.mul_le_mul pp.2 x16
      have b4 : k.c.polys * (x.val + 1) = k.c.polys * x.val + k.c.polys := by ring
      have b5 : k.c.polys * batch.length ≤ drawn.val.length := hd.1
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      rw [e4, hp] at e5
      rw [hp] at e3
      step as ⟨src, s1, s2⟩
      have sv : ∀ e < 256 * k.c.polys, (at' src.val e).val = k.val w.val e := fun e he => by
        rw [s1, at_slice _ (by omega) (by omega), e3, ← mul_assoc, hd.2 _ hx e he, vw]
      step as ⟨a, back, a1, a2, a3⟩
      step with add_times_spec a _ src (by omega) as ⟨a', c1, c2⟩
      have la : a'.val.length = k.c.polys := by rw [← hp, ← a2]; exact c1
      have l1 : (back a').val.length = 2 * k.c.polys := by rw [a3]; simpa using g1
      step as ⟨b, back', d1, d2, d3⟩
      have lb : b.length = k.c.polys := by rw [d2, Slice.length, l1]; omega
      step with add_times_spec b _ src (by omega) as ⟨b', c3, c4⟩
      have lb' : b'.val.length = k.c.polys := c3.trans lb
      refine ⟨_, rfl, by rw [d3]; simpa using l1, fun e he => ?_⟩
      obtain ⟨k1, k2, k3⟩ := g2 e he
      have ve := vl e
      rw [take_snoc _ (by omega), ← List.append_assoc, Held.dealtOf_append, Held.weighedOf_append, Pi.add_apply, vw, d3, at_put _ _ _ _ (by omega),
        at_put _ _ _ _ (by omega), if_neg (by omega), if_pos (by omega), a3, at_put _ _ _ _ (by omega), if_pos (by omega), hp, Nat.add_sub_cancel_left,
        c4 e (by omega), Nat.mul_zero, Nat.sub_zero, c2 e (by omega), d1, at_drop, a3, at_put _ _ _ _ (by omega), if_neg (by omega), a1,
        at_slice _ (by omega) (by omega), Nat.mul_zero, zero_add, sv e he, hp, hcast32, IScalar.cast_fromBool_val_eq]
      have m1 : |k.val w.val e * u.val| ≤ 2 ^ 13 * 2 ^ 23 := by
        rw [abs_mul]; exact mul_le_mul ve.le (by rw [abs_le]; have : u.val < 8380417 := u1; omega) (abs_nonneg _) (by norm_num)
      rw [abs_le] at m1 k2
      rw [Int.bmod_eq_of_le (n := (at' y.val (256 * k.c.polys + e)).val + _) (by push_cast; omega) (by push_cast; omega)]
      refine ⟨(bmod_mod _ 64).trans (k1.add (modEq_of_eq ?_)), by rw [abs_le]; push_cast; omega, ?_⟩
      · have : d = s.i ↔ k.c.dealer (up k.i w.val) = k.i := by rw [UScalar.eq_equiv, ed, eH, h.i.1]
        by_cases c : d = s.i <;> simp [Held.dealtOf, c, ← this, show pop w.val + 1 = k.c.m by omega]
      · push_cast
        rw [k3, u2, eH]
        simp [Held.weighedOf, show pop w.val + 1 = k.c.m by omega, Held.grp, mul_comm]
    · intro it it' y e ⟨g1, g2⟩
      simp only [rests.carry_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by rw [ln]; rfl)] at g2
      refine (spec_ok _).2 ⟨_, rfl, g1, fun e he => ⟨(g2 e he).1, (g2 e he).2.1.trans_lt ?_, (g2 e he).2.2⟩⟩
      have : batch.len.val ≤ 16 := hl
      omega
  step with this as ⟨y, g1, g2⟩
  step as ⟨b, back, d1, d2, d3⟩
  have lb : b.length = k.c.polys := by rw [d2, Slice.length, g1]; omega
  step with settle_spec b (fun e he => by rw [d1, at_drop, hp]; exact (g2 e (by omega)).2.1) as ⟨z, z1, z2⟩
  have lz : z.val.length = k.c.polys := z1.trans lb
  refine ⟨by rw [d3]; simpa using g1, fun e he => ?_⟩
  rw [d3, at_put _ _ _ _ (by omega), at_put _ _ _ _ (by omega), if_neg (by omega), if_pos (by omega), hp, Nat.add_sub_cancel_left, z2 e (by omega), d1,
    at_drop, hp, (g2 e he).2.2]
  have := (k.weighedOf (L ++ nats batch.val) e).val_lt
  exact ⟨(g2 e he).1, by positivity, by push_cast; omega, by simp⟩
end

end Refine.GlazeKeygen
