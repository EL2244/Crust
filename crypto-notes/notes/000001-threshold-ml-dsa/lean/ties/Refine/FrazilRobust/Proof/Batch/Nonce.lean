import Refine.FrazilRobust.Proof.Batch.Describe
import Refine.SeedEngineFirm.Statement.Rest
import Refine.SeedEngine.Proof.Rings.Lanes
/-! # The points of a nonce -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open frazil.batch (Lift Kits Builder)
open frazil_robust.batch (Layout Opening Row Replies)
open seed_engine.program (Plan Program Wire Public)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof
variable {m : ℕ} {B : Bytes}

/-- Where lift i of part a begins in its part, and its weight. -/
def liftFrom (a i : ℕ) : ℕ := ∑ e ∈ Finset.range i, places a / 8 * (liftBits a e + 1)
def liftBy (m a i : ℕ) : GR m 17 := 2 ^ a * if i < 4 + a then 2 ^ i else -(2 ^ (4 + a) - 1)
theorem unpack_full {w count : ℕ} {b : Bytes} (h : 8 * b.length = w * count) : unpack w count b = some (split w count (number b)) := by
  have := (number_lt b).trans_eq (show 256 ^ b.length = 2 ^ (8 * b.length) by rw [pow_mul]; norm_num)
  rw [h] at this
  rw [unpack, if_pos ⟨by rw [mul_comm count]; omega, this⟩]
theorem unpackBits_full {count : ℕ} {b : Bytes} (h : 8 * b.length = count) : unpackBits count b = some (number b) := by
  have := (number_lt b).trans_eq (show 256 ^ b.length = 2 ^ (8 * b.length) by rw [pow_mul]; norm_num)
  rw [h] at this
  rw [unpackBits, if_pos ⟨by omega, this⟩]
theorem add_lift_spec (W : Words64) (E : SeedEngineFirm.EvenLifts) (hm : Degree m) (x ρ : Slice U64) (a i : Usize) (b : Slice U8) (ha : a.val < 2)
    (hi : i.val ≤ 4 + a.val) (hx : x.val.length = m * places a.val) (hr : ρ.val.length = m * places a.val)
    (hb : bytes b.val = B.drop (13280 * a.val + liftFrom a.val i.val)) (hl : places a.val / 8 * liftBits a.val i.val +
      (if i.val < 4 + a.val then places a.val / 8 else 0) ≤ b.val.length) :
    batch.add_lift x (a, i) b ρ ⦃ r y => (∃ l, r = .Ok l ∧ l.val = places a.val / 8 * liftBits a.val i.val + if i.val < 4 + a.val then places a.val / 8 else 0) ∧
      y.val.length = x.val.length ∧ ∀ k < places a.val,
        laneG m 17 (places a.val) y.val k = laneG m 17 (places a.val) x.val k + liftBy m a.val i.val * liftAt m B ρ.val a.val i.val k ⦄ := by
  have := huge W
  have := places_le a.val
  have := liftBits_le a.val i.val ha
  have d : 8 * (places a.val / 8) = places a.val := by unfold places; split <;> rfl
  have : places a.val / 8 * liftBits a.val i.val ≤ 192 * 17 := Nat.mul_le_mul (by omega) (by omega)
  simp only [batch.add_lift]
  step with places_spec a ha as ⟨c, hc⟩
  step with widths_spec a ha as ⟨w, hw⟩
  step as ⟨e, he⟩
  step with bits_spec a i ha as ⟨n, hn⟩
  rw [hc] at he
  step as ⟨f, hf⟩
  rw [he, hn] at hf
  refine spec_bind (Pₘ := fun (g : Usize) => g.val = if i.val < 4 + a.val then places a.val / 8 else 0) ?_ fun g hg => ?_
  · split
    · rw [if_pos (by scalar_tac)]; step as ⟨g, hg⟩; rw [hg, hc]
    · rw [if_neg (by scalar_tac)]; simp
  have g8 : g.val ≤ 192 := by rw [hg]; split <;> omega
  step with upto_spec b f (by omega) as ⟨s, hs⟩
  step with bits_spec a i ha as ⟨n', hn'⟩
  have ls : s.val.length = f.val := by rw [hs, List.length_take]; omega
  refine spec_bind (SeedEngine.Proof.take_wide_spec W s c n' (by omega) (by omega)) fun r hr' => ?_
  rw [unpack_full (by rw [bytes_length, ls, hf, hn', hc, ← mul_assoc, d, mul_comm])] at hr'
  obtain ⟨θ, rfl, hθ⟩ := matches_ok' hr'
  have lθ : θ.val.length = places a.val := by simpa [split, hc] using congrArg List.length hθ
  simp only [branch_ok, bind_tc_ok]
  step as ⟨j, hj⟩
  step with part_spec b f j (by omega) (by omega) as ⟨t, ht⟩
  step as ⟨g', hg'⟩
  have lt : t.val.length = g.val := by rw [ht, List.length_take, List.length_drop]; omega
  refine spec_bind (SeedEngine.Proof.take_bits_spec W t g' (by omega)) fun r hr' => ?_
  rw [unpackBits_full (by rw [bytes_length, lt, hg'])] at hr'
  obtain ⟨κ, rfl, k1, k2⟩ := matches_ok' hr'
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (Pₘ := fun (u : U64) => u.val = if i.val < 4 + a.val then 2 ^ (i.val + 1) else 2 ^ 64 + 2 - 2 ^ (5 + a.val)) ?_ fun u hu => ?_
  · split
    · rw [if_pos (by scalar_tac)]
      step as ⟨u, hu⟩
      have : 2 ^ (i.val + 1) < 2 ^ 7 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      rw [hu, Nat.shiftLeft_eq, ← pow_succ', Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)]
    · rw [if_neg (by scalar_tac)]
      step as ⟨u, hu⟩
      rw [core.num.U64.wrapping_sub_val_eq, hu, hw]
      obtain e | e : a.val = 0 ∨ a.val = 1 := by omega
      all_goals rw [e]; simp [U64.size, U64.numBits, UScalar.size]
  refine spec_bind (Pₘ := fun (v : U64) => (v.val : GR m 17) = liftBy m a.val i.val) ?_ fun v hv => ?_
  · have two := SeedEngine.Proof.two_pow_G m (show 17 ≤ 64 by norm_num)
    split
    · have e : a.val = 0 := by scalar_tac
      simp only [lift, bind_tc_ok]
      step as ⟨z, hz⟩
      have : (IScalar.hcast .U64 z).val = if i.val < 4 then 2 ^ i.val else 2 ^ 64 - 15 := by
        rw [IScalar.hcast_val_eq, hz, UScalar.hcast_val_eq, hu, e]
        obtain c | c | c | c | c : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
        all_goals rw [c]; decide +kernel
      rw [this, liftBy, e]
      split_ifs
      · simp
      · rw [Nat.cast_sub (by norm_num), Nat.cast_pow, Nat.cast_ofNat, two]; norm_num
    · have e : a.val = 1 := by scalar_tac
      rw [spec_ok, hu, liftBy, e]
      split_ifs
      · simp [pow_succ']
      · rw [Nat.cast_sub (by norm_num), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, two]; norm_num
  have es : bytes s.val = (B.drop (13280 * a.val + liftFrom a.val i.val)).take (places a.val / 8 * liftBits a.val i.val) := by rw [hs, bytes_take, hb, hf]
  refine spec_bind (Pₘ := fun (y : Slice U64) => y.val.length = x.val.length ∧ ∀ k < places a.val,
    laneG m 17 (places a.val) y.val k = laneG m 17 (places a.val) x.val k + liftBy m a.val i.val * liftAt m B ρ.val a.val i.val k) ?_ fun y hy => ?_
  · have sq (k : ℕ) : (nats θ.val)[k]! / 2 * 2 = (nats θ.val)[k]! - (nats θ.val)[k]! % 2 := by omega
    split
    · have c1 : i.val < 4 + a.val := by scalar_tac
      rw [if_pos c1] at hg
      refine spec_mono (E m hm x ρ θ.deref (some κ.deref) v (by simp; omega) (by simpa [lθ]) (by simpa [lθ]) (by simp; omega)) fun y ⟨y1, y2⟩ => ⟨y1, fun k hk => ?_⟩
      have := y2 17 (by norm_num) (by norm_num) k (by simpa [lθ])
      simp only [deref_val, lθ, keptBit, bit, k2, hv, sq] at this
      rw [this, liftAt, hθ, ht, bytes_take, bytes_drop, hb, es, hn', hc, hf, show j.val - places a.val / 8 * liftBits a.val i.val = places a.val / 8 by omega]
      simp [c1, liftFrom]
    · have c1 : ¬ i.val < 4 + a.val := by scalar_tac
      refine spec_mono (E m hm x ρ θ.deref none v (by simp; omega) (by simpa [lθ]) (by simpa [lθ]) (by simp)) fun y ⟨y1, y2⟩ => ⟨y1, fun k hk => ?_⟩
      have := y2 17 (by norm_num) (by norm_num) k (by simpa [lθ])
      simp only [deref_val, lθ, keptBit, hv, sq] at this
      rw [this, liftAt, hθ, es, hn', hc]
      simp [c1, liftFrom]
  step as ⟨l, hl⟩
  exact ⟨⟨_, rfl, by omega⟩, hy⟩
theorem lifted_spec (W : Words64) (E : SeedEngineFirm.EvenLifts) (n a : Usize) (hm : Degree n.val) (b : Slice U8) (ρ : Slice (alloc.vec.Vec U64)) (ha : a.val < 2)
    (hb : bytes b.val = B.drop (13280 * a.val)) (hB : B.length = 30752) (hl : 5 + a.val ≤ ρ.val.length)
    (hr : ∀ i (h : i < ρ.val.length), i < 5 + a.val → ρ.val[i].val.length = n.val * places a.val) :
    batch.lifted n a b ρ ⦃ r => ∃ x, r = .Ok x ∧ x.val.val.length = n.val * places a.val ∧ ∀ k < places a.val, laneG n.val 17 (places a.val) x.val.val k =
      ∑ i ∈ Finset.range (5 + a.val), liftBy n.val a.val i * liftAt n.val B ((ρ.val.map (·.val))[i]!) a.val i k ⦄ := by
  have := huge W
  have := places_le a.val
  have : n.val ≤ 8 := by rcases hm with e | e | e <;> omega
  have : n.val * places a.val ≤ 8 * 1536 := Nat.mul_le_mul (by omega) (by omega)
  have lb := congrArg List.length hb
  simp only [bytes_length, List.length_drop, hB] at lb
  have room : ∀ a < 2, ∀ i < 5 + a, liftFrom a i + (places a / 8 * liftBits a i + if i < 4 + a then places a / 8 else 0) ≤ 30752 - 13280 * a := by decide
  unfold batch.lifted
  step with places_spec a ha as ⟨c, hc⟩
  rw [← hc] at this
  step as ⟨l, hl'⟩
  step with zeros_spec core.clone.CloneU64 0#u64 rfl l as ⟨v, hv⟩
  step as ⟨z, hz⟩
  step with widths_spec a ha as ⟨w, hw⟩
  step as ⟨e, he⟩
  unfold batch.lifted_loop
  refine spec_bind (index_loop _ (fun i (s : zeroize.Zeroizing (alloc.vec.Vec U64) × Usize × Option Abort) => s.2.2 = none ∧
    (i < 5 + a.val → s.2.1.val = liftFrom a.val i) ∧ s.1.val.val.length = n.val * places a.val ∧ ∀ k < places a.val, laneG n.val 17 (places a.val) s.1.val.val k =
      ∑ i ∈ Finset.range i, liftBy n.val a.val i * liftAt n.val B ((ρ.val.map (·.val))[i]!) a.val i k)
    (fun s => s.2 = none ∧ s.1.val.val.length = n.val * places a.val ∧ ∀ k < places a.val, laneG n.val 17 (places a.val) s.1.val.val k =
      ∑ i ∈ Finset.range (5 + a.val), liftBy n.val a.val i * liftAt n.val B ((ρ.val.map (·.val))[i]!) a.val i k) _ _ _ (by simp)
    ⟨rfl, fun _ => by simp [liftFrom], by rw [hz, hv, List.length_replicate, hl', hc], fun k _ => by
      simpa using SeedEngine.Batch.Words.Rings.laneG_zero fun x hx => List.eq_of_mem_replicate (hv ▸ hz ▸ hx)⟩ ?_ ?_) ?_
  · rintro i it it' ⟨x, t, _⟩ hi nx ⟨rfl, s1, s2, s3⟩
    have hi : i.val < 5 + a.val := by omega
    have s1 : t.val = _ := s1 hi
    have := room _ ha _ hi
    simp only [batch.lifted_loop.body, nx, bind_tc_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none, if_true,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut, sat ρ i (by omega)]
    refine spec_bind (from_spec b t (by omega)) fun u hu => ?_
    refine spec_bind (add_lift_spec (B := B) W E hm x.val.slice _ a i u ha (by omega) s2 (by rw [deref_val]; exact hr _ _ hi)
      (by rw [hu, bytes_drop, hb, List.drop_drop, s1]) (by rw [hu, List.length_drop]; omega)) fun ⟨r, y⟩ ⟨⟨g, e1, e2⟩, y1, y2⟩ => ?_
    subst e1
    simp only [uncurry_apply_pair]
    step as ⟨t', ht'⟩
    refine ⟨_, rfl, rfl, fun h => ?_, y1.trans s2, fun k hk => ?_⟩
    · rw [if_pos (by omega)] at e2
      show t'.val = _
      rw [ht', s1, e2, liftFrom, liftFrom, Finset.sum_range_succ, Nat.mul_succ]
    · rw [Finset.sum_range_succ, ← s3 k hk, getElem!_pos _ i.val (by simp; omega), List.getElem_map]
      rw [deref_val] at y2
      exact y2 k hk
  · rintro it it' ⟨x, t, _⟩ nx ⟨rfl, -, s⟩
    simp only [batch.lifted_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, by rwa [show e.val = 5 + a.val by omega] at s⟩
  · rintro ⟨x, _⟩ ⟨rfl, s⟩
    exact (spec_ok _).2 ⟨x, rfl, s⟩
theorem lay_spec (W : Words64) (out x : Slice U64) (n a : Usize) (hn : n.val ≤ 8) (ha : a.val < 2) (ho : out.val.length = n.val * 2816)
    (hx : x.val.length = n.val * places a.val) : batch.lay out x n a ⦃ r => r.val.length = out.val.length ∧ ∀ c < n.val, ∀ k < 2816,
      r.val[c * 2816 + k]! = if 1280 * a.val ≤ k ∧ k < 1280 * a.val + places a.val then x.val[c * places a.val + (k - 1280 * a.val)]! else out.val[c * 2816 + k]! ⦄ := by
  have := huge W
  have := places_le a.val
  have fit : 1280 * a.val + places a.val ≤ 2816 := by unfold places; split <;> omega
  have := BOTH_val
  unfold batch.lay batch.lay_loop
  step with places_spec a ha as ⟨l, hl⟩
  refine index_loop _ (fun i (r : Slice U64) => r.val.length = out.val.length ∧ ∀ c < n.val, ∀ k < 2816, r.val[c * 2816 + k]! =
    if c < i ∧ 1280 * a.val ≤ k ∧ k < 1280 * a.val + places a.val then x.val[c * places a.val + (k - 1280 * a.val)]! else out.val[c * 2816 + k]!)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' y hi nx ⟨y1, y2⟩
    have : (i.val + 1) * places a.val ≤ n.val * places a.val := Nat.mul_le_mul_right _ hi
    have : n.val * places a.val ≤ 8 * 1536 := Nat.mul_le_mul hn (by omega)
    rw [Nat.add_mul, one_mul] at *
    simp only [batch.lay_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    step with places_spec 0#usize (by simp) as ⟨q, hq⟩
    have hq : q.val = 1280 := hq
    step as ⟨r, hr⟩
    step as ⟨t, ht⟩
    have et : t.val = i.val * 2816 + 1280 * a.val := by rw [ht, hp, hr, hq, BOTH_val, mul_comm]
    step as ⟨s, back, hs, ls, hback⟩
    have ls : s.val.length = y.val.length - t.val := ls
    refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec _ s (show l.val ≤ s.val.length by omega))
      fun ⟨s1, back1⟩ ⟨_, ls1, hback1⟩ => ?_
    simp only [uncurry_apply_pair]
    have c1 : l.val * i.val = i.val * places a.val := by rw [hl, mul_comm]
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    have c2 : l.val * g.val = i.val * places a.val + places a.val := by rw [hl, hg, mul_comm, Nat.add_mul, one_mul]
    step as ⟨j, hj⟩
    step with part_spec x f j (by omega) (by omega) as ⟨s2, hs2⟩
    have l2 : s2.val.length = places a.val := by rw [hs2, List.length_take, List.length_drop]; omega
    step with core.slice.Slice.copy_from_slice.step_spec _ s1 s2 (by rw [ls1]; show l.val = s2.val.length; omega) as ⟨s3, hs3⟩
    subst hs3
    refine ⟨_, rfl, by rw [hback, List.length_setSlice!, y1], fun c hc k hk => ?_⟩
    have l3 : (back1 s3).val.length = s.val.length := by rw [hback1, List.length_setSlice!]
    have : c * 2816 + k < n.val * 2816 := by omega
    rw [hback]
    by_cases c1 : c * 2816 + k < t.val
    · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), y2 c hc k hk]
      exact if_congr (by omega) rfl rfl
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), hback1]
    by_cases c2 : c * 2816 + k < t.val + places a.val
    · obtain rfl : c = i.val := by omega
      rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), if_pos (by omega), hs2, List.getElem!_take_of_lt _ _ _ (by omega), List.getElem!_drop]
      congr 1; omega
    · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), hs, List.getElem!_drop, show t.val + (c * 2816 + k - t.val) = c * 2816 + k by omega, y2 c hc k hk]
      exact if_congr (by omega) rfl rfl
  · rintro it it' y nx ⟨y1, y2⟩
    simp only [batch.lay_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, y1, fun c hc k hk => (y2 c hc k hk).trans (if_congr (by omega) rfl rfl)⟩
theorem nonceAt_eq (ρ : List (List U64)) (a k : ℕ) (h : a = if k < 1280 then 0 else 1) :
    nonceAt m B ρ k = ∑ i ∈ Finset.range (5 + a), liftBy m a i * liftAt m B ρ[5 * a + i]! a i (k - 1280 * a) := by
  rw [nonceAt, ← h, show 5 + a = 4 + a + 1 by omega, Finset.sum_range_succ, liftBy, if_neg (lt_irrefl _), mul_sub, Finset.mul_sum, sub_eq_add_neg]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (by ring)
  rw [liftBy, if_pos (Finset.mem_range.1 hi), mul_assoc]
theorem nonces (E : SeedEngineFirm.EvenLifts) : Nonces := fun W => ⟨described_spec, fun n b ρ hm hr => by
  have := huge W
  have : n.val ≤ 8 := by rcases hm with e | e | e <;> omega
  have := BOTH_val
  have at' (i) (h : i < ρ.val.length) : ρ.val[i].val.length = n.val * if i < 5 then 1280 else 1536 := hr (ρ.val[i], i) (by simp [List.mem_zipIdx_iff_getElem?])
  unfold batch.nonce
  step as ⟨l, hl⟩
  step with zeros_spec core.clone.CloneU64 0#u64 rfl l as ⟨v, hv⟩
  step as ⟨z, hz⟩
  step with described_spec as ⟨d, hd⟩
  split
  · rw [spec_ok, if_neg (by scalar_tac)]
  have lb : b.val.length = 30752 := by scalar_tac
  step with widths_spec 0#usize (by simp) as ⟨w0, h0⟩
  step with widths_spec 1#usize (by simp) as ⟨w1, h1⟩
  step as ⟨e, he⟩
  step as ⟨e', he'⟩
  split
  · rw [spec_ok, if_neg (by scalar_tac)]
  have lr : ρ.val.length = 11 := by scalar_tac
  simp only [lb, lr, and_self, if_true]
  refine spec_bind (lifted_spec (B := bytes b.val) W E n 0#usize hm b ρ (by simp) rfl (by simpa) (by simp [lr]) fun i h hi => by
    rw [at' i h, if_pos (by simpa using hi)]; rfl) ?_
  rintro _ ⟨x, rfl, x1, x2⟩
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  have lz : z.val.slice.val.length = n.val * 2816 := by show z.val.val.length = _; rw [hz, hv, List.length_replicate, hl, BOTH_val]
  refine spec_bind (lay_spec W _ x.val.deref n 0#usize (by omega) (by simp) lz (by simpa using x1)) fun p ⟨p1, p2⟩ => ?_
  step with first_spec as ⟨f, hf⟩
  step with from_spec b f (by omega) as ⟨b', hb'⟩
  step with widths_spec 0#usize (by simp) as ⟨w0', h0'⟩
  step as ⟨j, hj⟩
  have hj : j.val = 5 := by scalar_tac
  step with from_spec ρ j (by omega) as ⟨ρ', hρ⟩
  refine spec_bind (lifted_spec (B := bytes b.val) W E n 1#usize hm b' ρ' (by simp) (by rw [hb', bytes_drop, hf]; rfl) (by simpa) (by simp [hρ, lr, hj])
    fun i h hi => by simp only [hρ, List.getElem_drop]; rw [at', if_neg (by omega)]; rfl) ?_
  rintro _ ⟨y, rfl, y1, y2⟩
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (lay_spec W p y.val.deref n 1#usize (by omega) (by simp) (p1.trans lz) (by simpa using y1)) fun q ⟨q1, q2⟩ => ?_
  refine spec_bind (SeedEngine.Proof.Gr.cut_spec q 17#usize (by simp)) fun r hr => (spec_ok _).2 ⟨_, rfl, hr.trans ?_⟩
  refine Batch.planes_of hm (by norm_num) (q1.trans (p1.trans lz)) fun k hk => ?_
  simp only [show (0#usize : Usize).val = 0 from rfl, show (1#usize : Usize).val = 1 from rfl, deref_val, show places 0 = 1280 from rfl,
    show places 1 = 1536 from rfl] at x2 y2 p2 q2
  by_cases c : k < 1280
  · rw [nonceAt_eq _ 0 k (if_pos c).symm]
    refine (SeedEngine.Batch.Words.Rings.laneG_congr fun u hu => ?_).trans ((x2 k c).trans (by simp))
    rw [nats_get, nats_get, q2 u hu k hk, if_neg (by omega), p2 u hu k hk, if_pos (by omega)]; rfl
  · rw [nonceAt_eq _ 1 k (if_neg c).symm]
    refine (SeedEngine.Batch.Words.Rings.laneG_congr fun u hu => ?_).trans ((y2 (k - 1280) (by omega)).trans (Finset.sum_congr rfl fun i _ => ?_))
    · rw [nats_get, nats_get, q2 u hu k hk, if_pos (by omega)]
    · rw [hρ, List.map_drop, List.getElem!_drop, hj]⟩

end Refine.FrazilRobust.Proof.Parts
