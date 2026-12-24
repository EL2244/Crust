import Refine.MoulinMajorityFull.Proof.DrawDist
open Rust moulin_majority_full.engine.gauss
noncomputable section
namespace Refine.MoulinMajorityFull.Draw
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Shared.Games Refine.MoulinMajorityFull.Scan

def gaussOf (t : ℕ → Xof) (j n : ℕ) : ℤ := (if drawAt t j n % 2 = 1 then -1 else 1) * (Scan.size (drawAt t j n) : ℤ)
def gaOf (t : ℕ → Xof) (w : List ℕ) (i : ℕ) : ℤ := (w.zipIdx.map fun x => (x.1 : ℤ) * gaussOf t (i % 4) (i / 4 * w.length + x.2)).sum
def Unread (streams : Array hash.Stream 4#usize) (t : ℕ → Xof) : Prop :=
  ∀ j, (h : j < streams.val.length) → streams.val[j].sponge.place = 136 ∧ streams.val[j].sponge.out = t j

abbrev W := ZMod (2 ^ 64)
theorem size64 : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem cast_add (x y : U64) : ((core.num.U64.wrapping_add x y).val : W) = x.val + y.val := by
  rw [core.num.U64.wrapping_add_val_eq, size64, ZMod.natCast_mod, Nat.cast_add]
theorem cast_mul (x y : U64) : ((core.num.U64.wrapping_mul x y).val : W) = x.val * y.val := by
  rw [core.num.U64.wrapping_mul_val_eq, size64, ZMod.natCast_mod, Nat.cast_mul]
theorem cast_sub (x y : U64) : ((core.num.U64.wrapping_sub x y).val : W) = x.val - y.val := by
  have : y.val ≤ 2 ^ 64 := by scalar_tac
  rw [core.num.U64.wrapping_sub_val_eq, size64, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub this, ZMod.natCast_self]
  ring
theorem hcast_of {x : U64} {v : ℤ} (h : (x.val : W) = v) (hv : |v| < 2 ^ 62) : (UScalar.hcast .I64 x).val = v := by
  have m : ((x.val : ℤ) : W) = v := by rw [Int.cast_natCast, h]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at m
  have := abs_lt.1 hv
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_iff (by simp) |>.2 ⟨by simp [IScalarTy.numBits]; omega, by simp [IScalarTy.numBits]; omega, by simpa [IScalarTy.numBits] using m⟩

theorem zip_sum (w : List ℕ) (f : ℕ → ℤ) : (w.zipIdx.map fun x => (x.1 : ℤ) * f x.2).sum = ∑ k ∈ Finset.range w.length, w[k]! * f k := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.zipIdx_append, List.map_append, List.sum_append, ih, List.length_append, List.length_singleton, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun k hk => by simp [List.getElem?_append_left (Finset.mem_range.1 hk)]
    · simp
theorem list_sum (w : List ℕ) : (w.sum : ℤ) = ∑ k ∈ Finset.range w.length, (w[k]! : ℤ) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.sum_append, Nat.cast_add, ih, List.length_append, List.length_singleton, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun k hk => by simp [List.getElem?_append_left (Finset.mem_range.1 hk)]
    · simp
theorem biased_cast (t : ℕ → Xof) (j n : ℕ) : (biased (drawAt t j n) : ℤ) = 256 + gaussOf t j n := by
  have := size_le (drawAt t j n)
  unfold biased gaussOf
  split <;> omega
theorem gauss_le (t : ℕ → Xof) (j n : ℕ) : |gaussOf t j n| ≤ 155 := by
  have := size_le (drawAt t j n)
  unfold gaussOf
  rw [abs_le]
  split <;> omega
theorem gaOf_le (t : ℕ → Xof) (w : List ℕ) (i : ℕ) : |gaOf t w i| ≤ w.sum * 155 := by
  rw [gaOf, zip_sum w fun k => gaussOf t (i % 4) (i / 4 * w.length + k), list_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (gauss_le ..) (Nat.cast_nonneg _)
theorem gaOf_cast (t : ℕ → Xof) (w : List ℕ) (i : ℕ) : (gaOf t w i : W) =
    ∑ k ∈ Finset.range w.length, (biased (drawAt t (i % 4) (i / 4 * w.length + k)) : W) * (w[k]! : ℕ) - (w.sum * 256 : ℕ) := by
  have : gaOf t w i = ∑ k ∈ Finset.range w.length, (biased (drawAt t (i % 4) (i / 4 * w.length + k)) : ℤ) * (w[k]! : ℕ) - w.sum * 256 := by
    rw [gaOf, zip_sum w fun k => gaussOf t (i % 4) (i / 4 * w.length + k), list_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [biased_cast]; ring
  rw [this, Int.cast_sub, Int.cast_sum]
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Int.cast_ofNat, Nat.cast_ofNat]

theorem plus_spec (sums drawn : Array U64 4#usize) (limb : U32) : plus sums drawn limb ⦃ r => ∀ j < 4,
    ((r.val[j]!).val : W) = (sums.val[j]!).val + (drawn.val[j]!).val * limb.val ⦄ := by
  unfold plus
  step as ⟨l, hl⟩
  have hl : l.val = limb.val := by rw [hl]; simp
  step with at_spec as ⟨a0, ea0⟩; step with at_spec as ⟨b0, eb0⟩; step as ⟨c0, ec0⟩; step as ⟨d0, ed0⟩
  step with at_spec as ⟨a1, ea1⟩; step with at_spec as ⟨b1, eb1⟩; step as ⟨c1, ec1⟩; step as ⟨d1, ed1⟩
  step with at_spec as ⟨a2, ea2⟩; step with at_spec as ⟨b2, eb2⟩; step as ⟨c2, ec2⟩; step as ⟨d2, ed2⟩
  step with at_spec as ⟨a3, ea3⟩; step with at_spec as ⟨b3, eb3⟩; step as ⟨c3, ec3⟩; step as ⟨d3, ed3⟩
  refine four ?_ ?_ ?_ ?_
  · show (d0.val : W) = _
    rw [ed0, cast_add, ec0, cast_mul, hl, ea0, eb0]
  · show (d1.val : W) = _
    rw [ed1, cast_add, ec1, cast_mul, hl, ea1, eb1]
  · show (d2.val : W) = _
    rw [ed2, cast_add, ec2, cast_mul, hl, ea2, eb2]
  · show (d3.val : W) = _
    rw [ed3, cast_add, ec3, cast_mul, hl, ea3, eb3]

def both (low high : Array U64 4#usize) (j : ℕ) : W := (low.val[j]!).val + (high.val[j]!).val * 2 ^ 32
theorem limbs_spec (s : scan.Scan) (w : Slice U64) {t n} (h : At s t n) : limbs s w ⦃ r => At r.2 t (n + w.val.length) ∧ ∀ j < 4,
    both r.1.val[0]! r.1.val[1]! j = ∑ k ∈ Finset.range w.val.length, (biased (drawAt t j (n + k)) : W) * ((nats w.val)[k]! : ℕ) ⦄ := by
  have lp : limbs_loop ⟨0#usize, Slice.len w⟩ s w (Array.repeat 4#usize 0#u64) (Array.repeat 4#usize 0#u64) ⦃ r =>
      At r.1 t (n + w.val.length) ∧ ∀ j < 4, both r.2.1 r.2.2 j =
        ∑ k ∈ Finset.range w.val.length, (biased (drawAt t j (n + k)) : W) * ((nats w.val)[k]! : ℕ) ⦄ := by
    unfold limbs_loop
    refine span_loop _ (fun p (r : scan.Scan × Array U64 4#usize × Array U64 4#usize) => At r.1 t (n + p) ∧ ∀ j < 4, both r.2.1 r.2.2 j =
        ∑ k ∈ Finset.range p, (biased (drawAt t j (n + k)) : W) * ((nats w.val)[k]! : ℕ)) _ _ _ _ (by simp) ?_ ?_ ?_
    · refine ⟨h, fun j hj => ?_⟩
      have : (Array.repeat 4#usize 0#u64).val[j]! = 0#u64 := by simp_lists [Array.repeat_val]
      show both _ _ j = ∑ k ∈ Finset.range 0, _
      rw [Finset.sum_range_zero, both, this, show (0#u64 : U64).val = 0 from rfl, Nat.cast_zero, zero_mul, zero_add]
    · rintro p it it' ⟨s, low, high⟩ _ hp e ⟨I1, I2⟩
      have hp : p.val < w.val.length := by simpa using hp
      simp only [limbs_loop.body, e, bind_tc_ok]
      step as ⟨drawn, s1, h1, h2⟩
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step with plus_spec as ⟨low1, hl⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step with plus_spec as ⟨high1, hh⟩
      refine ⟨_, rfl, h1, fun j hj => ?_⟩
      have e0 : (nats w.val)[p.val]! = i.val := by simp [nats, hi, hp]
      have b : i.val < 2 ^ 64 := by scalar_tac
      have e1 : i1.val = i.val % 2 ^ 32 := by rw [hi1, UScalar.cast_val_eq]; rfl
      have e4 : i4.val = i.val / 2 ^ 32 := by
        rw [hi4, UScalar.cast_val_eq, hi3, hi2, ← hi, Nat.shiftRight_eq_div_pow]
        exact Nat.mod_eq_of_lt (show i.val / 2 ^ 32 < 2 ^ 32 by omega)
      have sum : (i.val : W) = i1.val + i4.val * 2 ^ 32 := by
        rw [show i.val = i1.val + i4.val * 2 ^ 32 by omega]; push_cast; rfl
      rw [Finset.sum_range_succ, ← I2 j hj, e0, sum, ← h2 j hj, both, both, hl j hj, hh j hj]
      ring
    · rintro it it' ⟨s, low, high⟩ e I
      simp only [limbs_loop.body, e, bind_tc_ok]
      rw [Slice.len_val] at I
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  unfold limbs
  step with lp as ⟨s1, low, high, h1, h2⟩
  exact ⟨h1, h2⟩

theorem row_spec (now : Usize) (bias : U64) (values : alloc.vec.Vec I64) (sums : Array (Array U64 4#usize) 2#usize) (v : ℕ → ℤ)
    (hn : now.val ≤ 4) (room : values.val.length + now.val ≤ Usize.max)
    (hv : ∀ j < now.val, |v j| < 2 ^ 62 ∧ (v j : W) = both sums.val[0]! sums.val[1]! j - bias.val) :
    sample_loop0_loop0 ⟨0#usize, now⟩ bias values sums ⦃ r =>
      ints (show alloc.vec.Vec I64 from r).val = ints values.val ++ (List.range now.val).map v ⦄ := by
  unfold sample_loop0_loop0
  refine span_loop _ (fun p (r : alloc.vec.Vec I64) => ints r.val = ints values.val ++ (List.range p).map v) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro p it it' r _ hp e I
    have len : r.val.length = values.val.length + p.val := by simpa using congrArg List.length I
    simp only [sample_loop0_loop0.body, e, bind_tc_ok]
    step with at_spec as ⟨a, ea⟩
    step with at_spec as ⟨i, ei⟩
    step with at_spec as ⟨a1, ea1⟩
    step with at_spec as ⟨i1, ei1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    have : i5.val = v p.val := by
      rw [e5]
      refine hcast_of ?_ (hv _ hp).1
      have s : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      rw [(hv _ hp).2, e4, cast_sub, e3, cast_add, e2, s, ZMod.natCast_mod, Nat.shiftLeft_eq, both, ei, ei1, ea, ea1]
      push_cast; rfl
    rw [er, List.range_succ, List.map_append, ← List.append_assoc, ← I, List.map_singleton, ← this]
    simp [ints]
  · intro it it' r e I
    simp only [sample_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem rows_spec (count : Usize) (s : scan.Scan) (w : alloc.vec.Vec U64) (bias : U64) (values : alloc.vec.Vec I64) {t}
    (h : At s t 0) (hv : values.val = []) (hb : bias.val = (nats w.val).sum * 256) (hs : (nats w.val).sum * 155 < 2 ^ 62) :
    sample_loop0 count s w bias values 0#usize ⦃ r =>
      ints (show alloc.vec.Vec I64 from r).val = (List.range count.val).map (gaOf t (nats w.val)) ⦄ := by
  unfold sample_loop0
  refine loop.spec_decr_nat (fun x => count.val - x.2.2.val) (fun (x : scan.Scan × alloc.vec.Vec I64 × Usize) =>
    x.2.2.val ≤ count.val ∧ ints x.2.1.val = (List.range x.2.2.val).map (gaOf t (nats w.val)) ∧
      (x.2.2.val < count.val → x.2.2.val % 4 = 0 ∧ At x.1 t (x.2.2.val / 4 * w.val.length))) _ _ _ ?_
    ⟨by simp, by simp [hv, ints], fun _ => ⟨by simp, by simpa using h⟩⟩
  rintro ⟨s, r, first⟩ ⟨I1, I2, I3⟩
  dsimp only at I1 I2 I3
  simp only [sample_loop0.body]
  split
  · obtain ⟨I3, I4⟩ := I3 (by scalar_tac)
    have len : r.val.length = first.val := by simpa using congrArg List.length I2
    step with limbs_spec s (alloc.vec.Vec.deref w) I4 as ⟨sums, s1, h1, h2⟩
    step as ⟨i, hi⟩
    step as ⟨now, hn⟩
    have hn : now.val = min 4 i.val := by rw [hn]; simp
    have wl : (alloc.vec.Vec.deref w).val = w.val := by simp [alloc.vec.Vec.deref]
    rw [wl] at h1 h2
    step with row_spec now bias r sums (fun j => gaOf t (nats w.val) (first.val + j)) (by omega) (by scalar_tac) (fun j hj => by
      refine ⟨(gaOf_le ..).trans_lt (by exact_mod_cast hs), ?_⟩
      rw [gaOf_cast, h2 j (by omega), hb, show (first.val + j) % 4 = j by omega, show (first.val + j) / 4 = first.val / 4 by omega,
        nats_length]) as ⟨r1, e1⟩
    step as ⟨f1, ef⟩
    have : first.val < count.val := by scalar_tac
    refine ⟨by omega, ?_, fun lt => ⟨by omega, ?_⟩, by omega⟩
    · rw [e1, I2, ef, List.range_add, List.map_append, List.map_map]; rfl
    · rwa [show f1.val / 4 = first.val / 4 + 1 by omega, Nat.add_mul, Nat.one_mul]
  · refine (spec_ok _).2 ?_
    rwa [show count.val = first.val by scalar_tac]

variable [X : MoulinMajority.Rust.Ext]
@[step] theorem in_one_word_spec (streams : Array hash.Stream 4#usize) (law : widths.Gaussian) (count : Usize) {t : ℕ → Xof}
    (hu : Unread streams t) (h : law.draws.val ≤ 20) (hs : (weightsOf law).sum * 155 < 2 ^ 62) :
    gauss.sample streams law count ⦃ v => ints (show alloc.vec.Vec I64 from v).val = (List.range count.val).map (gaOf t (weightsOf law)) ⦄ := by
  unfold gauss.sample
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have : i1.val = 2 ^ 62 := by rw [hi1]; simp [U64.size, U64.numBits]
  rw [massert, if_pos (by scalar_tac), bind_tc_ok]
  have len : streams.val.length = 4 := by simp
  have four : hash.Four.new streams ⦃ f => ∀ j < 4, f.lanes j = t j ⦄ := by
    unfold hash.Four.new hash.Four.join
    simp only [Std.lift, bind_tc_ok, Array.val_to_slice]
    rw [if_pos ⟨len.le, fun x hx => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact (hu j hj).1⟩]
    refine (spec_ok _).2 fun j hj => ?_
    simp only [if_pos hj, List.getElem?_eq_getElem (len ▸ hj), Option.map_some, Option.getD_some]
    exact (hu j _).2
  step with four as ⟨f, hf⟩
  step as ⟨s, hs'⟩
  have at0 : At s t 0 := by
    obtain ⟨a, b, c, d⟩ := hs'
    refine ⟨a, b, fun j hj => by rw [c j hj, hf j hj], fun j hj k hk le => ?_⟩
    rw [d j hj k hk le, drawAt, drawAt, hf j hj]
  step as ⟨w, hw⟩
  step as ⟨i2, hi2⟩
  have b : scan.BIAS.val = 256 := by unfold scan.BIAS; rfl
  step as ⟨bias, hb⟩
  simp only [secret.Secret.new, bind_tc_ok]
  rw [← hw] at hs ⊢
  exact rows_spec count s w bias _ at0 (by simp [alloc.vec.Vec.with_capacity]) (by rw [hb, hi2, b, hw]) hs
end Refine.MoulinMajorityFull.Draw
