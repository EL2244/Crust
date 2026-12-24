import Refine.Pingo.Proof.Seeds.Defs
import Refine.Glaze.Proof.Rotation.Loops
/-! # Sums of limbs over four lanes -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset
open Refine.Glaze.Rotation (bmod_small)

theorem lanes_val : stream.LANES.val = 4 := by simp [stream.LANES]
theorem bang {α : Type} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h
theorem wadd (x y : I128) (h : |x.val + y.val| < 2 ^ 127) : (core.num.I128.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I128.wrapping_add_val_eq]; exact bmod_small h
theorem wmul (x y : I128) (h : |x.val * y.val| < 2 ^ 127) : (core.num.I128.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I128.wrapping_mul_val_eq]; exact bmod_small h
theorem widen (x : I64) : (IScalar.cast .I128 x).val = x.val := by simp
theorem signed_word (x : U64) : (UScalar.hcast .I64 x).val = sw x := by rw [UScalar.hcast_val_eq]; rfl
theorem i64_abs (x : I64) : |x.val| ≤ 2 ^ 63 := by have := x.hBounds; rw [abs_le]; simp at this ⊢; omega
theorem clone_lanes (a : Lanes) : (core.clone.CloneArray 4#usize core.clone.CloneU64).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a fun _ _ => rfl)
  exact e

theorem vec_slice_val {α : Type} (v : alloc.vec.Vec α) (a : ℕ) (w : List α) : (v.setSlice! a w).val = v.val.setSlice! a w := by
  simp [alloc.vec.Vec.setSlice!]; rfl

theorem sums_new_spec (n : Usize) : seeds.Sums.new n ⦃ r => r.weighed.length = n.val ∧ r.plain.length = n.val ∧ r.limbs.length = n.val ∧
    ∀ a, sumAt r.weighed.val a = 0 ∧ sumAt r.plain.val a = 0 ⦄ := by
  unfold seeds.Sums.new
  step with alloc.vec.from_elem_spec core.clone.CloneI128 0#i128 n rfl as ⟨v, h1, h2⟩
  step with alloc.vec.from_elem_spec core.clone.CloneI128 0#i128 n rfl as ⟨w, h3, h4⟩
  step with alloc.vec.from_elem_spec _ _ n (clone_lanes _) as ⟨u, h5, h6⟩
  have z : ∀ a, sumAt (List.replicate n.val 0#i128) a = 0 := fun a => by
    unfold sumAt
    by_cases h : a < n.val
    · rw [bang _ _ (by simpa using h)]; simp
    · rw [getElem!_neg _ _ (by simpa using h)]; rfl
  exact ⟨h2, h4, h6, fun a => ⟨h1 ▸ z a, h3 ▸ z a⟩⟩

/-- A loop over the four lanes that adds a term of each. -/
theorem four_lanes (body : Span × I128 → Result (ControlFlow (Span × I128) I128)) (t B : ℕ → ℤ) (x : I128)
    (ht : ∀ l < 4, |t l| ≤ B l) (hx : |x.val| + ∑ l ∈ range 4, B l < 2 ^ 127)
    (hs : ∀ (l : Usize) it it' y, l.val < 4 → nextOf it = ok (some l, it') →
      body (it, y) ⦃ r => ∃ z : I128, z.val = t l.val ∧ r = .cont (it', core.num.I128.wrapping_add y z) ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) ⦃ r => r = .done y ⦄) :
    loop body (⟨0#usize, stream.LANES⟩, x) ⦃ r => r.val = x.val + ∑ l ∈ range 4, t l ⦄ := by
  have e := lanes_val
  refine index_loop body (fun k y => y.val = x.val + ∑ l ∈ range k, t l) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' y hl hn hy
    refine spec_mono (hs l it it' y (by omega) hn) ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨_, rfl, ?_⟩
    have b : |∑ i ∈ range (l.val + 1), t i| ≤ ∑ i ∈ range 4, B i :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => ht i (by simp at hi; omega)).trans
        (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun i hi _ => (abs_nonneg _).trans (ht i (by simpa using hi))))
    have s : y.val + z.val = x.val + ∑ i ∈ range (l.val + 1), t i := by rw [hy, hz, sum_range_succ, add_assoc]
    rw [wadd _ _ (by rw [s]; exact (abs_add_le _ _).trans_lt (by linarith)), s]
  · intro it it' y hn hy
    exact spec_mono (hd it it' y hn) fun _ h => ⟨y, h, by rwa [e] at hy⟩

/-- A loop that adds g i to each sum i of a slice. -/
theorem each_sum (body : Span × Slice I128 → Result (ControlFlow (Span × Slice I128) (Slice I128))) (g : ℕ → ℤ) (v : Slice I128)
    (hs : ∀ (i : Usize) it it' (y : Slice I128), i.val < v.length → y.length = v.length → nextOf it = ok (some i, it') →
      sumAt y.val i.val = sumAt v.val i.val → body (it, y) ⦃ r => ∃ z : I128, z.val = sumAt y.val i.val + g i.val ∧
        ∃ y' : Slice I128, y'.val = y.val.set i.val z ∧ r = .cont (it', y') ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) ⦃ r => r = .done y ⦄) :
    loop body (⟨0#usize, v.len⟩, v) ⦃ r => r.length = v.length ∧ ∀ i < v.length, sumAt r.val i = sumAt v.val i + g i ⦄ := by
  refine index_loop body (fun k y => y.length = v.length ∧ ∀ i, sumAt y.val i = sumAt v.val i + if i < k then g i else 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' y hi hn ⟨hl, hy⟩
    have hi : i.val < v.length := by simpa using hi
    refine spec_mono (hs i it it' y hi hl hn (by simpa using hy i.val)) ?_
    rintro _ ⟨z, hz, y', e, rfl⟩
    refine ⟨_, rfl, by simpa [e] using hl, fun j => ?_⟩
    have := hy j
    by_cases c : j = i.val
    · subst c
      rw [sumAt, e, List.set_getElem!_eq _ _ _ _ ⟨by simpa [hl] using hi, rfl⟩, hz, this]; simp
    · rw [sumAt, e, List.set_getElem!_ne _ _ _ _ (by omega), ← sumAt, this]
      exact congrArg _ (if_congr (by omega) rfl rfl)
  · intro it it' y hn ⟨hl, hy⟩
    exact spec_mono (hd it it' y hn) fun _ h => ⟨y, h, hl, fun i hi => by rw [hy, if_pos (by simpa using hi)]⟩

theorem sumAt_back (v w : List I128) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ v.length) (hw : w.length = b - a) (g : ℕ → ℤ)
    (h : ∀ i < b - a, sumAt w i = sumAt (v.slice a b) i + g (a + i)) (i : ℕ) :
    sumAt (v.setSlice! a w) i = sumAt v i + if a ≤ i ∧ i < b then g i else 0 := by
  split
  · rename_i c
    have := h (i - a) (by omega)
    rw [sumAt, List.getElem!_setSlice!_middle _ _ _ _ ⟨c.1, by omega, by omega⟩, ← sumAt, this, sumAt,
      List.getElem!_slice _ _ _ _ ⟨hb, by omega⟩, show a + (i - a) = i by omega, sumAt]
  · rw [sumAt, List.getElem!_setSlice!_same _ _ _ _ (by omega), add_zero, sumAt]

theorem weigh_spec (s : seeds.Sums) (a b : Usize) (w : Std.Array I64 4#usize) (hab : a.val ≤ b.val) (h1 : b.val ≤ s.weighed.length)
    (h2 : b.val ≤ s.limbs.length)
    (hs : ∀ i, a.val ≤ i → i < b.val → |sumAt s.weighed.val i| + 2 ^ 63 * ∑ l ∈ range 4, |(w.val[l]!).val| < 2 ^ 127) :
    seeds.Sums.weigh s a b w ⦃ r => r.plain = s.plain ∧ r.limbs = s.limbs ∧ r.weighed.length = s.weighed.length ∧ ∀ i,
      sumAt r.weighed.val i = sumAt s.weighed.val i +
        if a.val ≤ i ∧ i < b.val then ∑ l ∈ range 4, (w.val[l]!).val * limbs s.limbs.val l i else 0 ⦄ := by
  unfold seeds.Sums.weigh
  step as ⟨v, back, e1, e2, e3⟩
  step as ⟨u, f1, f2⟩
  have lu : ∀ l, ∀ i < b.val - a.val, limbs u.val l i = limbs s.limbs.val l (a.val + i) := fun l i hi => by
    rw [limbs, f1, List.getElem!_slice _ _ _ _ ⟨h2, by omega⟩, limbs]
  refine spec_bind (Pₘ := fun r : Slice I128 => r.length = v.length ∧ ∀ i < v.length, sumAt r.val i = sumAt v.val i +
    ∑ l ∈ range 4, (w.val[l]!).val * limbs u.val l i) ?_ ?_
  · unfold seeds.Sums.weigh_loop0
    refine each_sum _ _ v (fun i it it' y hi hl hn hy => ?_) fun it it' y hn => by simp [seeds.Sums.weigh_loop0.body, hn]
    simp only [seeds.Sums.weigh_loop0.body, hn, bind_tc_ok]
    step as ⟨x, hx⟩
    have vx : x.val = sumAt y.val i.val := by rw [hx, sumAt, bang _ _ (hi.trans_eq hl.symm)]
    refine spec_bind (Pₘ := fun r : I128 => r.val = x.val + ∑ l ∈ range 4, (w.val[l]!).val * limbs u.val l i.val) ?_ ?_
    · unfold seeds.Sums.weigh_loop0_loop0
      refine four_lanes _ _ (fun l => 2 ^ 63 * |(w.val[l]!).val|) x (fun l _ => ?_) ?_ (fun l it it' z hl hn => ?_)
        fun it it' y hn => by simp [seeds.Sums.weigh_loop0_loop0.body, hn]
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (limbs_abs _ _ _) (abs_nonneg _)
      · rw [← mul_sum, vx, hy, sumAt, e1, List.getElem!_slice _ _ _ _ ⟨h1, by omega⟩]
        exact hs _ (by omega) (by omega)
      · simp only [seeds.Sums.weigh_loop0_loop0.body, hn, lift, bind_tc_ok]
        step as ⟨p, hp⟩
        step as ⟨q, hq⟩
        step as ⟨c, hc⟩
        refine ⟨_, ?_, rfl⟩
        have b1 := i64_abs p
        have b2 := sw_abs c
        rw [wmul, widen, widen, signed_word, limbs, bang u.val _ (by scalar_tac), bang w.val _ (by scalar_tac), ← hp, ← hq,
          bang _ _ (by scalar_tac), ← hc]
        rw [widen, widen, signed_word, abs_mul]
        calc _ ≤ 2 ^ 63 * 2 ^ 63 := mul_le_mul b1 b2 (abs_nonneg _) (by norm_num)
          _ < _ := by norm_num
    · intro z hz
      step as ⟨y', hy'⟩
      exact ⟨z, by rw [hz, vx], y', by simp [hy'], rfl⟩
  · rintro r ⟨hl, hr⟩
    simp only [spec_ok, e3, true_and]
    refine ⟨by simp, fun i => ?_⟩
    rw [vec_slice_val]
    exact sumAt_back s.weighed.val r.val a.val b.val hab h1 (by scalar_tac)
      (fun i => ∑ l ∈ range 4, (w.val[l]!).val * limbs s.limbs.val l i)
      (fun i hi => by rw [hr i (by omega), e1]; simp only [lu _ i hi]) i

theorem add_lanes_spec (s : seeds.Sums) (a b : Usize) (w : Std.Array I64 4#usize) (hab : a.val ≤ b.val) (h1 : b.val ≤ s.plain.length)
    (h2 : b.val ≤ s.limbs.length) (hw : ∀ l < 4, (w.val[l]!).val = -1 ∨ (w.val[l]!).val = 0)
    (hs : ∀ i, a.val ≤ i → i < b.val → |sumAt s.plain.val i| < 2 ^ 126) :
    seeds.Sums.add s a b w ⦃ r => r.weighed = s.weighed ∧ r.limbs = s.limbs ∧ r.plain.length = s.plain.length ∧ ∀ i,
      sumAt r.plain.val i = sumAt s.plain.val i +
        if a.val ≤ i ∧ i < b.val then ∑ l ∈ range 4, -(w.val[l]!).val * limbs s.limbs.val l i else 0 ⦄ := by
  unfold seeds.Sums.add
  step as ⟨v, back, e1, e2, e3⟩
  step as ⟨u, f1, f2⟩
  have lu : ∀ l, ∀ i < b.val - a.val, limbs u.val l i = limbs s.limbs.val l (a.val + i) := fun l i hi => by
    rw [limbs, f1, List.getElem!_slice _ _ _ _ ⟨h2, by omega⟩, limbs]
  refine spec_bind (Pₘ := fun r : Slice I128 => r.length = v.length ∧ ∀ i < v.length, sumAt r.val i = sumAt v.val i +
    ∑ l ∈ range 4, -(w.val[l]!).val * limbs u.val l i) ?_ ?_
  · unfold seeds.Sums.add_loop0
    refine each_sum _ _ v (fun i it it' y hi hl hn hy => ?_) fun it it' y hn => by simp [seeds.Sums.add_loop0.body, hn]
    simp only [seeds.Sums.add_loop0.body, hn, bind_tc_ok]
    step as ⟨x, hx⟩
    have vx : x.val = sumAt y.val i.val := by rw [hx, sumAt, bang _ _ (hi.trans_eq hl.symm)]
    refine spec_bind (Pₘ := fun r : I128 => r.val = x.val + ∑ l ∈ range 4, -(w.val[l]!).val * limbs u.val l i.val) ?_ ?_
    · unfold seeds.Sums.add_loop0_loop0
      refine four_lanes _ _ (fun _ => 2 ^ 63) x (fun l hl => ?_) ?_ (fun l it it' z hl hn => ?_)
        fun it it' y hn => by simp [seeds.Sums.add_loop0_loop0.body, hn]
      · have := limbs_abs u.val l i.val
        rcases hw l hl with e | e <;> rw [e]
        · simpa using this
        · simp
      · have := hs (a.val + i.val) (by omega) (by omega)
        rw [vx, hy, sumAt, e1, List.getElem!_slice _ _ _ _ ⟨h1, by omega⟩, ← sumAt]
        simp only [sum_const, card_range]; norm_num at this ⊢; omega
      · simp only [seeds.Sums.add_loop0_loop0.body, hn, lift, bind_tc_ok]
        step as ⟨q, hq⟩
        step as ⟨c, hc⟩
        step as ⟨p, hp⟩
        refine ⟨_, ?_, rfl⟩
        have hp' : p.val = (w.val[l.val]!).val := by rw [hp, bang _ _ (by scalar_tac)]
        have m : p.val = if p.val = -1 then -1 else 0 := by
          rcases hw _ hl with e | e <;> rw [hp', e] <;> simp
        rw [widen, (Scalar.sign_and m _).2, signed_word, limbs, bang u.val _ (hi.trans_eq (e2.trans f2.symm)), ← hq,
          bang q.val _ (by rw [q.property]; exact hl), ← hc, ← hp']
        rcases hw _ hl with e | e <;> rw [hp', e] <;> simp
    · intro z hz
      step as ⟨y', hy'⟩
      exact ⟨z, by rw [hz, vx], y', by simp [hy'], rfl⟩
  · rintro r ⟨hl, hr⟩
    simp only [spec_ok, e3, true_and]
    refine ⟨by simp, fun i => ?_⟩
    rw [vec_slice_val]
    exact sumAt_back s.plain.val r.val a.val b.val hab h1 (by scalar_tac)
      (fun i => ∑ l ∈ range 4, -(w.val[l]!).val * limbs s.limbs.val l i)
      (fun i hi => by rw [hr i (by omega), e1]; simp only [lu _ i hi]) i

theorem field_of_spec (v : Slice I128) (a : Usize) (h : a.val + 5 ≤ v.length) :
    seeds.field_of v a ⦃ r => Is r (five (sumAt v.val) a.val : ℤ) ⦄ := by
  unfold seeds.field_of seeds.field_of_loop
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  have e : seeds.LIMBS.val = 5 := by simp [seeds.LIMBS]
  have e' : seeds.LIMB.val = 51 := by simp [seeds.LIMB]
  refine Glaze.Rotation.down_loop _ (fun k x => Is x (∑ c ∈ range (5 - k), sumAt v.val (a.val + k + c) * 2 ^ (51 * c) : ℤ)) _ _ _
    (by simpa [e] using zero_is) ?_ ?_
  · intro i it it' x hi hn hx
    simp only [seeds.field_of_loop.body, hn, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step as ⟨j, hj⟩
    step as ⟨y, hy⟩
    step as ⟨k, hk⟩
    step with add_spec g k hg.1 hk.1 as ⟨z, hz⟩
    refine ⟨z, rfl, hz.1, ?_⟩
    have vp : p.val = 2 ^ 51 := by rw [hp, e']; simp [U64.size, U64.numBits]
    rw [hz.2, hg.2, hk.2, hx.2, hf.2, vp, show 5 - i.val = 5 - (i.val + 1) + 1 by omega, sum_range_succ', hy, ← bang _ _ (by scalar_tac),
      ← sumAt, hj]
    push_cast
    rw [sum_mul]
    simp only [mul_one, add_zero, add_left_inj]
    exact sum_congr rfl fun c _ => by rw [show a.val + (i.val + 1) + c = a.val + i.val + (c + 1) by omega]; ring
  · intro it it' x hn hx
    simp only [seeds.field_of_loop.body, hn, bind_tc_ok]
    exact ⟨x, rfl, hx⟩

theorem extent_spec (hw : Words64) (m : Slice U8) (n : Usize) (hm : ∀ k ∈ m.val, k.val ≤ 63) (hl : m.length < 2 ^ 16) (hn : n.val < 2 ^ 16) :
    seeds.extent m n ⦃ w c => w.val = span (nats m.val) n.val ∧ c.val = slot (nats m.val) m.length + 5 * n.val ⦄ := by
  unfold seeds.extent
  have mx := hw.max
  have e : seeds.LIMBS.val = 5 := by simp [seeds.LIMBS]
  have hm' : ∀ k ∈ nats m.val, k ≤ 63 := fun k hk => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk; exact hm x hx
  step as ⟨l0, h0⟩
  refine spec_bind (Pₘ := fun r : Usize × Usize => r.1.val = place (nats m.val) m.length ∧ r.2.val = slot (nats m.val) m.length + 5 * n.val) ?_ ?_
  · unfold seeds.extent_loop
    refine index_loop _ (fun k (x : Usize × Usize) => x.1.val = place (nats m.val) k ∧ x.2.val = slot (nats m.val) k + 5 * n.val) _ _ _ _
      (by simp) ⟨by simp [place], by simp [slot, h0, e]⟩ ?_ ?_
    · rintro i it it' ⟨x, y⟩ hi hn ⟨hx, hy⟩
      have hi : i.val < m.val.length := by simpa using hi
      dsimp only at hx hy
      have p1 := place_le _ hm' i.val (by simp; omega)
      have p2 := slot_le (nats m.val) i.val (by simp; omega)
      simp only [seeds.extent_loop.body, hn, lift, bind_tc_ok]
      step as ⟨k, hk⟩
      have bk := hm k (hk ▸ List.getElem_mem _)
      have vk : (nats m.val)[i.val]! = k.val := by rw [bang _ _ (by simpa using hi), hk]; simp [nats]
      have s1 : params.STEP_BITS.val = 43 := by simp [params.STEP_BITS]
      have s2 : seeds.COUNTED.val = 32 := by simp [seeds.COUNTED]
      have s3 : seeds.NARROW.val = 58 := by simp [seeds.NARROW]
      have ck : (UScalar.cast .U32 k).val = k.val := by simp
      step as ⟨w, hw⟩
      rw [ck, s1] at hw
      step
      step as ⟨w2, hw2⟩
      step as ⟨w3, hw3⟩
      have c3 : (UScalar.cast .Usize w3).val = w3.val := by simp
      step as ⟨x', hx'⟩
      refine spec_bind (Pₘ := fun r : Usize => r.val = if k.val ≤ 15 then 1 else 2) ?_ fun o ho => ?_
      · by_cases c : k.val ≤ 15
        · rw [if_pos (by scalar_tac), if_pos c]; simp
        · rw [if_neg (by scalar_tac), if_neg c]; simp
      have : o.val ≤ 2 := by rw [ho]; split <;> omega
      step as ⟨y', hy'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · show x'.val = _
        rw [place_succ _ _ (by simpa using hi), vk]; omega
      · show y'.val = _
        rw [slot_succ _ _ (by simpa using hi), vk]; omega
    · rintro it it' ⟨x, y⟩ hn h
      simp only [seeds.extent_loop.body, hn, bind_tc_ok]
      exact ⟨_, rfl, by simpa using h⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy ⊢
    have p1 := place_le _ hm' m.length (by simp)
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    refine ⟨?_, hy⟩
    rw [hg, hd, hf, hx, span, nats_length]; rfl

end Sd
end Refine.Pingo
