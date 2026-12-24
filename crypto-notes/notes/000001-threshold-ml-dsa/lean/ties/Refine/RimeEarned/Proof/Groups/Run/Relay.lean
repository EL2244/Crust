import Refine.RimeEarned.Proof.Groups.Run.Joined
import Refine.RimeEarned.Statement.GroupsRunCalls
/-! # The coordinator of the five rounds -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn
omit [rime_earned.Ext] in section
theorem ordered_le (h3 : Three ρ) : (ordered (all ρ.N) ρ.h).length ≤ 53130 := by
  have := h3.nums.1
  rw [ordered_length, size, members_all (by omega), List.length_range]
  rcases this with ⟨-, a, b⟩ | ⟨-, a, b | b⟩ <;> rw [a, b] <;> decide +kernel
theorem width_le {d : Description} (h3 : Three d.ρ) (n i j : ℕ) : d.width n i j ≤ 2 ^ 21 := by
  have := (List.length_filter_le (fun H => decide (dealer d.ρ H = i ∧ H.testBit j)) (ordered (all d.ρ.N) d.ρ.h)).trans (ordered_le h3)
  have := h3.nums.2.1
  unfold Description.width handed
  split_ifs <;> omega
theorem widths_le {d : Description} (f : ℕ → ℕ) (hf : ∀ j, f j ≤ 2 ^ 21) (k : ℕ) : ∑ j ∈ range k, f j ≤ k * 2 ^ 21 :=
  (sum_le_card_nsmul _ _ _ fun j _ => hf j).trans (by simp)
theorem common_le {d : Description} (h3 : Three d.ρ) (n : ℕ) : d.common n ≤ 5920 := by
  have := h3.nums.2.2.1
  unfold Description.common
  split_ifs <;> omega
theorem place_eq {N i j i' j' : ℕ} (hj : j < N) (hj' : j' < N) : N * i + j = N * i' + j' ↔ i = i' ∧ j = j' :=
  ⟨fun e => by
    have a := congrArg (· / N) e; have b := congrArg (· % N) e
    simp only [Nat.mul_add_div (by omega : N > 0), Nat.div_eq_of_lt, hj, hj', Nat.mul_add_mod, Nat.mod_eq_of_lt, add_zero] at a b
    exact ⟨a, b⟩, fun e => by rw [e.1, e.2]⟩
theorem place_lt {N i j : ℕ} (hi : i < N) (hj : j < N) : N * i + j < N * N := by nlinarith
end
theorem add_parcels_call (h3 : Three ρ) (n : Usize) (hn : n.val = ρ.N) (H : U32) (hH : H.val ∈ ordered (all ρ.N) ρ.h) (v : Slice Usize)
    (hl : v.val.length = ρ.N * ρ.N) (hb : ∀ i < ρ.N, ∀ j < ρ.N, (v.val[ρ.N * i + j]!).val ≤ 2 ^ 22) :
    groups.public.add_parcels n H v ⦃ r => r.val.length = ρ.N * ρ.N ∧ ∀ i < ρ.N, ∀ j < ρ.N, (r.val[ρ.N * i + j]!).val =
      (v.val[ρ.N * i + j]!).val + if dealer ρ H.val = i ∧ H.val.testBit j then 32 else 0 ⦄ := by
  have := @usize_big
  have hN : ρ.N ≤ 25 := by have := h3.nums.1; omega
  unfold groups.public.add_parcels groups.public.add_parcels_loop
  refine spec_bind (dealer_call h3 n hn H hH) fun f ⟨hf, lt, _⟩ => ?_
  refine index_loop _ (fun k (r : Slice Usize) => r.val.length = ρ.N * ρ.N ∧ ∀ i < ρ.N, ∀ j < ρ.N, (r.val[ρ.N * i + j]!).val =
    (v.val[ρ.N * i + j]!).val + if j < k ∧ dealer ρ H.val = i ∧ H.val.testBit j then 32 else 0) _ _ _ _ (by simp) ⟨hl, by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨a1, a2⟩
    rw [hn] at hj
    have pl := place_lt lt hj
    have : ρ.N * ρ.N ≤ 25 * 25 := Nat.mul_le_mul hN hN
    unfold groups.public.add_parcels_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨s, hs, _⟩
    have bit : (UScalar.cast .Usize (s &&& 1#u32)).val = if H.val.testBit j.val then 1 else 0 := by
      have : (s &&& 1#u32).val = s.val % 2 ^ 1 := Scalar.and_low (by rfl)
      rw [show (UScalar.cast .Usize (s &&& 1#u32)).val = (s &&& 1#u32).val by simp, this, hs, Nat.testBit_eq_decide_div_mod_eq,
        Nat.shiftRight_eq_div_pow]
      by_cases c : H.val / 2 ^ j.val % 2 = 1 <;> simp [c]; omega
    have b1 : (UScalar.cast .Usize (s &&& 1#u32)).val ≤ 1 := by rw [bit]; split_ifs <;> omega
    generalize UScalar.cast .Usize (s &&& 1#u32) = w at bit b1
    have nf : n.val * f.val + j.val ≤ 625 := by rw [hn]; omega
    step as ⟨i3, h3'⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    rw [h4, hn] at h5
    refine spec_bind (slice_index r i5 (by omega)) fun y hy => ?_
    have ey := a2 _ lt _ hj
    rw [if_neg (by omega), ← h5, ← hy] at ey
    have := hb _ lt _ hj
    rw [bit] at h3'
    have : y.val + i3.val ≤ 2 ^ 23 := by rw [ey, h3', h5]; split_ifs <;> omega
    step as ⟨i7, h7⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, a1], fun i hi l hl' => ?_⟩
    rw [hr, Slice.set_val_eq, get_set _ _ _ _ (by omega), h5]
    split_ifs with c c'
    · obtain ⟨rfl, rfl⟩ := (place_eq hl' hj).1 c
      rw [h7, ey, h3', h5, if_pos c'.2.2]
    · obtain ⟨rfl, rfl⟩ := (place_eq hl' hj).1 c
      rw [h7, ey, h3', h5, if_neg fun z => c' ⟨by omega, hf.symm, z⟩]
    · rw [a2 i hi l hl', if_pos]
      rename_i c'
      exact ⟨lt_of_le_of_ne (by omega) fun z => c (by rw [z, hf, c'.2.1]), c'.2⟩
    · rw [a2 i hi l hl', if_neg]
      rename_i c'
      exact fun z => c' ⟨by omega, z.2⟩
  · rintro it it' r e ⟨a1, a2⟩
    unfold groups.public.add_parcels_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, a1, fun i hi j hj => by rw [a2 i hi j hj]; simp [hn, hj]⟩
structure IsRelay (x : groups.public.Relay) (d : Description) (seen : List Bytes) : Prop where
  (desc : IsDesc x.d d) (saw : owned x.seen.val = seen) (few : seen.length ≤ 5)
  (lens : ∀ n < seen.length, seen[n]!.length = d.common (n + 1) * d.ρ.N) (len : x.parcels.val.length = d.ρ.N * d.ρ.N)
  (parcels : ∀ i < d.ρ.N, ∀ j < d.ρ.N, (x.parcels.val[d.ρ.N * i + j]!).val = 1568 + 32 * (handed d.ρ i j).length + 32)
theorem new_call (C : Laws φ) (b : Slice U8) : groups.public.Relay.new b ⦃ (Gives (IsRelay · · []) · (forRuns φ (bytes b.val))) ⦄ := by
  have := @usize_big
  unfold groups.public.Relay.new
  rw [← bind_pure (forRuns φ _)]
  refine spec_bind (for_runs_spec C b) fun r hr => try_gives hr (fun e => leave e) fun x d h _ => ?_
  have h3 := h.cls.three
  have hN : d.ρ.N ≤ 25 := by have := h3.nums.1; omega
  have : d.ρ.N * d.ρ.N ≤ 25 * 25 := Nat.mul_le_mul hN hN
  have ol := ordered_le h3
  refine spec_bind (class_n h.cls) fun n hn => spec_bind (all_spec n (by omega)) fun a ha => spec_bind (class_h h.cls) fun hh hhh =>
    spec_bind (subsets_spec a hh (by rw [ha, size, members_all (by omega)]; simp; omega)) fun l hl => ?_
  rw [ha, hn, hhh] at hl
  unfold capped.ext.KEM
  step as ⟨i2, h2⟩
  have : n.val * n.val ≤ 625 := by rw [hn]; omega
  step as ⟨i3, h3'⟩
  step as ⟨v, hv, lv⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Usize => r.val.length = d.ρ.N * d.ρ.N ∧ ∀ i < d.ρ.N, ∀ j < d.ρ.N,
    (r.val[d.ρ.N * i + j]!).val = 1568 + 32 * (handed d.ρ i j).length + 32) ?_
    fun r hr => (spec_ok _).2 ⟨h, rfl, by simp, by simp, hr.1, hr.2⟩
  unfold groups.public.Relay.new_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => r.val.length = d.ρ.N * d.ρ.N ∧ ∀ i < d.ρ.N, ∀ j < d.ρ.N,
    (r.val[d.ρ.N * i + j]!).val = 1600 + 32 * (((nats l.val).take k).filter fun H => dealer d.ρ H = i ∧ H.testBit j).length)
    _ _ _ _ (by simp) ⟨by rw [← hn, ← h3']; exact lv, fun i hi j hj => ?_⟩ ?_ ?_
  · rw [hv, getElem!_pos (List.replicate _ _) _ (by simpa [h3', hn] using place_lt hi hj), List.getElem_replicate, h2]; rfl
  · rintro k it it' r hk e ⟨a1, a2⟩
    have hk : k.val < (nats l.val).length := by simpa using hk
    unfold groups.public.Relay.new_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (vec_index l k (by simpa using hk)) fun H hH => ?_
    have eH : (nats l.val)[k.val]! = H.val := by
      rw [hH, getElem!_pos (nats l.val) _ hk, getElem!_pos l.val _ (by simpa using hk)]; simp [nats]
    refine spec_bind (add_parcels_call h3 n hn H (by rw [← hl, ← eH]; exact get_mem hk) _ a1 fun i hi j hj => ?_) fun s ⟨b1, b2⟩ =>
      (spec_ok _).2 ⟨_, rfl, b1, fun i hi j hj => ?_⟩
    · have := (List.length_filter_le (fun H => decide (dealer d.ρ H = i ∧ H.testBit j)) ((nats l.val).take k.val)).trans
        ((List.length_take_le' _ _).trans (hl ▸ ol))
      have := a2 i hi j hj
      show (r.val[d.ρ.N * i + j]!).val ≤ _
      omega
    · show (s.val[d.ρ.N * i + j]!).val = _
      rw [b2 i hi j hj, take_succ_get _ _ hk, List.filter_append, List.length_append, eH, List.filter_singleton]
      have := a2 i hi j hj
      show (r.val[d.ρ.N * i + j]!).val + _ = _
      by_cases c : dealer d.ρ H.val = i ∧ H.val.testBit j <;> simp only [c, decide_true, decide_false, cond_true, cond_false, if_true, if_false,
        List.length_singleton, List.length_nil, and_self] <;> omega
  · rintro it it' r e ⟨a1, a2⟩
    unfold groups.public.Relay.new_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, a1, fun i hi j hj => ?_⟩
    rw [a2 i hi j hj, List.take_of_length_le (by simp), hl, handed]; omega
variable {x : groups.public.Relay} {d : Description} {seen : List Bytes}
theorem IsRelay.count (h : IsRelay x d seen) : (alloc.vec.Vec.len x.seen).val = seen.length := by simp [← h.saw, owned]
theorem common_call (h : IsRelay x d seen) : groups.public.Relay.common_len x ⦃ r => r.val = d.common (seen.length + 1) ⦄ := by
  have k8 := h.desc.cls.three.nums.2.2.1
  unfold groups.public.Relay.common_len Description.common
  simp only [h.count]
  generalize seen.length = n
  split
  · exact spec_mono (opening_len_call h.desc) fun r hr => by rw [hr, k8]; rfl
  · exact (spec_ok _).2 (by simp [capped.ext.SIGNATURE])
  · next e e' => exact (spec_ok _).2 (by rw [if_neg fun z => e (by omega), if_neg fun z => e' (by omega)]; rfl)
theorem part_call (h : IsRelay x d seen) (i j : Usize) (hi : i.val < d.ρ.N) (hj : j.val < d.ρ.N) :
    groups.public.Relay.part_len x i j ⦃ r => r.val = d.width (seen.length + 1) i.val j.val ⦄ := by
  have := @usize_big
  obtain ⟨nums, l7, -⟩ := h.desc.cls.three.nums
  have hN : d.ρ.N ≤ 25 := by omega
  have : d.ρ.N * d.ρ.N ≤ 25 * 25 := Nat.mul_le_mul hN hN
  have pl := place_lt hi hj
  unfold groups.public.Relay.part_len Description.width
  simp only [h.count]
  generalize seen.length = n
  by_cases c : i = j
  · simp only [c, if_true, true_or]; exact (spec_ok _).2 rfl
  have c' : i.val ≠ j.val := fun e => c (UScalar.eq_of_val_eq e)
  simp only [c, c', if_false, false_or]
  split
  · refine spec_bind (class_n h.desc.cls) fun n hn => ?_
    have : n.val * i.val + j.val ≤ 625 := by rw [hn]; omega
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [ha, hn] at hb
    exact spec_mono (vec_index _ b (by rw [h.len]; omega)) fun r hr => by rw [hr, hb, h.parcels _ hi _ hj]; simp
  · exact (spec_ok _).2 (by simp)
  · refine spec_bind (sent_len_call h.desc i j hi hj) fun a ha => ?_
    have : a.val ≤ 4480 := by rw [ha]; split_ifs <;> omega
    step as ⟨b, hb⟩
    rw [hb, ha, l7]
    by_cases z : Derives d.ρ i.val j.val <;> simp [z]
  · next m e0 e1 e2 =>
    have : 4 ≤ n + 1 := by
      by_contra z
      have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      tauto
    exact (spec_ok _).2 (by rw [if_pos this]; rfl)
theorem message_call (h : IsRelay x d seen) (i : Usize) (hi : i.val < d.ρ.N) : groups.public.Relay.message_len x i
    ⦃ r => r.val = d.common (seen.length + 1) + ∑ j ∈ range d.ρ.N, d.width (seen.length + 1) i.val j ⦄ := by
  have := @usize_big
  have h3 := h.desc.cls.three
  have hN : d.ρ.N ≤ 25 := by have := h3.nums.1; omega
  unfold groups.public.Relay.message_len groups.public.Relay.message_len_loop
  refine spec_bind (common_call h) fun c hc => spec_bind (class_n h.desc.cls) fun n hn => ?_
  refine index_loop _ (fun k (r : Usize) => r.val = d.common (seen.length + 1) + ∑ j ∈ range k, d.width (seen.length + 1) i.val j)
    _ _ _ _ (by simp) (by simpa using hc) ?_ ?_
  · rintro j it it' r hj e a1
    unfold groups.public.Relay.message_len_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (part_call h i j hi (hn ▸ hj)) fun w hw => ?_
    have := widths_le (d := d) _ (width_le h3 (seen.length + 1) i.val) j.val
    have := width_le h3 (seen.length + 1) i.val j.val
    have := common_le h3 (seen.length + 1)
    step as ⟨s, hs⟩
    exact ⟨_, rfl, by rw [hs, a1, hw, sum_range_succ, add_assoc]⟩
  · rintro it it' r e a1
    unfold groups.public.Relay.message_len_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ a1⟩
theorem all_fit_call (h : IsRelay x d seen) (v : Slice (alloc.vec.Vec U8)) (hv : v.val.length = d.ρ.N) : groups.public.Relay.all_fit x v
    ⦃ r => r = true ↔ ∀ i < d.ρ.N, (owned v.val)[i]!.length = d.common (seen.length + 1) + ∑ j ∈ range d.ρ.N, d.width (seen.length + 1) i j ⦄ := by
  unfold groups.public.Relay.all_fit groups.public.Relay.all_fit_loop
  refine spec_mono (all_loop _ (fun i => (owned v.val)[i]!.length =
    d.common (seen.length + 1) + ∑ j ∈ range d.ρ.N, d.width (seen.length + 1) i j) _ _ _ (by simp) ?_ ?_) fun r hr => by simpa [hv] using hr
  · intro i it it' y _ hi e
    have hi : i.val < v.val.length := by simpa using hi
    unfold groups.public.Relay.all_fit_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (slice_index v i hi) fun w hw => spec_bind (message_call h i (hv ▸ hi)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_iff, UScalar.eq_equiv, hz, owned_get, ← hw]; simp
  · intro it it' y e
    unfold groups.public.Relay.all_fit_loop.body
    simp [e]
theorem hand_on_call (h : IsRelay x d seen) (i : Usize) (hi : i.val < d.ρ.N) (b : Slice U8)
    (hb : b.val.length = d.common (seen.length + 1) + ∑ j ∈ range d.ρ.N, d.width (seen.length + 1) i.val j)
    (out : Slice (alloc.vec.Vec U8)) (ho : out.val.length = d.ρ.N) (hl : ∀ j < d.ρ.N, (out.val[j]!).val.length ≤ 2 ^ 30) :
    groups.public.Relay.hand_on x i b out ⦃ r => r.val.length = d.ρ.N ∧ ∀ j < d.ρ.N, (r.val[j]!).val = (out.val[j]!).val ++
      part b.val (d.common (seen.length + 1) + ∑ l ∈ range j, d.width (seen.length + 1) i.val l) (d.width (seen.length + 1) i.val j) ⦄ := by
  have := @usize_big
  have h3 := h.desc.cls.three
  unfold groups.public.Relay.hand_on groups.public.Relay.hand_on_loop
  refine spec_bind (common_call h) fun c hc => ?_
  refine index_loop _ (fun k (r : Slice (alloc.vec.Vec U8) × groups.public.Reader) => r.1.val.length = d.ρ.N ∧
    r.2.at.val = d.common (seen.length + 1) + ∑ l ∈ range k, d.width (seen.length + 1) i.val l ∧ ∀ j < d.ρ.N, (r.1.val[j]!).val =
      (out.val[j]!).val ++ if j < k then part b.val (d.common (seen.length + 1) + ∑ l ∈ range j, d.width (seen.length + 1) i.val l)
        (d.width (seen.length + 1) i.val j) else []) _ _ _ _ (by simp) ⟨ho, by simpa using hc, by simp⟩ ?_ ?_
  · rintro j it it' ⟨r, at'⟩ hj e ⟨a1, a2, a3⟩
    have hj : j.val < d.ρ.N := by simpa [ho] using hj
    dsimp only at a1 a2 a3
    unfold groups.public.Relay.hand_on_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨w, back, hw, hback⟩
    have : ∑ l ∈ range (j.val + 1), d.width (seen.length + 1) i.val l ≤ ∑ l ∈ range d.ρ.N, d.width (seen.length + 1) i.val l :=
      sum_le_sum_of_subset (range_subset_range.2 hj)
    rw [sum_range_succ] at this
    refine spec_bind (part_call h i j hi hj) fun n hn => spec_bind (take_call at' b n (by omega)) fun ⟨s, r1⟩ ⟨s1, s2⟩ => ?_
    have ew : w.val = (out.val[j.val]!).val := by
      have := a3 _ hj; rwa [if_neg (by omega), List.append_nil, getElem!_pos r.val _ (by omega), ← hw] at this
    have := hl _ hj
    have := width_le h3 (seen.length + 1) i.val j.val
    simp only [Std.uncurry_apply_pair] at s1 s2 ⊢
    step as ⟨w1, h1⟩
    · rw [ew, s1, part_len (by omega)]; omega
    refine ⟨_, rfl, by simp [hback, a1], by dsimp only; rw [s2, a2, hn, sum_range_succ, add_assoc], fun l hl' => ?_⟩
    dsimp only
    rw [hback, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split_ifs with z z' z'
    · rw [h1, ew, s1, a2, hn, z]
    · omega
    · rw [a3 l hl', if_pos (by omega)]
    · rw [a3 l hl', if_neg (by omega)]
  · rintro it it' ⟨r, at'⟩ e ⟨a1, _, a3⟩
    unfold groups.public.Relay.hand_on_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, a1, fun j hj => by rw [a3 j hj, if_pos (by simpa [ho] using hj)]⟩
end Rn
end Refine.RimeEarned.Groups
