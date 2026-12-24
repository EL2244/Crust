import Refine.RimeEarned.Proof.Groups.Run.Relay
/-! # The claims on the coordinator -/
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
variable {x : groups.public.Relay} {d : Description} {seen : List Bytes}
theorem round_call (h : IsRelay x d seen) (v : Slice (alloc.vec.Vec U8)) : groups.public.Relay.round x v ⦃ r x' =>
    Gives (fun out y => owned out.val = y.2 ∧ IsRelay x' d (seen ++ [y.1])) r (d.relay seen (owned v.val)) ∧ ∀ e, r = .Err e → x' = x ⦄ := by
  have := @usize_big
  have h3 := h.desc.cls.three
  have hN : d.ρ.N ≤ 25 := by have := h3.nums.1; omega
  have lv : (owned v.val).length = v.val.length := by simp [owned]
  have cl := common_le h3 (seen.length + 1)
  unfold groups.public.Relay.round Description.relay
  refine spec_bind (class_n h.desc.cls) fun n hn => ?_
  dsimp only
  split_ifs with c c'
  · rw [need_neg fun z => by simp [UScalar.eq_equiv, hn, ← z.1, lv] at c]; exact (spec_ok _).2 ⟨rfl, fun _ _ => rfl⟩
  · rw [need_neg fun z => by have := h.count; have : 5 ≤ (alloc.vec.Vec.len x.seen).val := c'; omega]; exact (spec_ok _).2 ⟨rfl, fun _ _ => rfl⟩
  have hv : v.val.length = d.ρ.N := by simpa [UScalar.eq_equiv, hn] using c
  have few : seen.length < 5 := by have := h.count; have : ¬ 5 ≤ (alloc.vec.Vec.len x.seen).val := c'; omega
  rw [need_pos ⟨lv.trans hv, few⟩, ok_bind]
  refine spec_bind (all_fit_call h v hv) fun b hb => ?_
  split_ifs with z
  swap
  · rw [need_neg fun q => z (hb.2 q)]; exact (spec_ok _).2 ⟨rfl, fun _ _ => rfl⟩
  have fit := hb.1 z
  rw [need_pos fit, ok_bind]
  simp only [owned_get, bytes_length] at fit
  refine spec_bind (common_call h) fun c0 hc0 => ?_
  have : n.val * c0.val ≤ 25 * 5920 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, h3'⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytes r.val = (owned v.val).flatMap (·.take (d.common (seen.length + 1))) ∧
    r.val.length = d.common (seen.length + 1) * d.ρ.N) ?_ fun all ⟨ha, la⟩ => ?_
  · unfold groups.public.Relay.round_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = ((owned v.val).take k).flatMap (·.take (d.common (seen.length + 1))) ∧
      r.val.length = d.common (seen.length + 1) * k) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' r hi e ⟨a1, a2⟩
      rw [hn] at hi
      unfold groups.public.Relay.round_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (slice_index v i (by omega)) fun w hw => spec_bind (common_call h) fun c1 hc1 => ?_
      have := fit _ hi
      rw [← hw] at this
      step as ⟨s, hs, ls⟩
      have : d.common (seen.length + 1) * (i.val + 1) ≤ 5920 * 25 := Nat.mul_le_mul cl (by omega)
      rw [Nat.mul_succ] at this
      have ls : s.val.length = d.common (seen.length + 1) := by simp only [Slice.length] at ls; omega
      step as ⟨r', hr⟩
      refine ⟨_, rfl, ?_, by rw [hr, List.length_append, a2, ls, Nat.mul_succ]⟩
      rw [hr, bytes_append, a1, take_succ_get _ _ (by omega), List.flatMap_append, List.flatMap_singleton, owned_get, ← hw, hs, List.slice, List.drop_zero, bytes_take, Nat.sub_zero, hc1]
    · rintro it it' r e ⟨a1, a2⟩
      unfold groups.public.Relay.round_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at a1, hn ▸ a2⟩
  have : d.common (seen.length + 1) * d.ρ.N ≤ 5920 * 25 := Nat.mul_le_mul cl hN
  simp only [vec_clone, bind_tc_ok]
  refine spec_bind (alloc.vec.from_elem_spec _ all n (vec_clone all)) fun o ⟨ho, lo⟩ => ?_
  let at' (i j : ℕ) := part (owned v.val)[i]! (d.common (seen.length + 1) + ∑ l ∈ range j, d.width (seen.length + 1) i l)
    (d.width (seen.length + 1) i j)
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec (alloc.vec.Vec U8) => r.val.length = d.ρ.N ∧ ∀ j < d.ρ.N,
    bytes (r.val[j]!).val = bytes all.val ++ (List.range d.ρ.N).flatMap (at' · j)) ?_ fun out ⟨o1, o2⟩ => ?_
  · unfold groups.public.Relay.round_loop1
    refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec U8)) => r.val.length = d.ρ.N ∧ ∀ j < d.ρ.N,
      bytes (r.val[j]!).val = bytes all.val ++ (List.range k).flatMap (at' · j) ∧ (r.val[j]!).val.length ≤ 2 ^ 21 * (k + 1)) _ _ _ _ (by simp)
      ⟨by rw [ho, ← hn]; simp, fun j hj => by rw [ho, getElem!_pos (List.replicate _ _) _ (by simpa [hn] using hj)]; simp; omega⟩ ?_ ?_
    · rintro i it it' r hi e ⟨a1, a2⟩
      rw [hn] at hi
      unfold groups.public.Relay.round_loop1.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
      refine spec_bind (slice_index v i (by omega)) fun w hw => spec_bind (hand_on_call h i hi _ (by rw [deref_val, hw]; exact fit _ hi) _ a1
        fun j hj => (a2 j hj).2.trans (by omega)) fun s ⟨b1, b2⟩ => (spec_ok _).2 ⟨_, rfl, b1, fun j hj => ?_⟩
      have := width_le h3 (seen.length + 1) i.val j
      have := (a2 j hj).2
      have b3 : (s.val[j]!).val = (r.val[j]!).val ++ _ := b2 j hj
      show bytes (s.val[j]!).val = _ ∧ (s.val[j]!).val.length ≤ _
      rw [b3, bytes_append, (a2 j hj).1, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc, bytes_part, deref_val,
        hw, ← owned_get, List.length_append]
      refine ⟨rfl, ?_⟩
      simp only [part, List.length_take]; omega
    · rintro it it' r e ⟨a1, a2⟩
      unfold groups.public.Relay.round_loop1.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, a1, fun j hj => hn ▸ (a2 j hj).1⟩
  have := h.count
  rw [vec_len_val] at this
  step as ⟨w, hw⟩
  refine ⟨⟨?_, h.desc, by simp [hw, owned, ← h.saw, ha], by simp; omega, fun m hm => ?_, h.len, h.parcels⟩, nofun⟩
  · refine ext_get (by simp [owned, o1]) fun j hj => ?_
    have hj : j < d.ρ.N := by simpa [owned, o1] using hj
    rw [owned_get, o2 j hj, ha, getElem!_pos (List.map _ _) j (by simpa using hj)]
    simp [at']
  · by_cases q : m = seen.length
    · rw [q, getElem!_pos (seen ++ _) _ (by simp), List.getElem_append_right le_rfl, ← la, ← bytes_length, ha]; simp
    · have hm : m < seen.length := by simp at hm; omega
      rw [← h.lens m hm, getElem!_pos (seen ++ _) _ (by simp; omega), List.getElem_append_left hm, getElem!_pos seen m hm]
theorem relayed_call (h : IsRelay x d seen) :
    groups.public.Relay.record x ⦃ (Gives (fun r y => Same r.1 y.1 ∧ bytes r.2.val = y.2) · (d.relayed seen)) ⦄ := by
  have cn := h.count
  unfold groups.public.Relay.record Description.relayed
  dsimp only
  split_ifs with c
  · rw [need_neg (by have : (alloc.vec.Vec.len x.seen).val < 4 := c; omega)]; exact (spec_ok _).2 rfl
  have four : 4 ≤ seen.length := by have : ¬ (alloc.vec.Vec.len x.seen).val < 4 := c; omega
  rw [need_pos four, ok_bind]
  simp only [vec_len_val] at cn
  have get (j : ℕ) : bytes (x.seen.val[j]!).val = seen[j]! := by rw [← h.saw, owned_get]
  refine spec_bind (vec_index _ 0#usize (by simp; omega)) fun v0 e0 => spec_bind (view_call h.desc _) fun sid hs =>
    spec_bind (vec_index _ 1#usize (by simp; omega)) fun v1 e1 => spec_bind (toss_call _ sid _) fun ⟨rho, salt⟩ ⟨t1, t2⟩ =>
    spec_bind (vec_index _ 2#usize (by simp; omega)) fun v2 e2 => spec_bind (vec_index _ 3#usize (by simp; omega)) fun v3 e3 => ?_
  have l2 := h.lens 2 (by omega)
  refine spec_bind (record_call h.desc sid rho salt _ _ (by rw [deref_val, e2, ← bytes_length]; exact (get 2).symm ▸ l2)) fun r hr => ?_
  simp only [deref_val, Std.uncurry_apply_pair, e0, e1, e2, e3] at hr hs t1 t2
  rw [t1, t2, hs, get, get, get, get] at hr
  exact try_gives hr (fun e => leave e) fun a b ⟨ab, _⟩ _ => spec_bind (kid_call _) fun k hk => (spec_ok _).2 ⟨ab, by rw [hk, deref_val, ab]⟩
end Rn
omit [rime_earned.Ext] in
theorem relays_all : Relays := fun _ C =>
  ⟨Rn.IsRelay, Rn.new_call C, fun _ _ _ v h => Rn.round_call h v, fun _ _ _ h => Rn.relayed_call h⟩
end Refine.RimeEarned.Groups
