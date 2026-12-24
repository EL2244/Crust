import Refine.MoulinMajorityFull.Proof.PackedCheckFirst
import Refine.MoulinMajorityFull.Proof.PackedCheckOmega
import Refine.MoulinMajorityFull.Proof.PackedCheckWeightsCode
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
open Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed moulin_majority_full.field
open moulin_majority_full.hadamard
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

theorem omega_byslot {factors : Slice field.Kp} {weights : alloc.vec.Vec field.Fp} {k : Usize} {F : ℕ → Check.Kp} {W : ℕ → Moulin.Fp}
    (hf : Check.Tab Check.Is4 factors.val k.val F) (hw : Check.Tab Check.IsP weights.val k.val W) :
    packed.weights.omega_loop2 ⟨0#usize, k⟩ factors weights (alloc.vec.Vec.with_capacity field.Kp k) ⦃ b =>
      Check.Tab Check.Is4 b.val k.val fun s => W s • (F s)⁻¹ ⦄ := by
  unfold packed.weights.omega_loop2
  refine Check.span_loop _ (fun j (b : alloc.vec.Vec field.Kp) => Check.Tab Check.Is4 b.val j fun s => W s • (F s)⁻¹)
    _ _ _ _ (by scalar_tac) (by simpa [alloc.vec.Vec.with_capacity] using Check.Tab.nil (R := Check.Is4) _) ?_ ?_
  · rintro s it it' b - hlt e1 hb
    simp only [packed.weights.omega_loop2.body, e1, bind_tc_ok]
    step with Check.tab_slice factors s hf hlt as ⟨a, ha⟩
    step with inverse_spec a ha.1 as ⟨ia, hia, eia⟩
    step with tab_vec_usize weights s hw hlt as ⟨w, hw1⟩
    step as ⟨f, hf1, ef⟩
    step as ⟨b1, eb1⟩
    refine ⟨b1, rfl, ?_⟩
    rw [eb1]
    exact hb.push ⟨hf1, by rw [ef, eia, ha.2, hw1.2]⟩
  · rintro it it' b e1 hb
    simp only [packed.weights.omega_loop2.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hb⟩

theorem omega_total {held byslot : alloc.vec.Vec field.Kp} {k c i : Usize} {H B : ℕ → Check.Kp} {n : ℕ}
    (hh : Check.Tab Check.Is4 held.val n H) (hb : Check.Tab Check.Is4 byslot.val k.val B)
    (hi : i.val < c.val) (hn : c.val * k.val ≤ n) :
    packed.weights.omega_loop3_loop0 ⟨0#usize, k⟩ c held byslot i zF ⦃ t =>
      Check.Is4 t (∑ s ∈ range k.val, H (c.val * s + i.val) * B s) ⦄ := by
  unfold packed.weights.omega_loop3_loop0
  have z := zF_is
  refine Check.span_loop _ (fun j (x : field.Kp) => Check.Is4 x (∑ s ∈ range j, H (c.val * s + i.val) * B s)) _ _ _ _
    (by scalar_tac) ⟨z.1, by simp [z.2]⟩ ?_ ?_
  · rintro s it it' x - hlt e1 hx
    have hci : c.val * s.val + i.val < n := by nlinarith
    simp only [packed.weights.omega_loop3_loop0.body, e1, bind_tc_ok]
    step as ⟨i1, ei1⟩
    step as ⟨i2, ei2⟩
    step with tab_vec_usize held i2 hh (by rw [ei2, ei1]; exact hci) as ⟨a, ha⟩
    step with tab_vec_usize byslot s hb hlt as ⟨b, hb1⟩
    step as ⟨f, hf, ef⟩
    step as ⟨y, hy, ey⟩
    refine ⟨y, rfl, hy, ?_⟩
    rw [ey, ef, hx.2, ha.2, hb1.2, sum_range_succ, ei2, ei1]
  · rintro it it' x e1 hx
    simp only [packed.weights.omega_loop3_loop0.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

theorem omega_out {held byslot : alloc.vec.Vec field.Kp} {k c : Usize} {H B : ℕ → Check.Kp} {n : ℕ}
    (hh : Check.Tab Check.Is4 held.val n H) (hb : Check.Tab Check.Is4 byslot.val k.val B) (hn : c.val * k.val ≤ n) :
    packed.weights.omega_loop3 ⟨0#usize, c⟩ k c held byslot (alloc.vec.Vec.with_capacity field.Kp c) ⦃ o =>
      Check.Tab Check.Is4 o.val c.val fun i => ∑ s ∈ range k.val, H (c.val * s + i) * B s ⦄ := by
  unfold packed.weights.omega_loop3
  refine Check.span_loop _ (fun j (o : alloc.vec.Vec field.Kp) => Check.Tab Check.Is4 o.val j fun i =>
      ∑ s ∈ range k.val, H (c.val * s + i) * B s) _ _ _ _ (by scalar_tac)
    (by simpa [alloc.vec.Vec.with_capacity] using Check.Tab.nil (R := Check.Is4) _) ?_ ?_
  · rintro i it it' o - hlt e1 ho
    simp only [packed.weights.omega_loop3.body, e1, zero_eq, bind_tc_ok]
    step with omega_total hh hb hlt hn as ⟨tt, htt⟩
    step as ⟨o1, eo1⟩
    refine ⟨o1, rfl, ?_⟩
    rw [eo1]
    exact ho.push htt
  · rintro it it' o e1 ho
    simp only [packed.weights.omega_loop3.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
theorem tab_of_map {l : List U64} {L : List Moulin.Fp} (hl : l.map fpOf = L) (hg : ∀ y ∈ l, FpOk y) :
    Check.Tab Check.IsP l L.length fun s => L.getD s 0 := by
  subst hl
  refine ⟨by simp, fun i hi => ⟨hg _ (List.getElem_mem _), ?_⟩⟩
  show fpOf l[i] = (l.map fpOf).getD i 0
  simp [List.getD_eq_getElem?_getD, hi]

theorem omega_spec {G : Setup} (t : MoulinMajority.Task G) (hk0 : 0 < t.slots) (hk : t.slots ≤ 256) {r : field.Kp} {ρ σ : Check.Kp} (hr : Check.Is4 r ρ)
    {factors : Slice field.Kp} (hf : Check.Tab Check.Is4 factors.val t.slots fun s => σ ^ (s + 1))
    {slots : Slice field.Fp} (hs : ∀ y ∈ slots.val, FpOk y) (hsl : slots.val.map fpOf = slotPts t.slots)
    {a : U64} {x : ℕ} (ha : FpOk a) (hax : fpOf a = (x : Moulin.Fp)) :
    packed.weights.omega r factors slots a ⦃ o => Check.Tab Check.Is4 o.val (polysPerUnit t) fun i => mixWeight t ρ σ i x ⦄ := by
  have hfl := hf.len
  unfold packed.weights.omega
  step*
  have hK : factors.len.val = t.slots := by simp [hfl]
  have hS : SYLVESTER.val = 256 := by unfold SYLVESTER; rfl
  have hc : c.val = polysPerUnit t := by rw [c_post, hK, hS]; rfl
  have hcpos : 0 < polysPerUnit t := c_pos hk0
  have hck : 256 ≤ polysPerUnit t * t.slots := by
    unfold polysPerUnit ceilDiv
    have := Nat.div_add_mod (256 + t.slots - 1) t.slots
    have := Nat.mod_lt (256 + t.slots - 1) hk0
    rw [mul_comm]; omega
  have hck' : polysPerUnit t * t.slots ≤ 512 := by
    unfold polysPerUnit ceilDiv
    have := Nat.div_mul_le_self (256 + t.slots - 1) t.slots
    omega
  step with powers_from_spec r hr.1 0#u64 c as ⟨across, hacr⟩
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  have hacr' : Check.Tab Check.Is4 across.val c.val fun i => ρ ^ i := hacr.congr fun i _ => by rw [hr.2]; simp
  have hf' : Check.Tab Check.Is4 factors.val factors.len.val fun s => σ ^ (s + 1) := by rw [hK]; exact hf
  step with omega_held0 (m := c.val * factors.len.val) (by omega) hacr' hf' le_rfl ei1 i as ⟨held1, hh1⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step with sylvester_spec (n := c.val * factors.len.val) (F0 := fun p => ρ ^ (p % c.val) * σ ^ (p / c.val + 1)) (by rw [hc, hK]; exact hck) (by exact hh1) as ⟨s1, hs1⟩
  have h256 : (UScalar.hcast IScalarTy.I64 SYLVESTER).val = 256 := by
    rw [Check.hcast_small _ (by rw [hS]; norm_num), hS]; rfl
  step with fpLaws.small (UScalar.hcast IScalarTy.I64 SYLVESTER) as ⟨f, hf1, ef1⟩
  step with fp_inv_spec f hf1 as ⟨ov, hov, eov⟩
  step with omega_scale (n := c.val * factors.len.val) hov (by rw [hc, hK]; exact hck) (by exact hs1) as ⟨h3, hh3⟩
  step with points_lagrange_spec fpLaws slots hs a ha as ⟨w, hw1, hw2⟩
  have hw2' : w.val.map fpOf = lagrL (slotPts t.slots) (x : Moulin.Fp) := by rw [← hsl, ← hax]; exact hw2
  have hwl : (lagrL (slotPts t.slots) (x : Moulin.Fp)).length = t.slots := by simp [lagrL_length, slotPts]
  have hwT : Check.Tab Check.IsP w.val factors.len.val fun s => (lagrL (slotPts t.slots) (x : Moulin.Fp)).getD s 0 := by
    have := tab_of_map hw2' hw1
    rw [hwl] at this
    rw [hK]; exact this
  step with omega_byslot hf' hwT as ⟨bs, hbs⟩
  step with omega_out hh3 hbs le_rfl as ⟨o, ho⟩
  rw [hc] at ho
  refine ho.congr fun i hi => ?_
  have hf256 : fpOf ov = (256 : Moulin.Fp)⁻¹ := by
    rw [eov]; congr 1; show fpLaws.val f = _; rw [ef1, h256]; rfl
  rw [← omega_code t ρ σ x i (fun s => (lagrL (slotPts t.slots) (x : Moulin.Fp)).getD s 0) (fun s hs => lagr_slot hk hs x), hK]
  refine sum_congr rfl fun s hs => ?_
  congr 1
  · have hlt : polysPerUnit t * s + i < polysPerUnit t * t.slots := by
      have := mem_range.1 hs
      nlinarith
    rw [← scaled_unmix, hf256]
    split_ifs <;> rfl
end Refine.MoulinMajorityFull.Packed
