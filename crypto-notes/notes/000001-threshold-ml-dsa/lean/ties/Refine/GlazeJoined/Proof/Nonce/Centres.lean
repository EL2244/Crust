import Refine.GlazeJoined.Proof.Nonce.Weigh
/-! # The centres -/
noncomputable section
namespace Refine.GlazeJoined.Fast
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec read)
open Glaze (Flow Runs Words64 Ints Vec ip rounded roundedUp)
open Glaze.Fx Glaze.Nm Rust.Scalar
open Glaze (N_val ip_get!)
open Glaze.Nonce (KeyIn Drawn Wide wideOf wide_val wide_ext restOf weighed map_ip ofFn_get lifted shift centres shift_get centres_get scaled_le
  wideMass_nonneg head_le tail_le diff_le up_le moved_le centres_le product_le)

variable {l k : ℕ}
theorem half16 : (1#i128 <<< 15#u32) ⦃ x => x.val = 2 ^ 15 ⦄ := by
  step as ⟨x, e⟩
  rw [e]; simp [I128.size, I128.numBits]; rfl
theorem centres_spec (hw : Words64) (T : glaze.key.Tested) (g0 : Slice I128) (y : Slice Ints) (hl : T.l.val = l) (h : KeyIn l k (restOf T))
    (hs : (restOf T).scale ≤ 2520) (hn : Drawn l k (restOf T) (y.val.map ip)) (h0 : g0.length = 256)
    (hg : Glaze.sq (lifted (ints g0.val)).toList ≤ (2 ^ 107) ^ 2) :
    nonce.centres T g0 y ⦃ r => r.val.map wideOf = centres l k (restOf T) (ints g0.val) (y.val.map ip) ⦄ := by
  have hN := N_val; have hD := DOWN_val; have hF := FRAC_val
  have big := hw.max
  have sc := h.scale.1
  have size := h.sizes.2
  have lx : T.rest.x.val.length = l + k := by simpa [restOf] using h.length
  have ly : y.val.length = l + k := by simpa using hn.1
  have d15 : (nonce.DOWN - 1#u32) ⦃ x => x = 15#u32 ⦄ := by
    step as ⟨x, e⟩
    exact UScalar.eq_of_val_eq (by rw [e, hD]; rfl)
  have first : nonce.centres_loop0 ⟨0#usize, glaze.ring.N⟩ g0 (Array.repeat 256#usize 0#i128) ⦃ r => wideOf r = lifted (ints g0.val) ⦄ := by
    unfold nonce.centres_loop0
    refine spec_mono (fill_loop _ (fun i v => v.val = (lifted (ints g0.val))[i]!) _ _ _ (by simp) (by simp [hN]) ?_ ?_)
      fun r h => wide_ext fun j hj => h.1 j (by simp) (by omega)
    · intro j it it' w _ hj e _ _
      have hj : j.val < 256 := hN ▸ hj
      simp only [nonce.centres_loop0.body, e, bind_tc_ok]
      step with slice_read g0 j (by simp at h0; omega) as ⟨x, ex⟩
      step as ⟨z, ez⟩
      step as ⟨w', ew⟩
      have v : (lifted (ints g0.val))[j.val]! = x.val * 2 ^ 16 := by
        rw [lifted, ofFn_get _ _ hj, ex, getElem!_pos _ _ (by simp [ints] at h0 ⊢; omega), getElem!_pos g0.val _ (by simp at h0; omega)]; simp [ints]
      have b := single_le_sum (f := fun e => (lifted (ints g0.val))[e]! ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hj)
      rw [← Glaze.Nonce.sq_range] at b
      have b := abs_le_of_sq_le_sq (b.trans hg) (by positivity)
      refine ⟨_, ?_, by rw [ew]⟩
      rw [v] at b ⊢
      rw [ez, hD, Int.shiftLeft_eq, bmod_small (b.trans_lt (by norm_num))]
    · intro it it' w e
      simp only [nonce.centres_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
  unfold nonce.centres
  step with first as ⟨h1, e1⟩
  step with mul_wide_spec T.inverse h1 (fun i hi => by
    rw [e1]; exact (scaled_le sc (wideMass_nonneg _ _ _) (head_le h hg i hi)).trans_lt (by norm_num)) as ⟨head, eh⟩
  step with weigh_spec T y hl h hs hn as ⟨w, ew⟩
  step with mul_wide_spec T.phi w (fun i hi => by
    rw [ew]; exact (scaled_le sc (wideMass_nonneg _ _ _) (tail_le h hn i hi)).trans_lt (by norm_num)) as ⟨tail, et⟩
  rw [e1] at eh; rw [ew] at et
  have diff (i : ℕ) (hi : i < 256) : |(head.val[i]!).val - (tail.val[i]!).val| ≤ 9 * 2 ^ 122 + 2 ^ 118 + 2 ^ 31 := by
    rw [← wide_val _ _ hi, ← wide_val _ _ hi, eh, et]; exact scaled_le sc (abs_nonneg _) (diff_le h hn hg i hi)
  have sh (i : ℕ) (hi : i < 256) : (shift l k (restOf T) (ints g0.val) (y.val.map ip))[i]! = roundedUp ((head.val[i]!).val - (tail.val[i]!).val) 16 := by
    rw [shift_get i hi, ← wide_val _ _ hi, ← wide_val _ _ hi, eh, et]; rfl
  have second : nonce.centres_loop1 ⟨0#usize, glaze.ring.N⟩ h1 head tail ⦃ r => wideOf r = shift l k (restOf T) (ints g0.val) (y.val.map ip) ⦄ := by
    unfold nonce.centres_loop1
    refine spec_mono (fill_loop _ (fun i v => v.val = (shift l k (restOf T) (ints g0.val) (y.val.map ip))[i]!) _ _ _ (by simp) (by simp [hN]) ?_ ?_)
      fun r h => wide_ext fun j hj => h.1 j (by simp) (by omega)
    · intro j it it' w _ hj e _ _
      have hj : j.val < 256 := hN ▸ hj
      simp only [nonce.centres_loop1.body, e, bind_tc_ok, lift]
      step with read_spec head j hj as ⟨a, ea⟩
      step with read_spec tail j hj as ⟨b, eb⟩
      step with d15 as ⟨c, ec⟩
      subst ec
      step with half16 as ⟨o, eo⟩
      step as ⟨z, ez⟩
      step as ⟨w', ew⟩
      have d := abs_le.1 (diff _ hj)
      rw [← ea, ← eb] at d
      have v1 := wsub128 a b (by rw [abs_lt]; omega)
      refine ⟨_, ?_, by rw [ew]⟩
      rw [ez, hD, shr_eq, wadd128 _ _ (by rw [v1, abs_lt]; omega), v1, eo, sh _ hj, ← ea, ← eb]; rfl
    · intro it it' w e
      simp only [nonce.centres_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
  step with second as ⟨h2, e2⟩
  have small (i : ℕ) (hi : i < 256) : |(wideOf h2)[i]!| < 2 ^ 111 := by
    have := up_le ((head.val[i]!).val - (tail.val[i]!).val) 16 (by omega)
    have := diff i hi
    rw [e2, sh i hi]; omega
  step with limb_spec h2 small 0#u32 (by simp) as ⟨a0, f0⟩
  step with limb_spec h2 small 1#u32 (by simp) as ⟨a1, f1⟩
  step with limb_spec h2 small 2#u32 (by simp) as ⟨a2, f2⟩
  step with limb_spec h2 small 3#u32 (by simp) as ⟨a3, f3⟩
  generalize hv : Array.make 4#usize [a0, a1, a2, a3] = v
  have laid (u : ℕ) (hu : u < 4) : Laid v.val[u]! (limbOf (wideOf h2) u) := by
    rw [← hv]; interval_cases u <;> assumption
  unfold nonce.centres_loop2
  refine index_loop _ (fun u (o : Vec Wide) => o.val.length = u ∧ ∀ j < u, wideOf o.val[j]! = (centres l k (restOf T) (ints g0.val) (y.val.map ip))[j]!)
    _ _ _ _ (by simp) ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro j it it' o hj e ⟨a, b⟩
    have hj : j.val < l + k := by simpa [ly] using hj
    simp only [nonce.centres_loop2.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have vx : ip x = (restOf T).x[j.val]! := by rw [show (restOf T).x = T.rest.x.val.map ip from rfl, map_ip _ _ (by omega), ex, getElem!_pos]
    step with mul_limbs_spec x (fun i hi => by rw [← ip_get! _ _ hi, vx]; exact (rest_small h hs hj i hi).trans (by norm_num)) _ small v laid as ⟨c, ec⟩
    rw [vx, e2] at ec
    have moved (i : ℕ) (hi : i < 256) := (product_le _ _ i hi).trans (moved_le h hn hg hj i hi)
    have vc (i : ℕ) (hi : i < 256) := i128_eq (ec i hi) ((moved i hi).trans_lt (by norm_num))
    have inner : nonce.centres_loop2_loop0 ⟨0#usize, glaze.ring.N⟩ y j c ⦃ r => wideOf r = (centres l k (restOf T) (ints g0.val) (y.val.map ip))[j.val]! ⦄ := by
      unfold nonce.centres_loop2_loop0
      refine spec_mono (fill_loop _ (fun i v => v.val = ((centres l k (restOf T) (ints g0.val) (y.val.map ip))[j.val]!)[i]!) _ _ _ (by simp) (by simp [hN]) ?_ ?_)
        fun r h => wide_ext fun j hj => h.1 j (by simp) (by omega)
      · intro i it it' w _ hi e _ h2
        have hi : i.val < 256 := hN ▸ hi
        simp only [nonce.centres_loop2_loop0.body, e, bind_tc_ok, lift]
        step with read_spec w i hi as ⟨p, ep⟩
        step with d15 as ⟨u, eu⟩
        subst eu
        step with half16 as ⟨o, eo⟩
        step as ⟨z, ez⟩
        step with slice_read y j (by omega) as ⟨n, en⟩
        step with read_spec n i hi as ⟨m, em⟩
        step as ⟨s, es⟩
        step as ⟨w', ew⟩
        have m1 := abs_le.1 (moved _ hi)
        have m2 := abs_le.1 (draw_small h hn hj _ hi)
        have m3 := centres_le h hn hg hj _ hi
        rw [h2 _ (.inr le_rfl)] at ep
        have vm : m.val = ((y.val.map ip)[j.val]!)[i.val]! := by rw [map_ip _ _ (by omega), ip_get! _ _ hi, em, en]
        rw [← vc _ hi, ← ep] at m1
        rw [hD, shr_eq, wadd128 _ _ (by rw [abs_lt]; omega), eo] at ez
        rw [hF, up128, Int.shiftLeft_eq, bmod_small (by rw [abs_lt]; omega)] at es
        rw [centres_get hj _ hi, ← vc _ hi, ← ep, ← vm, ← es, roundedUp, ← show z.val = _ from ez] at m3 ⊢
        exact ⟨_, wadd128 _ _ (m3.trans_lt (by norm_num)), by rw [ew]⟩
      · intro it it' w e
        simp only [nonce.centres_loop2_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 rfl
    step with inner as ⟨r, er⟩
    step as ⟨o', eo⟩
    refine ⟨_, rfl, by simp [eo, a], fun u hu => ?_⟩
    rw [eo]
    by_cases c : u = j.val
    · rw [c, getElem!_pos _ _ (by simp [a]), List.getElem_append_right a.le, ← er]; simp [a]
    · rw [getElem!_pos _ _ (by simp [a]; omega), List.getElem_append_left (by omega), ← b u (by omega), getElem!_pos]
  · rintro it it' o e ⟨a, b⟩
    simp only [nonce.centres_loop2.body, e, bind_tc_ok]
    have a : o.val.length = l + k := by simpa [ly] using a
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [a, centres]) fun j h1 h2 => ?_⟩
    have hj : j < l + k := by simpa [a] using h1
    rw [List.getElem_map, ← getElem!_pos o.val j (by omega), b j (by simpa [ly] using hj), getElem!_pos]

end Refine.GlazeJoined.Fast
