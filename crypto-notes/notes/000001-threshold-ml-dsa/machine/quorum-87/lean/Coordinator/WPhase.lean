import Coordinator.WBegin
/-! Erasure at the entry phase. -/
namespace Threshold.Moulin.Out.W
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Threshold.JPf Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {os : Ops} {W : Num → Com} {U : Setup} {Q : SP} {rid : Y} {φ : RPhase} {t : Nat} {p0 s0 inp msg priv coins : Vec}

theorem did_cut {r a b l ms} (h : Did W U os .phase r p0 a b l ms) : (∃ rv : List (List Nat), ms = rv.map .reveal) ∧ 108800 + word p0 9008 + l ≤ a.size :=
  ⟨h.1.imp fun _ g => g.1, h.2.1 ▸ h.2.2.1.1⟩
theorem phase0 (T : Tied O os) (up : Up W U os Q rid p0 s0) (hφ : Q.phases[t]? = Option.some φ ∧ φ.over = false) (ep : phNo φ.I = rd inp 0)
    (i3 : 3 ≤ inp.size) (bi : Bnd inp 256) (f : j_find.Does O [] [p0, inp] fun r _ => r = t + 1) :
    j_phase.Gives O [p0, s0, inp, msg, priv, coins] (Ends fun _ b m => Stay (U.par Q.hd) s0 b ∧
      (rd inp 1 = 2 → m = [] ∨ ∀ z, used3 (U.par Q.hd) p0 (entry t) z → rd b (85672 + z) = 0)) := by
  obtain ⟨z1, z2, z3, z4, -⟩ := up.st.sizes
  obtain ⟨_, cs, k, e1, -, e2, sh, -⟩ := up.ready.batch
  have bp := up.st.base.bnd.1
  obtain ⟨-, t24, ra, rb, en⟩ := sh.place z1 ⟨by omega, bp⟩ hφ.1
  have pa := sh.phases.2 _ φ hφ.1
  have l0 : rd p0 (18432 + 256 * (t + 1)) = φ.r := by rw [show 18432 + 256 * (t + 1) = entry t by unfold JPf.entry; omega]; exact (pa.live hφ.2).1
  have l2 : rd p0 (18434 + 256 * (t + 1)) = (nonces φ.I).length := by rw [show 18434 + 256 * (t + 1) = entry t + 2 by unfold JPf.entry; omega]; exact pa.set.1
  have n3 := en.shape.2.2.1
  have hx := up.st.hctx Q.phases Q.unused Q.pk
  have ml : (mates U Q.hd Q.i).length + 1 = (U.par Q.hd).S.length := top_mates hx
  obtain ⟨-, -, -, n7, -, -, m2, m3, -⟩ := hx.nums
  rw [rd_hdOf (by omega)] at n7 m2 m3
  have n7 : rd p0 8743 = (mates U Q.hd Q.i).length + 1 := n7.trans ml.symm
  have m2 : rd p0 8743 ≤ 128 := m2
  have m3 : 3 ≤ rd p0 8743 := m3
  clear pa en sh hx ml
  have S : Stay (U.par Q.hd) s0 s0 := fun _ _ => id
  vc_start
  vc_call f
  subst h_j_find
  vc_step 1
  · omega
  vc
  have eg : g = (mates U Q.hd Q.i).length := by omega
  rw [l0] at hturn
  rw [l2] at hn
  vc_cutE ((∃ rv : List (List Nat), tr = rv.map .reveal) ∧ 108800 + word p0 9008 + l ≤ pub.size) ∧ Stay (U.par Q.hd) s0 sec ∧
    (r = 2 → l = 0 ∨ ∀ z, used3 (U.par Q.hd) p0 (entry t) z → rd sec (85672 + z) = 0)
  · vc_split
    · vc_split
      · vc_call shows_args O (unseal_spec O T up hφ (y := slice inp 2 (64 * g)) (by omega) ⟨by rw [size_slice (by omega), eg], bi.slice⟩) _ _
          (by rw [Nat.add_sub_cancel]) (by simp only [hdOf])
        vc
        exact ⟨did_cut h_j_unseal, S, by omega⟩
      · vc
        exact ⟨⟨⟨[], rfl⟩, by omega⟩, S, by omega⟩
    vc_split
    · vc_call j_lenp.spec O _ (by omega)
      have lb : j_lenp_r < 2 ^ 20 := by rw [h_j_lenp]; unfold lenP; omega
      vc_split
      · have sl : (slice inp 3 (inp.size - 3)).size = lenP (11 * g) := by rw [size_slice (by omega)]; omega
        have es : 3 + j_lenp_r - 3 = inp.size - 3 := by omega
        vc_call Does.args O (JPf.j_okp.spec O (slice inp 3 (inp.size - 3)) (11 * g) 0 16291530649 sl (by omega) bi.slice (Nat.le_refl _)) _ _
          (by rfl) (by rw [es])
        rw [bit_inst (d' := propDecidable _), segP_vals sl] at h_j_okp
        vc_split
        · obtain ⟨ys, hy⟩ := bit_eq_one.1 (h_j_okp.symm.trans hc)
          have v := valsRead_some.1 hy
          vc_call shows_args O (check_spec O T up hφ (y := slice inp 3 (inp.size - 3)) (j := b) (ys := ys) ⟨by omega, by omega⟩
            ⟨eg ▸ v.1, v.2.symm⟩) _ _ (by rw [ep]) (by simp only [hdOf, es])
          vc
          exact ⟨did_cut h_j_check, S, by omega⟩
        · vc
          exact ⟨⟨⟨[], rfl⟩, by omega⟩, S, by omega⟩
      · vc
        exact ⟨⟨⟨[], rfl⟩, by omega⟩, S, by omega⟩
    vc_split
    · vc_call shows_args O (shows_and O (reply_spec O T up hφ (y := slice inp (r + 1) (inp.size - r - 1)) (lk := b) ⟨e1, e2⟩ (by omega) bi.slice (by omega))
        (reply0 O T up hφ (by omega) bi.slice (by omega))) _ _ (by rw [show φ.r = r by omega, Nat.add_sub_cancel]) (by simp only [hdOf])
      vc
      exact ⟨did_cut h_j_reply.1, h_j_reply.2.1, fun c => h_j_reply.2.2 (by omega)⟩
    · vc
      exact ⟨⟨⟨[], rfl⟩, by omega⟩, S, fun _ => .inl (by omega)⟩
  obtain ⟨⟨⟨rv, rfl⟩, c⟩, a, d⟩ := hcut
  vc_step 1
  have e2 : load64_r = word p0 9008 := h_load64.1.trans word_slice
  vc
  refine ⟨rv, _, _, _, by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl, a, fun c => (d (by omega)).imp_left fun c => ?_⟩
  rw [c]; exact List.eq_nil_of_length_eq_zero (length_toList'.trans (size_slice (by omega)))
end Threshold.Moulin.Out.W
