import Coordinator.WBegin
import MoulinProg.OFree
/-! Erasure at the entry free. -/
namespace Threshold.Moulin.Out.W
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Threshold.JPf Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {os : Ops} {W : Num → Com} {U : Setup} {Q : SP} {rid : Y} {φ : RPhase} {t : Nat} {p0 s0 inp msg priv coins : Vec}

def Freed (U : Setup) (Q : SP) (p0 s0 : Vec) (e g : Nat) (a b : Vec) (_ : Bytes) : Prop := Stay (U.par Q.hd) s0 b ∧ (a = p0 ∧ b = s0 ∨ (∀ n, rd b n = 0) ∨
  rd a (e + 1) = 1 ∧ ((∀ z, used3 (U.par Q.hd) p0 e z → rd b (85672 + z) = 0) ∨ rd p0 e = 3) ∧ ∀ u, u < rd p0 (e + 2) →
    (∀ z, inAtt Q.hd.K (rd p0 (e + 24 + u)) z → rd b (85672 + z) = 0) ∨ Back p0 a e (g / 2) u)
theorem freed_idle {e g : Nat} : Ends (Freed U Q p0 s0 e g) [.commit (p0.toList, s0.toList), .reply [] []] :=
  ⟨[], _, _, _, rfl, fun _ _ => id, .inl ⟨rfl, rfl⟩⟩
theorem free0 (T : Tied O os) (up : Up W U os Q rid p0 s0) (bi : Bnd inp 256) (hφ : Q.phases[t]? = Option.some φ ∧ φ.over = false)
    (i48 : inp.size = 48) (f : j_find.Does O [] [p0, inp] fun r _ => r = t + 1) :
    j_free.Gives O [p0, s0, inp, msg, priv, coins] (Ends (Freed U Q p0 s0 (entry t) (rd inp 1))) := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, -⟩ := up.st.sizes
  obtain ⟨_, cs, k, ec, -, -, sh, -⟩ := up.ready.batch
  obtain ⟨bp, bs⟩ := up.st.base.bnd
  have fx := up.st.fctx up.live up.keyed up.ready
  have ats := (up.ready.held (by omega) ec hφ).1
  have I := freed_idle (U := U) (Q := Q) (p0 := p0) (s0 := s0) (e := entry t) (g := rd inp 1)
  have hx := fx.toHCtx
  have pa := sh.phases.2 _ φ hφ.1
  obtain ⟨-, t21, -, -, en⟩ := sh.place z1 ⟨by omega, bp⟩ hφ.1
  have lp : lenP 10 = 45 := rfl
  have zx := size_sxOf (show 85672 ≤ s0.size by omega)
  have sx : ∀ {s s' : Vec}, s.size = s0.size → s'.size = s0.size - 85672 → sxOf (splice s 85672 s') = s' := fun a b => by
    rw [sxOf, size_splice, a]; exact slice_splice_same b (by omega)
  have sr : (slice inp 3 45).toList = inp.toList.drop 3 := rest_slice i48
  vc_start
  vc_call f
  subst h_j_find
  vc_step 1
  · omega
  vc_step 1
  vc_call JPf.j_okp.spec O (slice inp 3 45) 10 0 16291530649 (size_slice (by omega)) (by omega) bi.slice (Nat.le_refl _)
  rw [bit_inst (d' := propDecidable _), segP_vals (s := slice inp 3 45) (n := 10) (size_slice (by omega)), sr] at h_j_okp
  vc_step 1
  · vc
    exact I
  obtain ⟨κ, hk⟩ : ∃ x, valsRead 10 (inp.toList.drop 3) = Option.some x := Classical.byContradiction fun n => hc (.inr (by rw [h_j_okp]; exact bit_neg n))
  have b1 : rd inp 2 ≤ 1 := by omega
  obtain ⟨l0, -, -, lq, -⟩ := pa.live hφ.2
  have l2 := pa.set.1
  have l3 := pa.set.2.1
  have n4 := en.shape.2.2.1
  have p24 := en.small.2.2
  clear hc h_j_okp
  vc_step 3
  have ee : entry t = e := by rw [he, JPf.entry]; omega
  rw [ee] at l0 l2 l3 en
  rw [ee, ← hg]
  rw [ee, ← hg] at I
  have ea := en.at'
  vc_step 2
  · vc_call Does.args O (erase0 O hx en) _ _ rfl (by first | rfl | simp only [sxOf, hdOf])
    vc
    have N := h_j_erase.2.2
    exact ⟨[], _, _, _, rfl, Stay.of (fun _ _ => rfl) (by omega) sz_sec' fun z _ n => N z (.inl n), .inr (.inr ⟨rd_wr_same (by omega),
      .inl fun z c => rd_sx (by omega) sz_sec' (N z (.inr (.inl c))), fun u c => .inl fun z d => rd_sx (by omega) sz_sec' (N z (.inr (.inr ⟨u, c, d⟩)))⟩)⟩
  have hj : g < 2 * (nonces φ.I).length := by omega
  vc_step 2
  · vc
    exact I
  have r3 : φ.r = 3 := by omega
  have kx := valsRead_some.1 hk
  vc_step 2
  vc_call Does.args O (unpack_spec O Md.P (a := zeros 10) (s := slice inp 3 45) (l := κ) (n := 10) size_zeros (size_slice (by omega)) (by omega)
    (by rw [sr, encZ_P, kx.2]; exact List.prefix_refl _) (by decide)) _ _ rfl rfl
  vc_call Does.args O (owns_spec O T (a := zeros 7680) (y := zeros 128) fx ⟨size_zeros, Bnd.zeros (by decide)⟩ size_zeros p24) _ _
    (by rw [l3]) (by first | rfl | simp only [ksOf, hdOf])
  have xi : IsV (slice a 0 60) 60 (xiAt Q.out (phNo φ.I)) :=
    ⟨size_slice (by omega), fun n hn => by rw [rd_slice_lt hn, Nat.zero_add]; exact h_j_owns.2.2.2.1 n hn⟩
  clear h_j_owns
  vc_call Does.args O (key_spec O (y := zeros 10) (j := g / 2 ^ 1) (s := g % 2 ^ 1) size_zeros xi (by omega) (by omega)) _ _ (by rfl) (by rfl)
  have c1 : Bnd key (2 ^ 64) := h_j_key.bnd.mono (by decide)
  have c2 : Bnd x (2 ^ 64) := h_j_unpack.bnd.mono (by decide)
  vc_call j_same.spec O _ _ (h_j_key.size.trans h_j_unpack.size.symm) c1 c2
  vc_step 2
  · vc
    have N : ∀ {a : Vec}, (∀ n, rd a n = 0) → Stay (U.par Q.hd) s0 a ∧ ∀ n, rd a n = 0 := fun h => ⟨fun z _ _ => h z, h⟩
    exact ⟨[[_]], _, _, _, rfl, (N fun n => by
      first | exact rd_zeros | exact rd_wiped (by first | omega | (rw [size_slice (by omega)]; omega) | simp) n).imp_right fun h => .inr (.inl h)⟩
  clear c1 c2 h_j_key h_j_unpack
  vc_step 2
  have e2 : load64_r = word p0 9008 := h_load64.1.trans word_slice
  vc
  vc_cutE (∃ rv : List (List Nat), tr = rv.map .reveal) ∧ Bnd pub 256 ∧ Bnd sec 256 ∧ (∀ z, z < w → rd pub z = rd p0 z) ∧
    (∀ z, z < 85672 → rd sec z = rd s0 z) ∧ Keeps (sxOf s0) (sxOf sec) (word p0 9024) (word p0 9024 + 32640)
  · vc_split
    · vc_step 1
      have e3 : o = word p0 9024 := h_load64.1.trans word_slice
      have lq := lq (by omega)
      have g6 : 1 * 2 ^ g < 256 := by
        have : 2 ^ g ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      vc_call Does.args O (encResps_spec O T (at0 := word p0 9024) (heads := 0) fx en ⟨lq.1, lq.2.1, lq.2.2, z4⟩ ats xi ⟨Nat.le_refl _, by omega⟩ ⟨g6, by omega⟩) _ _
        (by rw [e3, data, show 24832 + 2048 * (t + 1) = 26880 + 2048 * t by omega, Nat.one_mul]) (by first | rfl | simp only [sxOf, ksOf, hdOf])
      obtain ⟨-, -, k2, k3, -⟩ := h_j_encResps
      vc
      exact ⟨⟨[[_], _], rfl⟩, bp.splice k3.slice, bs.splice k3, fun z hz => rd_splice_out (.inl hz),
        fun z hz => rd_splice_out (.inl hz), by rw [sx rfl sz_sec']; exact k2⟩
    · vc
      exact ⟨⟨[[_]], rfl⟩, bp, bs, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨⟨rv, rfl⟩, a1, a2, a3, a6, a7⟩ := hcut
  have ss : (sxOf sec).size = (sxOf s0).size := a7.1
  vc_call Does.args O (return0 O (i := g / 2) (hx.keep ⟨ss, a2.slice⟩) (en.keep ⟨sz_pub, a1⟩ fun z _ _ => a3 z (by omega)) (by omega)) _ _ (by rfl)
    (by simp only [sxOf, hdOf, sz_sec])
  have N := h_j_return.2.2
  have y1 : 85672 ≤ sec.size := by omega
  have y2 : sec'.size = sec.size - 85672 := by rw [sz_sec, sz_sec']
  have z : ∀ m, Freed U Q p0 s0 e g (wr pub (e + 1) 1) (splice sec 85672 sec') m := fun m => by
    refine ⟨Stay.of a6 y1 y2 fun z c n => N z (.inl ((a7.2 z (.inl (by omega))).trans n)), .inr (.inr ⟨rd_wr_same (by omega), .inr (by omega),
      fun u c => Classical.or_iff_not_imp_right.2 fun n z d => rd_sx y1 y2 (N z (.inr ⟨u, ?_, fun b => n ?_, ?_⟩))⟩)⟩
    · rw [a3 _ (by omega)]; exact c
    · unfold Back at b ⊢
      rw [a3 _ (by omega), a3 _ (by omega)] at b
      exact ⟨b.1, b.2.1, (rd_wr_ne (by omega)).trans b.2.2⟩
    · rw [a3 _ (by omega)]; exact d
  vc
  exact ⟨rv, _, _, _, by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl, z _⟩
end Threshold.Moulin.Out.W
