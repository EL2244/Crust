import Coordinator.WZero
import MoulinProg.OPhase
/-! Reply 2 erases late coin and kits. -/
namespace Threshold.Moulin.Out.W
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Threshold.JPf Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {U : Setup} {Q : SP} {V : List Nat} {k : Key}

/-- Zeros before the room of the engine stay. -/
def Stay (R : Par) (a b : Vec) : Prop := ∀ z, z + 24920 < outEnd R → rd a z = 0 → rd b z = 0
theorem Stay.of {R : Par} {a b s : Vec} (h : ∀ z, z < 85672 → rd s z = rd a z) (z1 : 85672 ≤ s.size) (z2 : b.size = s.size - 85672)
    (g : ∀ z, z + 110592 < outEnd R → rd (sxOf a) z = 0 → rd b z = 0) : Stay R a (splice s 85672 b) := fun z c n => by
  rw [rd_splice]
  split
  · exact g _ (by omega) (by rw [rd_sxOf, show 85672 + (z - 85672) = z by omega, n])
  · by_cases v : z < 85672
    · rw [h z v, n]
    · exact rd_of_le (by omega)
theorem rd_sx {b s : Vec} {z : Nat} (z1 : 85672 ≤ s.size) (z2 : b.size = s.size - 85672) (h : rd b z = 0) : rd (splice s 85672 b) (85672 + z) = 0 := by
  rw [rd_splice]
  split
  · rw [Nat.add_sub_cancel_left, h]
  · exact rd_of_le (by omega)
theorem two0 {os : Ops} {u : Nat → Fq} {rid : Y} {φ : RPhase} {t lk : Nat} (T : Tied O os) {pub sec inp : Vec}
    (cx : PCtx U Q k u pub (hdOf pub)) (sh : Shown U Q V pub) (sz : Sizes U Q pub sec)
    (fc : FCtx os U Q rid (hdOf pub) (sxOf sec) (ksOf sec) (word pub 9024)) (bs : Bnd sec 256) (bi : Bnd inp 256) (lk8 : lk < 256)
    (hφ : Q.phases[t]? = some φ) (ov : φ.over = false) (r2 : φ.r = 2)
    (hh : (∀ a ∈ nonces φ.I, Att Q a (sxOf sec) 0) ∧ (φ.r < 3 → (∀ v ∈ kitsOf V φ.I, NonceKit U Q v (sxOf sec) 0) ∧ Ext U Q (phNo φ.I) (sxOf sec) 0) ∧
      (φ.r = 1 → (Q.psk.getD t []).length = 64 ∧ Has (sxOf sec) (outEnd (U.par Q.hd) - 110592 + 64 * t) (Q.psk.getD t []))) :
    j_reply.Shows O [t, φ.r, lk] [pub, sec, slice pub 8736 608, inp] fun l out _ => Stay (U.par Q.hd) sec (out 1) ∧
      (l = 0 ∨ ∀ z, used3 (U.par Q.hd) pub (entry t) z → rd (out 1) (85672 + z) = 0) := by
  have r3 : φ.r < 3 := by omega
  have E : Stay (U.par Q.hd) sec sec ∧ (0 = 0 ∨ ∀ z, used3 (U.par Q.hd) pub (entry t) z → rd sec (85672 + z) = 0) := ⟨fun _ _ => id, .inl rfl⟩
  have bp := cx.bnd
  have hK := sz.1
  have n7 : rd pub 8743 = (U.par Q.hd).S.length := (cx.copy 7 (by omega)).trans cx.par.par.2.2.2.2.2.2.1
  have sS := signers_le cx.ok
  have oe : 110592 ≤ outEnd (U.par Q.hd) := by unfold outEnd; rw [if_pos (show (U.par Q.hd).kind = .batch from cx.batch.1)]; omega
  have hold := hold_run O fc.toHCtx sz
  obtain ⟨-, z1, z2, z3, z4, z5, z6, z7, -, -⟩ := id sz
  have zx := size_sxOf (show 85672 ≤ sec.size by omega)
  have pa := sh.phases.2 _ φ hφ
  obtain ⟨-, t21, ra, rb, en⟩ := sh.place hK ⟨by omega, bp⟩ hφ
  obtain ⟨-, l72, l136, lp, -⟩ := pa.live ov
  have l2 := pa.set.1
  have n4 := en.shape.2.2.1
  have par : Params (U.par Q.hd) Q.i (slice pub 8736 608) := cx.par
  have shd := par.size
  have bhd := par.bnd
  vc_start
  vc_step 3
  have ee : entry t = e := he.symm
  have edd : d = data t := hd
  rw [ee] at l136 l2
  have enp0 : np = if φ.r = 1 then 10 else 2 * (nonces φ.I).length := by rw [hnp, l2]
  have enp : np = phLen φ := by
    rw [enp0, phLen]; split
    · rfl
    · exact (lp (by omega)).1.symm
  have np8 : np ≤ 10 := by rw [enp0]; split <;> omega
  have dd : 26880 ≤ d ∧ d + 2048 ≤ 108800 := by omega
  clear hd hnp
  vc_step 1
  vc_call Does.args O (j_form.spec O _ _ (zeros 2320) _ 0 (U.par Q.hd).S.length np 0 16 (if φ.r = 1 then 64 else 0) 0 par cx.sorted rfl
    (by omega) (.inl rfl) ⟨by omega, by omega, by split <;> omega, by omega⟩) _ _ (by rw [n7]) rfl
  rw [core_plan cx.batch.1 enp0 rfl] at h_j_form
  vc_call j_read.spec O (phasePlan U Q φ) _ _ _ size_zeros h_j_form bi
  obtain ⟨x1, x2, x3⟩ := h_j_read
  vc_split
  rotate_left
  · vc
    vc_split
    · exact absurd hc (by omega)
    vc
    · exact absurd hc (by omega)
    · exact E
    · exact absurd hc (by omega)
  obtain ⟨g, hy⟩ := Option.isSome_iff_exists.1 (bit_eq_one.1 (x2.symm.trans hc))
  have loc := x3 g hy
  clear x2 x3
  vc_step 1
  vc_call Does.args O (counted_spec O T (a := zeros 10) fc.toHCtx fc.ks_ok fc.pk en pa ⟨ov, ra, r3, t21⟩ z3 size_zeros h_j_form loc hold (by omega)
    fun c => ⟨(hh.2.1 r3).2, hh.2.2 c⟩) _ _ (by rw [enp]) (by rfl)
  obtain ⟨y0, y3, y4⟩ := h_j_counted
  vc_step 2
  by_cases pg : PhGood os U Q t φ g
  case neg =>
    rw [bit_neg pg] at y0
    vc
    vc_split
    · exact absurd hc (by omega)
    vc
    · exact absurd hc (by omega)
    · exact E
    · exact absurd hc (by omega)
  rw [bit_pos pg] at y0
  have op := y4 y0
  clear y4 hold
  vc_split
  · omega
  vc_split
  vc_split
  rotate_left
  · omega
  vc_step 1
  have eo : word pub 9024 = o := (h_load64.1.trans word_slice).symm
  rw [eo] at z4 z5 fc
  clear h_load64
  vc_step 1
  have ew : word pub 9008 = load64_r := (h_load64.1.trans word_slice).symm
  rw [ew] at z1 z2
  vc_step 1
  have y64 : (bytesOf φ.th).length = 64 := by simp [bytesOf]
  have t136 : (slice pub (e + 136) 64).toList = bytesOf φ.th := by
    have := l136.slice
    rwa [y64] at this
  have cu := loc.cuts
  rw [core_roots] at cu
  have ck := Fm.com_ok h_j_form loc.fits []
  vc_call Does.args O (j_view.spec O T φ.th (bare g.1.x.com) (zeros 64) _ inp #[] #[] 8 (rd ix 4) 0 size_zeros t136
    ⟨Nat.le_refl _, by omega, by omega⟩ ⟨ck.1, ck.2.1, ck.2.2.1, Nat.zero_le _⟩
    (by rw [List.append_nil, cut, ← List.take_add, show 8 + (rd ix 4 - 8) = rd ix 4 by omega]; exact cu.2.2.2.2.2.2.2.1) rfl)
    _ _ rfl (by first | rfl | simp only [slice_zero])
  clear cu ck loc
  have pk := lp (by omega)
  have pl : phLen φ = φ.picks.length := if_neg (by omega)
  have lo : (phOpen U Q φ g.1).length = φ.picks.length := by rw [phOpen, pl]; exact tab_len ..
  vc_call Does.args O (three0 O T (th := th) fc en ⟨pk.1, pk.2.1, pk.2.2, z3⟩ ⟨hh.1, hh.2.1 r3⟩ ⟨y3, lo.trans pk.1, fun n c => op n (by omega)⟩
    sz_th lk8) _ _ (by rw [ee, edd, r2]) (by rfl)
  obtain ⟨t2, t3⟩ := h_j_form3
  vc_step 1
  vc_split
  · omega
  vc
  exact ⟨Stay.of (fun _ _ => rfl) (by omega) sz_sec' fun z c n => t3 z (.inl ⟨by omega, n⟩), .inr fun z c => rd_sx (by omega) sz_sec' (t3 z (.inr c))⟩
theorem reply0 {o : Ops} {W : Num → Com} {rid : Y} {φ : RPhase} {t lk : Nat} {pub sec y : Vec} (T : Tied O o) (h : Up W U o Q rid pub sec)
    (hφ : Q.phases[t]? = some φ ∧ φ.over = false) (hr : φ.r = 1 ∨ φ.r = 2) (hy : Bnd y 256) (hl : lk < 256) :
    j_reply.Shows O [t, φ.r, lk] [pub, sec, hdOf pub, y] fun l out _ => Stay (U.par Q.hd) sec (out 1) ∧
      (φ.r = 2 → l = 0 ∨ ∀ z, used3 (U.par Q.hd) pub (entry t) z → rd (out 1) (85672 + z) = 0) := by
  obtain ⟨k, -, ek, -, hρ, -⟩ := h.st.key
  obtain ⟨hb, cs, k', ec, -, ek', sh, hw, -⟩ := h.ready.batch
  cases ek.symm.trans ek'
  have cx := h.st.pctx hρ hw Q.phases Q.unused
  have fx := h.st.fctx h.live h.keyed h.ready
  have hh := h.ready.held h.st.base.size.2 ec hφ
  have z5 := h.st.sizes.2.2.2.2.1
  rcases hr with r | r
  · refine reply_core O T cx sh h.st.sizes fx h.st.base.bnd.2 hy hl hφ.1 hφ.2 (by omega) hh (fun _ s l _ => Stay (U.par Q.hd) sec s ∧ (φ.r = 2 → l = 0 ∨ ∀ z,
      used3 (U.par Q.hd) pub (entry t) z → rd s (85672 + z) = 0)) (fun _ => ⟨fun _ _ => id, by omega⟩) fun g _ => ⟨fun _ => ⟨fun _ _ => id, by omega⟩,
      fun _ _ => ⟨fun _ _ _ => ⟨fun _ _ => id, by omega⟩, fun _ s a _ => ⟨fun z c n => ?_, by omega⟩⟩⟩
    by_cases v : z < 85672
    · rw [a.keys z v, n]
    · have := a.left.2.2 (z - 85672) nofun (by rw [if_pos r]; nofun) (by rw [if_pos r]; nofun) (by omega)
      rwa [rd_sxOf, rd_sxOf, show 85672 + (z - 85672) = z by omega, n] at this
  · exact fun tr => wp_mono (two0 O T cx sh h.st.sizes fx h.st.base.bnd.2 hy hl hφ.1 hφ.2 r hh tr)
      (fun _ _ _ ⟨ms, a, l, b, c⟩ => ⟨ms, a, l, b, c.1, fun _ => c.2⟩) fun _ => id
end Threshold.Moulin.Out.W
