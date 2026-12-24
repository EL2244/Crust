import MoulinProg.PFirst
import MoulinProg.PPlan
import MoulinProg.PStepA
import MoulinProg.PStepB
import MoulinProg.PStepC
import MoulinProg.PEngine1
import Lang.Keep
/-! The engine of the packed batch. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

set_option maxHeartbeats 3200000 in
theorem pnext_spec {o : Ops} (hO : Tied O o) {R : Par} {i : Place} {rid : Y} {v : View} {key : E2E.Vec} {k : Key} {ts : List Reply} {y : Spec.Got} {rc : Nat}
    {xr : Reply} {px sx res hd ks rho inp ix : Vec} (hp : R.pk) (H : Hdr R i 512 (es R.task) (mx R.task) hd px sx) (hk : Keys o R i rid v.s key hd ks)
    (S : St' o R i v.s key k ts px sx) (hs : ts.length < R.stop i) (h9 : rd hd 9 = ts.length + 2) (L : Located (runPlan R i ts.length rc) y inp ix)
    (sr : res.size = 4) (r0 : rd res 0 ≤ 40000) (srho : rho.size = 32) (e1 : xr.com.sum = y.1.x.com.sum) (e2 : xr.com.ents = y.1.x.com.ents)
    (e3 : xr.prv.gS = y.1.x.prv.gS ∧ xr.prv.gW = y.1.x.prv.gW) (e4 : xr.com.word = match y.1.x.com.word with
      | .salt b => if ts.length = 1 then auditOf (nAud R) (nPairs R) b (o.ro (.pub (.audit rid b))).byte else .salt b
      | w => w) (hD : ts = [] → Dithers o R i rid ks v.blk y.1.x.com.word) :
    j_pnext.Does O [] [px, sx, res, hd, ks, rho, inp, ix] fun r out => Same px sx (out 0) (out 1) ∧ r ≤ 2 ∧ (r = 0 ↔ ¬ R.Form i ts.length xr) ∧
      (r = 2 ↔ R.Form i ts.length xr ∧ R.test (ts.map (·.com)) xr.com) ∧ (r = 2 → St' o R i v.s key k (ts ++ [xr]) (out 0) (out 1) ∧
        if ts.length = 16 then OutAt R (R.out v i (ts ++ [xr])) (out 1) ∧ Kept o R k ((ts ++ [xr]).map (·.com)) (out 0)
        else Wrote { R.send v key i (ts ++ [xr]) with seeds := [] } (if (R.send v key i (ts ++ [xr])).seeds = [] then [] else
          (audOf R ((ts ++ [xr]).map (·.com))).map (seedAt ks)) (rd res 0) (mx R.task) hd (out 1) (out 2)) := by
  have hR := H.ok
  have hh := H.toParams
  have sh := hh.size
  have bh := hh.bnd
  have sk := hk.size
  have sxi := L.size
  have big := H.eng
  have st := (stop_eq (i := i) hp).1
  have S := S.2
  have ln : (ts ++ [xr]).length = ts.length + 1 := by simp
  have lc : (ts.map (·.com)).length = ts.length := List.length_map _
  have sm : Same px sx px sx := ⟨rfl, H.bpx, rfl, H.bsx⟩
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := task_eq hp hR
  obtain ⟨p1, -⟩ := pos_iff hp hR hh.me
  vc_start
  vc_call pdims_spec O hp hR hh rfl (by omega)
  rw [show word hd 280 = eOf R from H.eng.1] at h_j_pdims
  have A : At R i hd px sx z := ⟨hp, H, h_j_pdims⟩
  vc_call poff_spec O h_j_pdims size_zeros
  obtain ⟨rm, r1, r2, r3, r4⟩ := A.room
  have sz := A.dims.size
  have bz := A.dims.bnd
  have od := order R.task (eOf R)
  have sd : d.size = 26 := by rw [← length_toList', h_j_poff]; rfl
  vc_step 1
  have ex : load64_r = word hd 288 := by rw [h_load64.1, le_slice_zero (Nat.le_refl _)]; rfl
  subst ex
  vc_step 3
  subst hx
  have step : ts.length ≤ 15 → Step o R i rid v key ts y rc xr px sx res hd ks inp ix z := fun c =>
    ⟨A, hk, (by rw [if_pos c] at S; exact S.1), L, ⟨sr, r0⟩, e1, e2, e3, e4⟩
  have fin : ∀ {px' sx' res'}, ts.length ≤ 8 → Next R i v key ts xr px sx res hd ks px' sx' res' → St' o R i v.s key k (ts ++ [xr]) px' sx' ∧
      if ts.length = 16 then OutAt R (R.out v i (ts ++ [xr])) sx' ∧ Kept o R k ((ts ++ [xr]).map (·.com)) px'
      else Wrote { R.send v key i (ts ++ [xr]) with seeds := [] } (if (R.send v key i (ts ++ [xr])).seeds = [] then [] else
        (audOf R ((ts ++ [xr]).map (·.com))).map (seedAt ks)) (rd res 0) (mx R.task) hd sx' res' := fun c N =>
    ⟨⟨hp, by rw [if_pos (by omega)]; exact ⟨N.early, by omega⟩⟩, by rw [if_neg (by omega)]; exact N.wrote⟩
  vc_split
  · have e : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h := step (by omega)
    vc_call pstep0_spec O hO h e (hD e)
    vc
    have F := h.form (by omega)
    exact ⟨h_j_pstep0.1, by omega, ⟨fun c => by omega, fun n => absurd F n⟩, ⟨fun _ => ⟨F, test_free hp _ (by omega)⟩, fun _ => by omega⟩, fun _ => fin (by omega) h_j_pstep0.2⟩
  vc_split
  · have h := step (by omega)
    vc_call pstep1_spec O hO h (by omega)
    obtain ⟨a1, a2, a3, a4⟩ := h_j_pstep1
    vc
    exact ⟨a1, by omega, a3, ⟨fun c => ⟨Classical.byContradiction fun n => by have := a3.2 n; omega, test_free hp _ (by omega)⟩,
      fun c => a2.resolve_left fun n => a3.1 n c.1⟩, fun c => fin (by omega) (a4 c)⟩
  vc_split
  · have h := step (by omega)
    vc_call args (pstepn_spec O hO h (by omega) (by omega)) (by rw [hn, h9])
    vc
    have F := h.form (by omega)
    exact ⟨h_j_pstepn.1, by omega, ⟨fun c => by omega, fun n => absurd F n⟩, ⟨fun _ => ⟨F, test_free hp _ (by omega)⟩, fun _ => by omega⟩, fun _ => fin (by omega) h_j_pstepn.2⟩
  have z4 := A.dims.get.2.2.2.2.1
  have z5 := A.dims.get.2.2.2.2.2.1
  obtain ⟨⟨k32, -⟩, -⟩ := A.facts
  have z35 := A.dims.places.1
  have bigp := H.out.2
  have bp := H.bpx
  have tp := rm.top
  vc_split
  · have e : ts.length = 9 := by omega
    have h := step (by omega)
    have F := h.form (by omega)
    have f3 := h.loc.fits.2.2.1
    obtain ⟨w, hw, lw⟩ := (word_ok hp hR f3).2.2.2.1 e
    have g4 := L.word
    have ew := h.word' (by omega)
    rw [hw] at g4 ew
    have cw : (((ts ++ [xr]).map fun a : Reply => a.com).getD 9 Common.nil).word = Word.vals w := by
      rw [List.map_append, ← e, ← lc, List.map_singleton, getD_last, ew]
    have i1 := g4.1
    have si := L.small
    vc_call pbits_spec O hp hR A.dims L.bnd L.small g4 lw cw bp (by omega) (by omega)
    obtain ⟨a1, b1, c1⟩ := h_j_pbits
    have te : R.test (ts.map (·.com)) xr.com ↔ ∀ j, j < 2 * R.task.G → ∀ g, g < R.kap →
        R.opened ((ts ++ [xr]).map (·.com)) j g = 0 ∨ R.opened ((ts ++ [xr]).map (·.com)) j g = 1 := by
      rw [test_eq hp, List.map_append]
      exact ⟨fun a => a.1 (by omega), fun a => ⟨fun _ => a, by omega, by omega, by omega, by omega⟩⟩
    replace a1 : r = bit (R.test (ts.map (·.com)) xr.com) := a1.trans (bit_congr te.symm)
    have rb : r ≤ 1 := a1 ▸ bit_le
    vc_step 1
    vc_split
    · have T : R.test (ts.map (·.com)) xr.com := bit_eq_one.1 (by omega)
      have E := h.early
      have M := E.mid hp hR (by omega) (by omega) xr
      have ea : R.onS (vw v.s) i (ts ++ [xr]) = R.onS (vw v.s) i ts := funext fun n => onS_snoc hp hR v.s xr (by omega) (by omega)
      have hL := E.log (by omega)
      rw [show min (ts.length + 3) 12 = 12 by omega] at hL
      vc_cut But (Ico (xD R.task (eOf R)) (xC R.task (eOf R))) sx₀ sx ∧ Early R i v.s (ts ++ [xr]) px sx
      · have mk : ∀ sx', But (Ico (xD R.task (eOf R)) (xC R.task (eOf R))) sx sx' → (i ∈ R.S → W8 sx' (xD R.task (eOf R)) (R.kap * (248 * R.task.G)) fun n =>
            evA (R.onW (vw v.s) i (ts ++ [xr])) ((R.lay ((ts ++ [xr]).map (·.com))).tdA (n % (248 * R.task.G)) (n / (248 * R.task.G)))) →
            Early R i v.s (ts ++ [xr]) px sx' := fun sx' b td => by
          have M' := M.but hp hR b (fun a => ⟨a, fun _ a b => by keep_only a b od r2 r4 t3 t4; unfold Ico; omega⟩) (fun _ a b => by keep_only a b od r2 r4 t3 t4; unfold Ico; omega)
            (fun a => ⟨a, fun _ a b => by keep_only a b od r2 r4 t3 t4; unfold Ico; omega⟩) (fun a => ⟨a, fun _ a b => by keep_only a b od r2 r4 t3 t4; unfold Ico; omega⟩) fun a => ⟨a, fun _ a b => by keep_only a b od r2 r4 t3 t4; unfold Ico; omega⟩
          exact ⟨ea ▸ wd_but E.a b fun _ a b => by keep_only a b od r2 r4 t3 t4; unfold Ico; omega, M'.b (by omega), M'.q, M'.z, by omega,
            fun _ => ⟨M'.live.1, fun a c => (b1.same _ (by omega)).trans (M'.live.2 a c)⟩,
            fun _ => by rw [show min ((ts ++ [xr]).length + 3) 12 = 12 by omega, ea]; exact logged_cs (hL.keep b fun _ a b => by keep_only a b od r2 r4 t3 t4; unfold Ico; omega),
            fun _ => M'.mix (by omega), fun _ => M'.x' (by omega), fun _ => M'.y' (by omega), fun _ => M'.nc (by omega), fun _ => M'.up (by omega),
            fun _ => wd_but (M'.wp (by omega)) b1 fun _ a b => by keep_only a b od r2 r4 t3 t4 k32; omega, fun _ => c1, fun _ => td⟩
        vc_split
        · vc_call ptd_spec O hp hR A.dims L.bnd L.small g4 lw cw rm (M.b (by omega) (p1.2 (by omega)))
          vc
          exact ⟨h_j_ptd.1, mk _ h_j_ptd.1 fun _ => h_j_ptd.2⟩
        · vc
          exact ⟨but_refl rm.bnd, mk _ (but_refl rm.bnd) fun a => by have := p1.1 a; omega⟩
      obtain ⟨b2, E2⟩ := hcut
      have A2 := A.change b1.size b1.bnd b2.size b2.bnd
      vc_call ckP0_spec O (v := v) hp A2.hdr sr r0 h_j_poff (E2.logP A2 (by omega)) (by omega)
      obtain ⟨b3, w3⟩ := h_j_ckP0
      vc
      refine ⟨⟨b1.size, b1.bnd, by rw [b3.size, b2.size], b3.bnd⟩, by omega, ⟨fun c => by omega, fun n => absurd F n⟩, ⟨fun _ => ⟨F, T⟩, fun _ => by omega⟩, fun _ =>
        ⟨⟨hp, ?_⟩, by rw [if_neg (by omega)]; exact wrote_late hp (by omega) w3⟩⟩
      rw [if_pos (by omega)]
      exact ⟨E2.but hp hR b3 fun _ a b => by keep_only a b od r2 r4 t3 t4; omega, fun _ => CkP.start (by rw [List.length_map]; omega)⟩
    · vc
      exact ⟨⟨b1.size, b1.bnd, rfl, H.bsx⟩, by omega, ⟨fun c => by omega, fun n => absurd F n⟩, ⟨by omega, fun c => by rw [bit_pos c.2] at a1; omega⟩, by omega⟩
  vc_split
  · have h := step (by omega)
    have F := h.form (by omega)
    have E := h.early
    have C : CkP R i (off R.task (eOf R)) (R.onS v i ts) (R.onW v i ts) (ts.map (·.com)) px sx := by rw [if_pos (by omega)] at S; exact S.2 (by omega)
    have cm : chkMsg R.task.M2 ≤ mx R.task := by
      have a := R.task.M1_eq
      have b : 6 * (R.task.R + 24 * (R.task.M1 + R.task.M2)) ≤ mx R.task :=
        Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)) (Nat.le_add_right _ _)
      rw [chkMsg]; keep_only a b; omega
    vc_call ckP_spec O (v := v) (x := xr) hp H sr r0 h_j_poff (E.logP A (by omega)) hO hk (by omega) h9 L ⟨e1, e2⟩ cm C
    obtain ⟨lv, s4, r12, rt, rn⟩ := h_j_ckP
    rw [← test_eq hp] at rt
    obtain ⟨E2, ea, eb, -⟩ := (E.keep hp hR lv.spx lv.ssx (fun n c => lv.px n (.inl c)) fun n a b => lv.sx n (by omega) b).snoc hp hR (by omega) xr
    have l1 := lv.spx
    have l2 := lv.ssx
    vc_split
    · have e : ts.length = 15 := by omega
      obtain ⟨-, w⟩ := rn (by omega)
      have z54 := A.dims.places.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have te := top_eq R.task (eOf R)
      have bT : R.T = 80 := rfl
      vc_cut But (Ico 8192 (eOf R)) sx₀ sx ∧ (i ∈ R.S → OutAt R (R.outP ((ts ++ [xr]).map (·.com)) (R.onW (vw v.s) i (ts ++ [xr])) (R.onQ (vw v.s) i (ts ++ [xr]))) sx)
      · vc_split
        · have hi : i ∈ R.S := p1.2 (by omega)
          vc_call pout_spec O hp hR A.dims rfl ⟨lv.bsx, by omega, by omega⟩ (E2.b hi) (E2.q hi) (E2.nc (by omega) hi) (E2.up (by omega) hi) (E2.td (by omega) hi)
            (E2.live (by omega)).1 (size_slice (by omega)) (fun a c => (rd_slice_lt (by omega)).trans ((E2.live (by omega)).2 a c)) (size_slice (by omega))
            lv.bpx.slice fun a c => (rd_slice_lt (by omega)).trans (by rw [Nat.zero_add]; exact E2.cand (by omega) a c)
          vc
          exact ⟨h_j_pout.1, fun _ => h_j_pout.2⟩
        · vc
          exact ⟨but_refl lv.bsx, fun a => by have := p1.1 a; omega⟩
      obtain ⟨b2, o2⟩ := hcut
      have s2 := b2.size
      vc
      rw [size_slice (by omega)]
      have b3 := but_splice (o := rd z 35) b2.bnd (b := Lang.zeros (rd z 54)) (Bnd.zeros (by decide)) (by rw [size_zeros]; omega)
      rw [size_zeros] at b3
      refine ⟨⟨l1, lv.bpx, by rw [b3.size]; omega, b3.bnd⟩, by omega, ⟨fun c => by omega, fun n => absurd F n⟩, ⟨fun c => ⟨F, rt.1 c⟩, fun c => rt.2 c.2⟩, fun _ => ⟨⟨hp, ?_⟩, ?_⟩⟩
      · rw [if_neg (by omega)]
        refine fun _ hi x' => ⟨out_congr (o := o) (k := k) (px := px) hp hR (v := vw v.s) (by omega) [x'] (out_keep (o2 hi) b3.size fun n _ _ => b3.same n (by unfold Ico; omega)),
          kept_of hp hR (by omega) [x'] (fun a c => E2.cand (by omega) a c) (E2.wp (by omega))⟩
      · rw [if_neg (by omega)]
        exact wrote_late hp (by omega) (wrote_but (wrote_but w b2 fun _ _ => by unfold Ico; omega) b3 fun _ _ => by unfold Ico; omega)
    · vc
      refine ⟨⟨l1, lv.bpx, l2, lv.bsx⟩, by omega, ⟨fun c => by omega, fun n => absurd F n⟩, ⟨fun c => ⟨F, rt.1 c⟩, fun c => rt.2 c.2⟩, fun c => ⟨⟨hp, ?_⟩, ?_⟩⟩
      · rw [if_pos (by omega), ea, eb]; exact ⟨E2, fun _ => (rn c).1⟩
      · rw [if_neg (by omega)]; exact wrote_late hp (by omega) (rn c).2
  · have hi : i ∈ R.S := Classical.byContradiction fun c => by rw [if_neg c] at st; omega
    rw [if_pos hi] at st
    have e : ts.length = 16 := by omega
    rw [if_neg (by omega)] at S
    have F : R.Form i ts.length xr := by
      obtain ⟨f1, -, f3, -, f5, f6, f7, -⟩ := L.fits
      simp only [runPlan, if_pos hp] at f1 f3 f5 f6 f7
      rw [Par.Form, if_pos hp]
      refine ⟨e1 ▸ f1, ?_, fun l hl j hj => ?_, e3.1 ▸ f6, e3.2 ▸ f7⟩
      · have := (word_ok hp hR f3).2.2.2.2 (by omega)
        rw [e4]; split
        · next b eb => exact absurd eb (this b)
        · exact (word_ok hp hR f3).1 (by omega)
      · have := (f5 j).1
        rw [hl] at this
        rw [e2]; simpa only [on, if_pos hj] using this
    vc
    exact ⟨sm, by omega, ⟨fun c => by omega, fun n => absurd F n⟩, ⟨fun _ => ⟨F, test_free hp _ (by omega)⟩, fun _ => by omega⟩, fun _ =>
      ⟨⟨hp, by rw [if_neg (by omega)]; omega⟩, by rw [if_pos e, ← out_vw hp]; exact S e hi xr⟩⟩
noncomputable def _root_.Threshold.JPf.packed : Engine (fun R => R.pk) j_psize j_pplan j_pfirst j_pnext where
  ep _ := 512
  es R := es R.task
  mx R := mx R.task
  St := St'
  small R hp hR := by have := small hp hR; exact ⟨by decide, this.1, by omega, fun a => absurd hp a⟩
  size_spec O R i res hd hp hR hr hh := psize_spec O hp hR hr hh
  plan_spec O R i r rc pl hd hp hR hh hr h9 hl := pplan_spec O hp hR hh hr h9 hl
  frame := frame'
  first_spec O o hO R i rid v key k px sx res hd ks hp H hk hr h0 _ hz := (pfirst_spec O hO hp H hk hr h0 hz).mono fun _ out ⟨a, b, c, d, e⟩ =>
    ⟨hdr_change H ⟨a ▸ rfl, a ▸ H.bpx, b, c⟩, ⟨hp, by rw [if_pos (by simp), a]; exact ⟨d, by simp⟩⟩, e⟩
  next_spec O o hO R i rid v key k ts y rc c ok px sx res hd ks rho inp ix hp H hk S hs h9 L hr h0 hρ e1 e2 e4 hD :=
    (pnext_spec O hO (xr := ⟨c, { y.1.x.prv with ok := ok }⟩) hp H hk S hs h9 L hr h0 (by rw [← length_toList', hρ]; simp [rhoBytes, tab]) e1 e2 ⟨rfl, rfl⟩
      (by rw [e4]; cases y.1.x.com.word <;> simp [hp.1]) hD).mono fun r out ⟨a, b, c', d, e⟩ => ⟨hdr_change H a, b, c', d, fun g => ⟨(e g).1, by
        have st := stop_eq (i := i) hp
        have sm := (small hp H.ok).2
        have w := (e g).2
        by_cases t : ts.length = 16
        · have hi : i ∈ R.S := Classical.byContradiction fun c => by rw [st.1, if_neg c] at hs; omega
          rw [if_pos t] at w
          rw [if_pos ⟨by rw [st.1, if_pos hi]; simp [t], st.2.2 hi⟩]; exact w
        · rw [if_neg t] at w
          rw [if_neg fun u => by have := u.1; rw [st.1, if_pos (st.2.1 u.2)] at this; simp at this; omega]
          exact ⟨w, by have := w.short; have := w.res.2.1; omega⟩⟩⟩
end Threshold.JPf.Pk
