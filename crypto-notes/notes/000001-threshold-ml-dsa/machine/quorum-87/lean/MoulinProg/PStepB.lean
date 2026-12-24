import MoulinProg.PStepDef
import MoulinProg.POpen
import MoulinProg.KRound
import MoulinProg.PLogA
import Lang.Keep
/-! The packed batch: the reply to round 3. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {o : Ops} (hO : Tied O o) {R : Par} {i : Place} {rid : Y} {v : View} {key : E2E.Vec} {ts : List Reply} {y : Spec.Got} {rc : Nat} {xr : Reply}
  {px sx res hd ks inp ix z : Vec} (h : Step o R i rid v key ts y rc xr px sx res hd ks inp ix z)
include hO h
set_option maxHeartbeats 1600000 in
theorem pstep1_spec (h1 : ts.length = 1) : j_pstep1.Does O [word hd 288 + rd res 0] [px, sx, res, hd, ks, inp, ix, z] fun r out =>
    Same px sx (out 0) (out 1) ∧ (r = 0 ∨ r = 2) ∧ (r = 0 ↔ ¬ R.Form i ts.length xr) ∧
      (r = 2 → Next R i v key ts xr px sx res hd ks (out 0) (out 1) (out 2)) := by
  have hp := h.at'.pk
  have hR := h.at'.hdr.ok
  have hh := h.at'.hdr.toParams
  obtain ⟨t1, t2, t3, t4, t5, -, -, -, -, -, t11, -, t13, t14, -, t16⟩ := task_eq hp hR
  obtain ⟨p1, p2, -, p4, -⟩ := pos_iff hp hR hh.me
  have zz := PLift.up h.at'.dims.get
  have zp := PLift.up h.at'.dims.places
  have z1 := zz.down.2.1
  have z4 := zz.down.2.2.2.2.1
  have z5 := zz.down.2.2.2.2.2.1
  obtain ⟨⟨k1, k2, k3, k4, k5, m1, k6, k7, k8⟩, fS, fW⟩ := h.at'.facts
  obtain ⟨rm, -, r2, r3, r4⟩ := h.at'.room
  have ⟨bs, ss, tp⟩ := rm
  have od := order R.task (eOf R)
  have bi := h.loc.bnd
  have si := h.loc.small
  have sxi := h.loc.size
  have sz := h.at'.dims.size
  have bz := h.at'.dims.bnd
  have sh := hh.size
  have sk := h.keys.size
  have ⟨sr, r0⟩ := h.res
  have big := h.at'.hdr.eng.2.2.1
  have bigp := h.at'.hdr.out.2
  have bp := h.at'.hdr.bpx
  obtain ⟨f1, -, f3, -, -, f6, f7, -⟩ := h.loc.fits
  simp only [runPlan, if_pos hp] at f1 f3 f6 f7
  have E := h.early
  have k0 : 4 ≤ R.K := t4 ▸ h.at'.dims.le.2.2.2.2.2.2.2.2.1
  obtain ⟨b, hb, ob⟩ := (word_ok hp hR f3).2.1 (by omega)
  have g1 := h.loc.gS
  have g4 := h.loc.word
  have ew := h.word
  rw [hb] at g4 ew
  simp only [h1, if_true, t13, t14] at ew
  rw [← h.prv.1] at g1 f6
  have i1 := g4.1
  have i2 := g1.1
  rw [ob.1] at i1
  have es : (slice inp (rd ix 1) 64).toList = b := ob.1 ▸ g4.slice
  have bh := hh.bnd
  have ln : (ts ++ [xr]).length = 2 := by simp [h1]
  have cw : (((ts ++ [xr]).map (·.com)).getD 1 .nil) = xr.com := by
    rw [List.map_append, ← h1, ← List.length_map (f := Reply.com)]; exact getD_last _ _ _
  have cl := (cnt_le R.task 4).2
  have z12 : rd z 12 = R.task.Ka := by simp only [zz.down]
  vc_start
  vc_step 1
  have ew' : w = 293408 := by rw [h_load64.1, le_slice_zero (Nat.le_refl _)]; exact r3
  subst ew'
  vc_call args (audraw_spec O hO (salt := slice inp (rd ix 1) 64) (st := slice px 293408 196608) (aud := Lang.zeros 64) (left := Lang.zeros 64)
    (k := R.task.Ka) (n := R.task.Kc) sh h.keys.rid_at (es ▸ ob) bp.slice (by rw [size_slice (by omega)]; omega) (by rw [size_slice (by omega)]; omega)
    size_zeros (Bnd.zeros (by decide)) size_zeros (by omega) (by omega) (by omega)) (by simp only [zz.down, zp.down])
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := h_j_audraw
  rw [es, ← ew] at d8
  have bp1 : Bnd (splice px 293408 px') 256 := bp.splice d2
  vc_step 1
  vc_split
  · have dr : ∃ s l rows, xr.com.word = .draw s l rows := by
      rw [ew] at d8 ⊢
      unfold auditOf at d8 ⊢
      split
      · exact ⟨_, _, _, rfl⟩
      · next e => rw [e] at d8; exact absurd d8 hc
    obtain ⟨sl, l, rows, dw⟩ := dr
    rw [dw] at d8
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := d8
    have ok : R.pDrawOk l rows := ⟨e2, e3, e4, by rw [e7, length_tab], fun r hr => by
      rw [e7] at hr; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr; exact length_tab _ _⟩
    obtain ⟨pd, lv⟩ := live_ok (cs := (ts ++ [xr]).map (·.com)) (cw ▸ dw) ok
    have fl : ∀ a, a < R.task.K → rd left a = R.live ((ts ++ [xr]).map (·.com)) a := fun a c => by
      unfold Par.live
      rw [pd, ← e6, ← getD_toList, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
    vc_step 2
    have sl32 : (slice left 0 32).size = 32 := size_slice (by omega)
    have bp2 : Bnd (splice (splice px 293408 px'_0) 292896 (slice left 0 32)) 256 := bp1.splice (Bnd.slice (d6.mono (by decide)))
    vc_call args (pback_spec O bi si h.at' (by omega) (by omega) sxi (by omega) g1 f6 E.a (by omega)) (by rw [h1])
    obtain ⟨b1, a1, -⟩ := h_j_pback
    have hz : ∀ n, base R.task + rb R.task 4 ≤ n → n < nS R.task → R.onS (vw v.s) i (ts ++ [xr]) n = 0 :=
      fun n a b => onS_zero hp hR v.s (by rw [ln]; exact a) b (by omega)
    vc_call plog4_spec O hp hR h.at'.dims ⟨b1.bnd, by rw [b1.size]; omega, by rw [b1.size]; omega⟩ (cs := (ts ++ [xr]).map (·.com)) a1 hz
    obtain ⟨b2, L2⟩ := h_j_plog4
    have s2 := b2.size.trans b1.size
    vc_step 1
    rw [size_slice (by omega)]
    have b3 := but_splice (o := word hd 288 + rd res 0) b2.bnd (b := Lang.zeros 64) (Bnd.zeros (by decide)) (by rw [size_zeros]; omega)
    have h3 := has_zeros (a := sx) (o := word hd 288 + rd res 0) (by omega)
    rw [size_zeros] at b3
    generalize splice sx (word hd 288 + rd res 0) (Lang.zeros 64) = s3 at *
    have s3' := b3.size
    have bb := but_trans (but_trans b1 b2 (q'' := fun n => n < xB R.task (eOf R) ∨ xX R.task (eOf R) ≤ n) fun _ => by keep_only od r2 t3 t4 k4 k5; unfold Ico; omega) b3
      (q'' := fun n => n < xB R.task (eOf R) ∨ xX R.task (eOf R) ≤ n) fun _ => by keep_only od r2 t3 t4 k4 k5; unfold Ico; omega
    have eW : R.onW (vw v.s) i (ts ++ [xr]) = R.onW (vw v.s) i ts := funext fun n => onW_snoc hp hR v.s xr (by omega) (by omega)
    have eQ := onQ_snoc (i := i) hp hR v.s xr (show 1 ≤ ts.length by omega)
    generalize hK : (if i ∈ R.D then l.map (seedAt ks) else []) = keys
    vc_cut But (fun n => top R.task (eOf R) ≤ n) sx₀ sx ∧ n = 64 + keys.flatten.length ∧ n ≤ 576 ∧
      Has sx (word hd 288 + rd res 0) (List.replicate 64 0 ++ keys.flatten)
    · vc_split
      · have hD : i ∈ R.D := p2.2 (by omega)
        rw [if_pos hD] at hK
        vc_call args (opened_spec O b3.bnd (by omega) sk h.keys.bnd d3 d4 (k := R.task.Ka) (t := word hd 288 + rd res 0 + 64) (by omega) (by omega))
          (by rw [z12])
        obtain ⟨o1, o2⟩ := h_j_opened
        have b4 := but_only o1
        rw [e5, hK] at o2
        have lk : keys.flatten.length = 64 * R.task.Ka := by
          rw [← hK, ← e3]; keep_only e4 sk k1 k3 k4
          induction l with
          | nil => rfl
          | cons a l ih =>
            have := e4 a (by simp)
            rw [List.map_cons, List.flatten_cons, List.length_append, ih fun c hc => e4 c (by simp [hc]), seedAt, cut, List.length_take, List.length_drop,
              length_toList', List.length_cons]; omega
        vc
        refine ⟨but_mono b4 fun n => by simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_left, Ico]; omega, by omega, by omega,
          Has.append.2 ⟨has_but h3 b4 fun n => by simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_left, Ico, List.length_replicate]; omega, o2⟩⟩
      · rw [if_neg fun a => by have := p2.1 a; omega] at hK
        subst hK
        vc
        exact ⟨but_refl b3.bnd, by simp, by omega, by simpa using h3⟩
    obtain ⟨b4, n1, n2, h4⟩ := hcut
    have s4 := b4.size
    vc_cut But (fun n => top R.task (eOf R) ≤ n) sx₀ sx ∧ n = n₀ + (body (tellOf R v i (ts ++ [xr]))).length ∧ n ≤ 900 ∧
      Has sx (word hd 288 + rd res 0) (List.replicate 64 0 ++ keys.flatten ++ body (tellOf R v i (ts ++ [xr])))
    · vc_split
      · have hi : i ∈ R.S := p1.2 (by omega)
        have hx := wd_but (wd_but (E.hat h1 hi) bb fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; omega) b4 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; omega
        have hy := wd_but (wd_but (wd_mono (E.q hi) (show 3840 * R.task.Kc ≤ _ by omega)) bb fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; omega) b4 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; omega
        have d1' : px'_0.size = 196608 := d1.trans (size_slice (by omega))
        vc_call args (audit_spec O (rows := slice px'_0 (293408 + pos - 1 - 293408) (19200 * rd z 12)) b4.bnd (by omega)
          (by rw [size_slice (by omega), z12]) d2.slice d3 e5 (by omega) e4 hx hy
          (t := word hd 288 + rd res 0 + n) (by omega)) (by simp only [zz.down, zp.down])
        obtain ⟨o1, o2⟩ := h_j_audit
        have b5 := but_only o1
        have row : ∀ {F : Type} [Lean.Grind.Field F] (f : Nat → F) (j : Nat), j < 40 → (lsum (List.range (3840 * R.task.Ka)) fun m =>
            if (rd (slice px'_0 (293408 + pos - 1 - 293408) (19200 * rd z 12)) (480 * R.task.Ka * j + m / 8)).testBit (m % 8)
            then f (3840 * l.getD (m / 3840) 0 + m % 3840) else 0) = R.rowP ((ts ++ [xr]).map (·.com)) f j := fun f j hj => by
          unfold Par.rowP
          rw [pd]
          refine lsum_congr fun m hm => ?_
          have hm := List.mem_range.1 hm
          have j1 : 480 * R.task.Ka * j ≤ 480 * R.task.Ka * 39 := Nat.mul_le_mul_left _ (by omega)
          rw [z12, rd_slice_lt (by omega), e7]
          simp only [tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, List.getElem?_range hm, Option.map_some, Option.getD_some]
          rw [show 293408 + pos - 1 - 293408 + (480 * R.task.Ka * j + m / 8) = pos - 1 + 480 * R.task.Ka * j + m / 8 by omega]
        have et : tellOf R v i (ts ++ [xr]) = ⟨tab 40 (R.rowP ((ts ++ [xr]).map (·.com)) fun n => ((rowL.lam (n % 3840) : Int) : FP) * R.onW (vw v.s) i ts (R.xAt n)),
            tab 40 (R.rowP ((ts ++ [xr]).map (·.com)) (R.onQ (vw v.s) i ts))⟩ := by
          rw [tellOf, if_neg (by omega), if_pos ⟨ln, hi⟩, ← eW, ← eQ]; rfl
        have tc : ∀ {α : Type} (f g : Nat → α), (∀ j, j < 40 → f j = g j) → tab 40 f = tab 40 g := fun f g e =>
          List.map_congr_left fun j hj => e j (List.mem_range.1 hj)
        rw [tc _ _ (row fun n => ((rowL.lam (n % 3840) : Int) : FP) * R.onW (vw v.s) i ts (R.xAt n)), tc _ _ (row (R.onQ (vw v.s) i ts)), ← et] at o2
        have lt : (body (tellOf R v i (ts ++ [xr]))).length = 300 := by rw [et, body, List.length_append, length_encP, length_encQ, length_tab, length_tab]; rfl
        vc
        refine ⟨but_mono b5 fun n => by simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_left, Ico]; omega, by omega, by omega,
          Has.append.2 ⟨has_but h4 b5 fun n => by
            simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_left, Ico, List.length_append, List.length_replicate]; omega, ?_⟩⟩
        rw [List.length_append, List.length_replicate, ← n1]; exact o2
      · have et : tellOf R v i (ts ++ [xr]) = .nil := by rw [tellOf, if_neg (by omega), if_neg fun a => by have := p1.1 a.2; omega]
        vc
        rw [et]
        exact ⟨but_refl b4.bnd, rfl, by omega, by simpa [body, E2E.Vec.nil, encP, encQ] using h4⟩
    obtain ⟨b5, n3, n4, h5⟩ := hcut
    have s5 := b5.size
    have b35 := but_trans (but_trans b3 b4 (q'' := fun n => top R.task (eOf R) ≤ n) fun _ => by keep_only od r2 t3 t4 k4 k5; unfold Ico; omega) b5
      (q'' := fun n => top R.task (eOf R) ≤ n) fun _ => by omega
    have a5 := wd_but (wd_but a1 b2 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega) b35 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; omega
    have L5 := L2.keep b35 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; omega
    have bz5 := but_trans (but_trans bb b4 (q'' := fun n => n < xB R.task (eOf R) ∨ xX R.task (eOf R) ≤ n) fun _ => by omega) b5
      (q'' := fun n => n < xB R.task (eOf R) ∨ xX R.task (eOf R) ≤ n) fun _ => by omega
    have z5' := wd_but E.z bz5 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; omega
    vc_call popen_spec O hp hR h.at'.dims ⟨b5.bnd, by omega, by omega⟩ a5 z5' (o := word hd 288 + rd res 0 + n) (by omega) (n := 4) (by omega) (by omega) lv
      sl32 (fun t c => (rd_slice_lt (by omega)).trans (by rw [Nat.zero_add]; exact fl t c)) hz L5 (by omega)
    obtain ⟨b6, h6⟩ := h_j_popen
    vc_call pcnt_spec O h.at'.dims (by omega) (by omega)
    vc_step 1
    vc_call pdone_spec O sr
    vc
    have bz6 := but_trans bz5 b6 (q'' := fun n => n < xB R.task (eOf R) ∨ xX R.task (eOf R) ≤ n) fun _ => by keep_only od r2 t3 t4 k4 k5; unfold Ico; omega
    have M : Mid R i v.s (ts ++ [xr]) True (4 ≤ (ts ++ [xr]).length) (5 ≤ (ts ++ [xr]).length) (6 ≤ (ts ++ [xr]).length)
        (splice (splice px 293408 px'_0) 292896 (slice left 0 32)) sx :=
      ⟨fun _ a => eW ▸ wd_but (E.b a) bz6 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; omega, fun a => eQ ▸ wd_but (E.q a) bz6 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; omega, wd_but E.z bz6 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; omega,
        ⟨lv, fun a c => by
          rw [rd_splice_add (by omega) (by simp only [size_splice]; omega), rd_slice_lt (by omega), Nat.zero_add]; exact fl a (by omega)⟩,
        by omega, by omega, by omega, by omega, by omega, by omega⟩
    refine ⟨⟨by simp only [size_splice], bp2, by rw [b6.size]; omega, b6.bnd⟩, .inr rfl, ⟨nofun, fun a => absurd (h.form'.2 ?_) a⟩, fun _ =>
      ⟨M.early (by omega) (by omega) (wd_but a5 b6 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega) (by rw [ln]; exact L5.keep b6 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega), ?_⟩⟩
    · rw [dw]; exact ⟨h1, ok⟩
    have ek : (if (R.send v key i (ts ++ [xr])).seeds = [] then [] else (audOf R ((ts ++ [xr]).map (·.com))).map (seedAt ks)) = keys := by
      rw [send_mid hp (by omega) (by omega), audOf, if_pos hp, pd, ← hK]
      by_cases hD : i ∈ R.D
      · simp only [ln, hD, and_self, if_true]
        rw [if_neg (by intro a; have := congrArg List.length a; simp at this; subst this; simp at e3; omega)]
      · simp [hD]
    rw [ek, send_mid hp (by omega) (by omega)]
    have e0 : sumOf' R v i (ts ++ [xr]) = .nil := by rw [sumOf', if_neg (by omega)]
    have lg : (body ⟨R.gives v i (ts ++ [xr]), []⟩).length = lenP (R.task.cnt 4) := by rw [body_P, length_encP, Par.gives, length_tab, ln]
    refine wrote_of (a := sumOf' R v i (ts ++ [xr])) (b := tellOf R v i (ts ++ [xr])) (c := ⟨R.gives v i (ts ++ [xr]), []⟩) (n := n + lenP (R.task.cnt 4)) ?_ (by rw [lg, e0, n3, n1]; simp [body, E2E.Vec.nil, encP, encQ]) (by omega)
      (by rw [h_j_bytes.1, h_j_pcnt.1, show ∀ n, lenZ 16291530649 n = lenP n from lenZ_P] at h_j_pdone; exact h_j_pdone)
    rw [e0, show body .nil = [] from rfl, List.append_nil]
    refine Has.append.2 ⟨has_but h5 b6 fun _ _ => by simp only [List.length_append, List.length_replicate, Ico]; omega, ?_⟩
    rw [List.length_append, List.length_append, List.length_replicate, ← n1, ← n3, body_P, Par.gives, ln]
    exact h6
  · vc
    refine ⟨⟨size_splice, bp1, rfl, bs⟩, .inl rfl, ⟨fun _ a => ?_, fun _ => rfl⟩, nofun⟩
    have a := h.form'.1 a
    rw [h1] at a
    cases e : xr.com.word <;> rw [e] at a d8 <;> simp only [Par.WordP] at a <;> first | omega | simp at a
end Threshold.JPf.Pk
