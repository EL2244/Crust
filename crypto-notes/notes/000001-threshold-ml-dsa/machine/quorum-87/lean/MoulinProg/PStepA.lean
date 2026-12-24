import MoulinProg.PStepDef
import MoulinProg.POpen
import MoulinProg.KRound
import Lang.Keep
/-! The packed batch: the reply to round 2. -/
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
theorem sums_S (h0 : ts = []) {sx' : Vec} {new : Nat → FP} (w : Wd 8 sx' (eOf R) (R.task.n0 + (nS R.task - base R.task)) new)
    (a : ∀ n, base R.task ≤ n → n < base R.task + (nS R.task - base R.task) → new n = R.onS (vw v.s) i [] n)
    (b : ∀ n, n < R.task.n0 → new (spot (base R.task) (nS R.task - base R.task) n) = R.onS (vw v.s) i [] (spot (base R.task) (nS R.task - base R.task) n) +
      if i ∈ openSet R.places R.task.fb (n / R.task.wd) then xr.prv.gS.getD ((summed R.places R.task.fb R.task.wd R.task.n0 i).idxOf n) 0 else 0) :
    W8 sx' (eOf R) (nS R.task + 12) (R.onS (vw v.s) i [xr]) := by
  have hp := h.at'.pk
  have hR := h.at'.hdr.ok
  obtain ⟨v1, v2, v3, v4, -⟩ := h.at'.dims.vals
  rw [show nS R.task + 12 = R.task.n0 + (nS R.task - base R.task) by omega]
  refine spot_ext (base := base R.task) w (by omega) (fun n c d => ?_) fun n c => ?_
  · rw [a n c d, onS_zero hp hR v.s (tr := []) c (by omega) (by simp), onS_zero hp hR v.s (tr := [xr]) c (by omega) (by simp)]
  · rw [b n c, onS_dealt hp hR v.s [] c, onS_dealt hp hR v.s [xr] c, pshare_got _ (List.headD [xr] .nil).prv.gS]; rfl
theorem sums_W (h0 : ts = []) {sx' : Vec} {new : Nat → FP} (w : Wd 8 sx' (xB R.task (eOf R)) (R.task.n1 + (nW R.task - baseW R.task)) new)
    (a : ∀ n, baseW R.task ≤ n → n < baseW R.task + (nW R.task - baseW R.task) → new n = R.onW (vw v.s) i [] n)
    (b : ∀ n, n < R.task.n1 → new (spot (baseW R.task) (nW R.task - baseW R.task) n) = R.onW (vw v.s) i [] (spot (baseW R.task) (nW R.task - baseW R.task) n) +
      if i ∈ openSet R.S R.f (n / R.task.wd) then xr.prv.gW.p.getD ((summed R.S R.f R.task.wd R.task.n1 i).idxOf n) 0 else 0) :
    W8 sx' (xB R.task (eOf R)) (nW R.task + 12) (R.onW (vw v.s) i [xr]) := by
  have hp := h.at'.pk
  have hR := h.at'.hdr.ok
  obtain ⟨-, -, -, -, -, -, -, -, v9, v10, -⟩ := h.at'.dims.vals
  rw [show nW R.task + 12 = R.task.n1 + (nW R.task - baseW R.task) by omega]
  refine spot_ext (base := baseW R.task) w (by omega) (fun n c d => ?_) fun n c => ?_
  · rw [a n c d, onW_zero hp hR v.s (tr := []) c (by omega) (by simp), onW_zero hp hR v.s (tr := [xr]) c (by omega) (by simp)]
  · rw [b n c, onW_dealt hp hR v.s [] c, onW_dealt hp hR v.s [xr] c, pshare_got _ (List.headD [xr] .nil).prv.gW.p]; rfl
set_option maxHeartbeats 1600000 in
theorem pstep0_spec (h0 : ts = []) (hD : Dithers o R i rid ks v.blk y.1.x.com.word) :
    j_pstep0.Does O [word hd 288 + rd res 0] [sx, res, hd, ks, inp, ix, z] fun _ out =>
      Same px sx px (out 0) ∧ Next R i v key ts xr px sx res hd ks px (out 0) (out 1) := by
  have sS := @sums_S O o hO R i rid v key ts y rc xr px sx res hd ks inp ix z h h0
  have sW := @sums_W O o hO R i rid v key ts y rc xr px sx res hd ks inp ix z h h0
  subst h0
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
  obtain ⟨⟨s1, s2, s3, s4, s5, s6⟩⟩ := fS
  obtain ⟨b, hb, ob⟩ := (word_ok hp hR f3).2.1 (by simp)
  have g1 := h.loc.gS
  have ⟨g2, g3⟩ := h.loc.gW
  have g4 := h.loc.word
  rw [hb] at g4 hD
  rw [← h.prv.1] at g1 f6
  rw [← h.prv.2] at g2 g3 f7
  simp only [Par.gLen, List.length_nil, Nat.zero_add, if_true] at f6 f7
  have nS' : R.S.Nodup := hR.S_sorted.imp fun h => Fin.ne_of_lt h
  have ea : W8 sx (eOf R) (R.task.n0 + (nS R.task - base R.task)) (R.onS (vw v.s) i []) := by
    rw [show R.task.n0 + (nS R.task - base R.task) = nS R.task + 12 by omega]; exact E.a
  have i3 := g2.1
  have z24 : rd z 24 ≤ rd z 25 := by simp only [zz.down]; omega
  have i1 := g4.1
  rw [ob.1] at i1
  vc_start
  vc_step 1
  vc_call args (psums_spec O (base := base R.task) t11 hh.me (by omega) bs ss bi si Md.P (.inl rfl) (show 0 < R.task.wd by omega) (by omega) (by omega) (by omega)
    (show R.task.fb < _ by omega) ea (encZ_P _ ▸ g1) f6) (by simp only [zz.down, zp.down, t1] <;> rfl)
  obtain ⟨b1, new, w1, w2, w3⟩ := h_j_psums
  have a1 := sS w1 w2 w3
  vc_cut But (Ico (xB R.task (eOf R)) (xX R.task (eOf R))) sx₀ sx ∧ Early R i v.s [xr] px sx
  · have zk : W8 sx (xZ R.task (eOf R)) (R.task.wd * nD R.task) (R.zAt (vw v.s) i) := wd_but E.z b1 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5 s5 s6; unfold Ico; omega
    vc_split
    · have hi : i ∈ R.S := p1.2 (by omega)
      obtain ⟨⟨s7, s8, s9, s10⟩⟩ := fW
      have z19 : rd z 19 = R.task.n1 ∧ rd z 9 = R.task.wd := by simp only [zz.down, and_self]
      have z26 : rd z 26 ≤ rd z 27 := by simp only [zz.down]; omega
      have ix' : R.S.idxOf i = R.places.idxOf i := by rw [Par.places, List.idxOf_append, if_pos hi]
      have eb : W8 sx (xB R.task (eOf R)) (R.task.n1 + (nW R.task - baseW R.task)) (R.onW (vw v.s) i []) := by
        rw [show R.task.n1 + (nW R.task - baseW R.task) = nW R.task + 12 by omega]
        exact wd_but (E.b hi) b1 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5 s5 s6 s8 s9; unfold Ico; omega
      vc_call args (psums_spec O (base := baseW R.task) nS' hi (by omega) b1.bnd (by rw [b1.size]; omega) bi si Md.P (.inl rfl) (show 0 < R.task.wd by omega) (by omega)
        (by omega) (by omega) (show R.f < _ by omega) eb (encZ_P _ ▸ g2) f7.1) (by simp only [zz.down, zp.down, t5, t2, ix'] <;> rfl)
      obtain ⟨b2, new2, u1, u2, u3⟩ := h_j_psums
      have a2 := sW u1 u2 u3
      have c33 : rd z 33 = Index.cdiv (rd z 19) (rd z 9) := by simp only [zz.down, zp.down] <;> rfl
      vc_step 2
      have en : xr.prv.gW.p.length = j_pnsum_r := by
        rw [f7.1, h_j_pnsum.1, summed_eq nS' (.inl ⟨hi, rfl⟩)]; simp only [zz.down, zp.down, t5, t2, ix']
      have eq : W4 sx (xQ R.task (eOf R)) (R.task.n2 + 0) (R.onQ (vw v.s) i []) :=
        wd_but (wd_but (E.q hi) b1 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5 s5 s6 s8 s9; unfold Ico; omega) b2 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5 s5 s6 s8 s9; unfold Ico; omega
      vc_call args (psums_spec O nS' hi (by omega) b2.bnd (by rw [b2.size, b1.size]; omega) bi si Md.q (.inr ⟨rfl, rfl⟩) (show 0 < R.task.wd by omega)
        (by omega) (by omega) (Nat.le_refl _) (show R.f < _ by omega) eq (encZ_Q _ ▸ g3) f7.2)
        (by rw [h_j_bytes.1, ← en, ← lenZ_P]; simp only [zz.down, zp.down, t5, t2, ix'] <;> rfl)
      obtain ⟨b3, new3, y1, -, y3⟩ := h_j_psums
      have a3 : W4 sx (xQ R.task (eOf R)) R.task.n2 (R.onQ (vw v.s) i [xr]) := Wd.congr y1 fun n hn => by
        have := y3 n hn
        rw [spot, if_pos hn] at this
        rw [this]; unfold Par.onQ; rw [pshare_got _ (List.headD [xr] .nil).prv.gW.q]; rfl
      have a2' := wd_but a2 b3 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega
      vc_call phat_spec O hp hR h.at'.dims ⟨b3.bnd, by rw [b3.size, b2.size, b1.size]; omega, by rw [b3.size, b2.size, b1.size]; omega⟩ a2'
      obtain ⟨b4, hat⟩ := h_j_phat
      vc
      have bb := but_trans (but_trans b2 b3 (q'' := Ico (xB R.task (eOf R)) (xZ R.task (eOf R))) fun _ => by keep_only od r2 t3 t4 k4 k5 s5 s6 s8 s9; unfold Ico; omega) b4
        (q'' := fun n => Ico (xB R.task (eOf R)) (xZ R.task (eOf R)) n ∨ Ico (xH R.task (eOf R)) (xX R.task (eOf R)) n) fun _ h => h
      refine ⟨but_mono bb fun _ => by keep_only od r2 t3 t4 k4 k5; unfold Ico; omega, wd_but a1 bb fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega,
        fun _ => wd_but a2' b4 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega, fun _ => wd_but a3 b4 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega,
        wd_but zk bb fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega, fun _ _ => hat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a <;> simp at a
    · have hi : i ∉ R.S := fun a => by have := p1.1 a; omega
      vc
      refine ⟨but_refl b1.bnd, a1, fun a => absurd a hi, fun a => absurd a hi, zk, fun _ a => absurd a hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intro a <;> simp at a
  obtain ⟨b2, E2⟩ := hcut
  have q2 := b2.size.trans b1.size
  vc_step 1
  rw [size_slice (by omega)]
  have b3 := but_splice (o := word hd 288 + rd res 0) b2.bnd (b := Lang.zeros 64) (Bnd.zeros (by decide)) (by rw [size_zeros]; omega)
  have h3 := has_zeros (a := sx) (o := word hd 288 + rd res 0) (by omega)
  rw [size_zeros] at b3
  have E3 := E2.but1 (by simp) b3 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega
  generalize splice sx (word hd 288 + rd res 0) (Lang.zeros 64) = u3 at *
  vc_cut But (Ico (xX R.task (eOf R)) (word hd 288 + rd res 0 + n)) sx₀ sx ∧ n = 64 + (body (tellOf R v i [xr])).length ∧ n ≤ 64 + 3 * R.task.n2 ∧
    Has sx (word hd 288 + rd res 0) (List.replicate 64 0 ++ body (tellOf R v i [xr]))
  · vc_split
    · have hi : i ∈ R.D := p2.2 (by omega)
      have z13 : rd z 13 = R.task.Kc := by simp only [zz.down]
      have es : (slice inp (rd ix 1) 64).toList = b := ob.1 ▸ g4.slice
      vc_call args (rounding_spec O hO t16 hR hh h.keys hi (salt := slice inp (rd ix 1) 64) (es ▸ ob) (es ▸ hD) b3.bnd (by rw [b3.size]; omega)
        (s := R.xsP v i [xr]) t14.symm (by omega) (E3.hat rfl (p4 hi)) (wd_mono (E3.q (p4 hi)) (by omega))
        (ot := xX R.task (eOf R)) (t := word hd 288 + rd res 0 + 64) (by omega) (by omega) (by rw [b3.size]; omega)) (by simp only [zz.down, zp.down])
      obtain ⟨o1, o2⟩ := h_j_rounding
      have b4 := but_only o1
      have et : body (tellOf R v i [xr]) = encQ (tab (3840 * R.task.Kc) fun n =>
          R.rounded v i (R.xsP v i [xr]) n - R.wt ptQ i * R.onQ (vw v.s) i [xr] n + padAt v.s.q .round R.D i n) := by
        rw [tellOf, if_pos ⟨rfl, hi⟩]; rfl
      vc
      rw [et, length_encQ, length_tab]
      refine ⟨but_mono b4 fun n => by simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left, Ico]; omega,
        by omega, by omega, Has.append.2 ⟨has_but h3 b4 fun n => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left, Ico, List.length_replicate]; omega, o2⟩⟩
    · have hi : i ∉ R.D := fun a => by have := p2.1 a; omega
      have et : tellOf R v i [xr] = .nil := by rw [tellOf, if_neg fun a => hi a.2, if_neg (by simp)]
      vc
      rw [et]
      exact ⟨but_refl b3.bnd, by simp [body, E2E.Vec.nil, encP, encQ], by omega, by simpa [body, E2E.Vec.nil, encP, encQ] using h3⟩
  obtain ⟨b4, n1, n2, h4⟩ := hcut
  have E4 := E3.but1 (by simp) b4 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega
  have lR := lenP_le R.task.R
  have q4 := b4.size.trans (b3.size.trans q2)
  vc_call psq_spec O hp hR h.at'.dims ⟨b4.bnd, by omega, by omega⟩ E4.a E4.z (o := word hd 288 + rd res 0 + n) (by omega)
    (R.live [xr.com]) (by omega)
  obtain ⟨b5, h5⟩ := h_j_psq
  vc_step 1
  vc_call pdone_spec O sr
  vc
  refine ⟨⟨rfl, bp, b5.size.trans q4, b5.bnd⟩, E4.but1 (by simp) b5 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega, ?_⟩
  have es : (R.send v key i [xr]).seeds = [] := by
    rw [send_mid hp (by simp) (by simp)]; dsimp only; rw [if_neg (show ¬ ([xr].length = 2 ∧ i ∈ R.D) by simp)]
  rw [List.nil_append, if_pos es, send_mid hp (by simp) (by simp)]
  have e0 : sumOf' R v i [xr] = .nil := by rw [sumOf', if_neg (by simp)]
  have lg : (body ⟨R.gives v i [xr], []⟩).length = lenP R.task.R := by rw [body_P, length_encP, Par.gives, length_tab]; rfl
  refine wrote_of (a := sumOf' R v i [xr]) (b := tellOf R v i [xr]) (c := ⟨R.gives v i [xr], []⟩) (n := n + lenP R.task.R) (keys := []) ?_ (by rw [lg, e0, n1]; simp [body, E2E.Vec.nil, encP, encQ]) (by omega) (by rw [h_j_bytes.1, show rd z 11 = R.task.R by simp only [zz.down], show ∀ n, lenZ 16291530649 n = lenP n from lenZ_P] at h_j_pdone; exact h_j_pdone)
  rw [e0, show List.replicate 64 0 ++ ([] : List Bytes).flatten ++ body .nil = List.replicate 64 0 from rfl]
  refine Has.append.2 ⟨has_but h4 b5 fun _ _ => by simp only [List.length_append, List.length_replicate, Ico]; omega, ?_⟩
  rw [List.length_append, List.length_replicate, ← n1, body_P]
  exact h5
end Threshold.JPf.Pk
