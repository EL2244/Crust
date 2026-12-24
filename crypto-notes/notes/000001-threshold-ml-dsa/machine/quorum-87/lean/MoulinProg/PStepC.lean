import MoulinProg.PStepDef
import MoulinProg.POpen
import MoulinProg.PLogB
import MoulinProg.PCoin
import MoulinProg.PLast
import Lang.Keep
/-! The packed batch: the replies to rounds 4 to 10. -/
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
set_option maxHeartbeats 3200000 in
theorem pstepn_spec (h2 : 2 ≤ ts.length) (h8 : ts.length ≤ 8) :
    j_pstepn.Does O [word hd 288 + rd res 0, ts.length + 2] [px, sx, res, hd, ks, inp, ix, z] fun _ out =>
      Same px sx (out 0) (out 1) ∧ Next R i v key ts xr px sx res hd ks (out 0) (out 1) (out 2) := by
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
  have M := E.mid hp hR h2 (by omega) xr
  have g1 := h.loc.gS
  have g2 := h.loc.gW.1
  have g4 := h.loc.word
  have g5 := h.loc.sum.1
  have ew := h.word' (by omega)
  rw [← h.prv.1] at g1 f6
  rw [← h.prv.2] at g2 f7
  simp only [runPlan, hp, not_true, and_false, decide_false, Bool.false_eq_true, if_false, ← h.sum] at g5
  rw [← h.sum] at f1
  have nS' : R.S.Nodup := hR.S_sorted.imp fun h => Fin.ne_of_lt h
  have hL := E.log h2
  rw [show min (ts.length + 3) 12 = ts.length + 3 by omega] at hL
  have i2 := g1.1
  have ln : (ts ++ [xr]).length = ts.length + 1 := by simp
  have hz : ∀ n, base R.task + rb R.task (ts.length + 2 + 1) ≤ n → n < nS R.task → R.onS (vw v.s) i (ts ++ [xr]) n = 0 :=
    fun n a b => onS_zero hp hR v.s (by rw [ln]; exact a) b (by omega)
  have cl := (cnt_le R.task (ts.length + 2 + 1)).2
  vc_start
  vc_step 1
  vc_call pback_spec O bi si h.at' (by omega) h8 sxi (by omega) g1 f6 E.a fun _ => hL
  obtain ⟨b1, a1, L1⟩ := h_j_pback
  have L1 := L1 h2
  have s1 := b1.size
  vc_step 1
  rw [size_slice (by omega)]
  have b2 := but_splice (o := word hd 288 + rd res 0) b1.bnd (b := Lang.zeros 64) (fun _ => by rw [rd_zeros]; decide) (by rw [size_zeros, b1.size]; omega)
  have h3 := has_zeros (a := sx) (o := word hd 288 + rd res 0) (by rw [b1.size]; omega)
  rw [size_zeros] at b2
  generalize splice sx (word hd 288 + rd res 0) (Lang.zeros 64) = s3 at *
  have a2 := wd_but a1 b2 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega
  have L2 := L1.keep b2 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega
  have M2 := (M.but hp hR b1 (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) (fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega) (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩)
    (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩).but hp hR b2
    (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) (fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega) (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩)
    (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩
  have s2 := b2.size.trans b1.size
  have rm2 : Room R.task (eOf R) s3 := ⟨b2.bnd, by omega, by omega⟩
  have none : ts.length ≠ 4 ∨ i ∉ R.D → Has s3 (word hd 288 + rd res 0) (List.replicate 64 0 ++ body (sumOf' R v i (ts ++ [xr]))) ∧
      (body (sumOf' R v i (ts ++ [xr]))).length = 0 := fun c => by
    rw [sumOf', if_neg fun a => by rw [ln] at a; rcases c with c | c; omega; exact c a.2]
    exact ⟨by simpa [body, E2E.Vec.nil, encP, encQ] using h3, rfl⟩
  vc_cut px.size = px₀.size ∧ Bnd px 256 ∧ But (fun n => xB R.task (eOf R) ≤ n) sx₀ sx ∧
    Mid R i v.s (ts ++ [xr]) True (3 ≤ ts.length) (4 ≤ ts.length) (5 ≤ ts.length) px sx ∧
    Logged R.task (eOf R) (R.lay ((ts ++ [xr]).map (·.com))) (R.onS (vw v.s) i (ts ++ [xr]))
      (xb R.task (ts.length + 2 + 1) + if ts.length + 2 + 1 = 5 then 10 * R.task.b else if ts.length + 2 + 1 = 6 then R.task.b else 0)
      (lb R.task (ts.length + 2 + 1) + if ts.length + 2 + 1 < 7 then R.task.b else 0) sx ∧
    l = 64 + (body (sumOf' R v i (ts ++ [xr]))).length ∧ l ≤ 64 + 2916 * R.K ∧
    Has sx (word hd 288 + rd res 0) (List.replicate 64 0 ++ body (sumOf' R v i (ts ++ [xr])))
  · vc_split
    · have e : ts.length = 2 := by omega
      rw [e] at L2
      vc_call plog5_spec O hp hR h.at'.dims rm2 a2 L2
      obtain ⟨b3, L3⟩ := h_j_plog5
      vc
      have n := none (.inl (by omega))
      refine ⟨rfl, bp, but_mono b3 fun _ => by keep_only od r2 t3 t4 k4 k5; unfold Ico; omega, M2.but hp hR b3 (fun _ => ⟨by omega, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩)
        (fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega) (by omega) (by omega) (by omega), by rw [e]; exact L3, by omega, by omega,
        has_but n.1 b3 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩
    vc_split
    · have e : ts.length = 3 := by omega
      rw [e] at L2
      vc_call plog6_spec O hp hR h.at'.dims rm2 a2 L2
      obtain ⟨b3, L3, mx3⟩ := h_j_plog6
      vc
      have n := none (.inl (by omega))
      have M3 := M2.but hp hR b3 (c' := True) (d' := False) (e' := 4 ≤ ts.length) (f' := 5 ≤ ts.length)
        (fun _ => ⟨by omega, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) (fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega) nofun (by omega) (by omega)
      refine ⟨rfl, bp, but_mono b3 fun _ => by keep_only od r2 t3 t4 k4 k5; unfold Ico; omega, { M3 with mix := fun _ => mx3 }, by rw [e]; exact L3, by omega, by omega,
        has_but n.1 b3 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩
    have L2' : Logged R.task (eOf R) (R.lay ((ts ++ [xr]).map (·.com))) (R.onS (vw v.s) i (ts ++ [xr])) (xb R.task (ts.length + 3)) (lb R.task (ts.length + 3)) s3 := L2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    vc_split
    · have e : ts.length = 4 := by omega
      have hi : i ∈ R.S := p1.2 (by omega)
      obtain ⟨⟨s7, s8, v10, s10⟩⟩ := fW
      have z3 : rd z 3 = R.task.K := by simp only [zz.down]
      have zm : rd z 2 * rd z 10 < 2 ^ 64 := by simp only [zz.down]; omega
      have ix' : R.S.idxOf i = R.places.idxOf i := by rw [Par.places, List.idxOf_append, if_pos hi]
      have i3 := g2.1
      have B0 := wd_but (wd_but (E.b hi) b1 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega) b2 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega
      have B1 : W8 s3 (xB R.task (eOf R) + 8 * baseW R.task) (R.task.κ * R.task.b) fun _ => 0 :=
        (Wd.sub B0 (k := baseW R.task) (by omega)).congr fun t ht => onW_zero hp hR v.s (by omega) (by omega) (by omega)
      have f7' : xr.prv.gW.p.length = (given R.S (R.task.κ * R.task.b) R.f i).length := by
        rw [f7.1, e, t3]; simp only [Par.gLen, Par.toW, if_pos hi]; rfl
      vc_call args (pret_spec O nS' hi (by omega) b2.bnd (by omega) bi si (lo := R.task.κ * R.task.b) (l := xL R.task (eOf R)) (g := fun _ => 0) (by omega)
        (Nat.le_refl _) (show R.f ≤ _ by omega) B1 (fun a => absurd a (Nat.lt_irrefl _)) (by omega) (by omega) g2 f7')
        (by simp only [zz.down, zp.down, t5, t2, ix'])
      obtain ⟨b3, r3', -⟩ := h_j_pret
      have B2 : W8 sx (xB R.task (eOf R)) (nW R.task + 12) (R.onW (vw v.s) i (ts ++ [xr])) := by
        have k1 := wd_but (wd_mono B0 (show baseW R.task ≤ _ by omega)) b3 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega
        have k2 := wd_but (Wd.sub B0 (k := nW R.task) (m := 12) (by omega)) b3 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5 v10; unfold Ico; omega
        rw [v10] at k2 ⊢
        refine Wd.join (Wd.join (k1.congr fun n c => (onW_snoc hp hR v.s xr (by omega) fun _ => .inl c).symm) (Wd.congr r3' fun t c => ?_))
          (k2.congr fun t _ => (onW_snoc hp hR v.s xr (by omega) fun _ => .inr (by omega)).symm)
        rw [onW_back hp hR v.s _ c, ← e, getD_last]
      have rm3 : Room R.task (eOf R) sx := ⟨b3.bnd, by rw [b3.size]; omega, by rw [b3.size]; omega⟩
      vc_call pnc_spec O hp hR h.at'.dims rm3 B2 M2.live.1 (size_slice (by omega)) fun t c => (rd_slice_lt (by omega)).trans (M2.live.2 t (by omega))
      obtain ⟨b4, n4⟩ := h_j_pnc
      have B3 := wd_but B2 b4 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega
      have rm4 : Room R.task (eOf R) sx := ⟨b4.bnd, by rw [b4.size, b3.size]; omega, by rw [b4.size, b3.size]; omega⟩
      vc_call plogu_spec O hp hR h.at'.dims rm4 B3 n4
      obtain ⟨b5, x5, y5⟩ := h_j_plogu
      have B4 := wd_but B3 b5 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega
      have n5 := wd_but n4 b5 fun _ _ _ => by rw [← t3] at *; unfold Ico; omega
      have bb := but_trans (but_trans b3 b4 (q'' := fun n => Ico (xB R.task (eOf R)) (xQ R.task (eOf R)) n ∨ Ico (xX' R.task (eOf R)) (xD R.task (eOf R)) n)
        fun _ => by keep_only od r2 t3 t4 k4 k5 v10; unfold Ico; omega) b5 (q'' := fun n => Ico (xB R.task (eOf R)) (xQ R.task (eOf R)) n ∨ Ico (xX' R.task (eOf R)) (xD R.task (eOf R)) n)
        fun _ => by keep_only od r2 t3 t4 k4 k5; unfold Ico; omega
      have M5 : Mid R i v.s (ts ++ [xr]) True (3 ≤ ts.length) (4 ≤ ts.length) (5 ≤ ts.length) px sx :=
        { M2.but hp hR bb (c' := False) (d' := 3 ≤ ts.length) (e' := False) (f' := 5 ≤ ts.length) nofun (fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega)
            (fun _ => ⟨by omega, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) nofun (by omega) with
          b := fun _ _ => B4, x' := fun _ _ => x5, y' := fun _ _ => y5, nc := fun _ _ => n5 }
      have L5 := L2'.keep bb fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega
      have s5 : sx.size = s3.size := bb.size
      vc_split
      · have hD : i ∈ R.D := p2.2 (by omega)
        vc_call psumu_spec O hp hR h.at'.dims ⟨b5.bnd, by omega, by omega⟩ B4 hO hh h.keys hD x5 y5 (x := word hd 288 + rd res 0 + 64) (by omega) (by omega)
        obtain ⟨b6, u6⟩ := h_j_psumu
        have es : body (sumOf' R v i (ts ++ [xr])) = encP (addPad v.s.p (.show 7) R.D i (tab (648 * R.task.K) fun t => R.wt ptP i *
            ((R.lay ((ts ++ [xr]).map (·.com))).C.uval t (fun n _ => R.onW (vw v.s) i (ts ++ [xr]) n) 0 - R.onW (vw v.s) i (ts ++ [xr]) (oU R.task + t)))) := by
          rw [sumOf', if_pos ⟨by omega, hD⟩]; exact body_P _
        have el : (body (sumOf' R v i (ts ++ [xr]))).length = 2916 * R.K := by
          rw [es, length_encP, addPad, List.length_map, List.length_zipIdx, length_tab, lenP]; omega
        vc
        refine ⟨rfl, bp, but_trans bb b6 fun _ => by keep_only od r2 t3 t4 k4 k5; unfold Ico; omega, M5.but hp hR b6 (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩)
          (fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega) (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) (by omega),
          L5.keep b6 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega, by omega, by omega, Has.append.2 ⟨has_but (has_but h3 bb fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega) b6
            fun _ _ => by simp only [List.length_replicate, Ico]; omega, es ▸ u6⟩⟩
      · have n := none (.inr fun a => by have := p2.1 a; omega)
        vc
        exact ⟨rfl, bp, but_mono bb fun _ => by keep_only od r2 t3 t4 k4 k5; unfold Ico; omega, M5, L5, by omega, by omega, has_but n.1 bb fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩
    have n := none (if c : ts.length = 4 then .inr fun a => by have := p1.1 (p4 a); omega else .inl c)
    vc_split
    · have e : ts.length = 5 := by omega
      obtain ⟨w, hw, lw⟩ := (word_ok hp hR f3).2.2.1 e
      rw [hw] at g4 ew
      have i1 := g4.1
      vc_call args (pwpub_spec O bp (by omega) (by omega) bi si g4 lw (by omega)) (by simp only [zz.down, zp.down, t4])
      obtain ⟨bw, ww⟩ := h_j_pwpub
      have cw : (((ts ++ [xr]).map (·.com)).getD 5 .nil) = xr.com := by
        rw [List.map_append, ← e, ← List.length_map (f := Reply.com)]; exact getD_last _ _ _
      have M3 : Mid R i v.s (ts ++ [xr]) True (3 ≤ ts.length) (4 ≤ ts.length) False px s3 :=
        { M2.but hp hR (but_refl (q := fun _ => False) b2.bnd) (c' := True) (d' := 3 ≤ ts.length) (e' := 4 ≤ ts.length) (f' := False)
            (fun _ => ⟨by omega, fun _ _ _ => id⟩) (fun _ _ _ => id) (fun _ => ⟨by omega, fun _ _ _ => id⟩) (fun _ => ⟨by omega, fun _ _ _ => id⟩) nofun with
          live := ⟨M2.live.1, fun a c => (bw.same _ (by unfold Ico; omega)).trans (M2.live.2 a c)⟩, wp := nofun }
      have wp : W4 px 30752 (2048 * R.K) fun n => wpub (fun _ _ => 0) R ((ts ++ [xr]).map (·.com)) (n / 2048) (n % 2048) :=
        Wd.congr ww fun n _ => by unfold wpub; rw [cw, ew]; simp only [Nat.div_add_mod]
      vc_split
      · have hi : i ∈ R.S := p1.2 (by omega)
        have i0 := g5.1
        have f1' : xr.com.sum.p.length = 648 * R.K := by rw [f1.1, e, ← t4]; simp [Par.sumLen, t16, hp]
        vc_call pup_spec O hp hR h.at'.dims rm2 (M3.b trivial hi) bi si g5 f1'
        obtain ⟨b3, u3⟩ := h_j_pup
        vc
        refine ⟨bw.size, bw.bnd, but_mono b3 fun _ => by keep_only od r2 t3 t4 k4 k5; unfold Ico; omega, { M3.but hp hR b3 (f' := False) (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩)
            (fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega) (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) nofun with
          up := fun _ _ => Wd.congr u3 fun t _ => by unfold Par.uSum; rw [cw], wp := fun _ => wp }, L2'.keep b3 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega,
          by omega, by omega, has_but n.1 b3 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩
      · have hi : i ∉ R.S := fun a => by have := p1.1 a; omega
        vc
        exact ⟨bw.size, bw.bnd, but_refl b2.bnd, { M3 with up := fun _ a => absurd a hi, wp := fun _ => wp }, L2', by omega, by omega, n.1⟩
    · vc
      refine ⟨rfl, bp, but_refl b2.bnd, ?_, L2', by omega, by omega, n.1⟩
      by_cases e : ts.length = 4
      · have hi : i ∉ R.S := fun a => by have := p1.1 a; omega
        exact ⟨fun _ a => absurd a hi, M2.q, M2.z, M2.live, fun _ => M2.mix (by omega), fun _ a => absurd a hi, fun _ a => absurd a hi,
          fun _ a => absurd a hi, by omega, by omega⟩
      · exact ⟨fun _ => M2.b e, M2.q, M2.z, M2.live, fun _ => M2.mix (by omega), fun _ => M2.x' (by omega), fun _ => M2.y' (by omega),
          fun _ => M2.nc (by omega), fun _ => M2.up (by omega), fun _ => M2.wp (by omega)⟩
  obtain ⟨q1, q2, b3, M3, L3, n1, n2, h4⟩ := hcut
  have a3 := wd_but a2 b3 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; omega
  have s4 : sx.size = s3.size := b3.size
  vc_cut But (Ico (xX R.task (eOf R)) (xM R.task (eOf R))) sx₀ sx ∧ Logged R.task (eOf R) (R.lay ((ts ++ [xr]).map (·.com))) (R.onS (vw v.s) i (ts ++ [xr]))
    (xb R.task (ts.length + 2 + 1 + 1)) (lb R.task (ts.length + 2 + 1 + 1)) sx
  · vc_split
    · vc_call pcoins_spec O hp hR h.at'.dims ⟨b3.bnd, by omega, by omega⟩ a3 (by omega) (by omega) hz L3
      vc
      exact h_j_pcoins
    · have e : ts.length = 8 := by omega
      rw [e] at L3 ⊢
      vc_call plast_spec O hp hR h.at'.dims ⟨b3.bnd, by omega, by omega⟩ a3 L3
      vc
      exact h_j_plast
  obtain ⟨b4, L4⟩ := hcut
  have a4 := wd_but a3 b4 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega
  have M4 := M3.but hp hR b4 (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) (fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega)
    (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩
  have s5 := b4.size
  vc_call popen_spec O hp hR h.at'.dims ⟨b4.bnd, by omega, by omega⟩ a4 M4.z (o := word hd 288 + rd res 0 + l) (by omega) (by omega) (by omega) M4.live.1
    (size_slice (by omega)) (fun t c => (rd_slice_lt (by omega)).trans (M4.live.2 t (by omega))) hz L4 (by omega)
  obtain ⟨b5, h5⟩ := h_j_popen
  vc_call pcnt_spec O h.at'.dims (by omega) (by omega)
  vc_step 1
  vc_call pdone_spec O sr
  vc
  have M5 := M4.but hp hR b5 (c' := True) (d' := 4 ≤ (ts ++ [xr]).length) (e' := 5 ≤ (ts ++ [xr]).length) (f' := 6 ≤ (ts ++ [xr]).length)
    (fun a => ⟨a, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) (fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega) (fun a => ⟨by omega, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩)
    (fun a => ⟨by omega, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩) fun a => ⟨by omega, fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega⟩
  refine ⟨⟨q1, q2, by rw [b5.size]; omega, b5.bnd⟩, M5.early (by omega) (by omega) (wd_but a4 b5 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega)
    (by rw [ln]; exact L4.keep b5 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega), ?_⟩
  have es : (R.send v key i (ts ++ [xr])).seeds = [] := by
    rw [send_mid hp (by omega) (by omega)]; dsimp only; rw [if_neg (show ¬ ((ts ++ [xr]).length = 2 ∧ i ∈ R.D) by omega)]
  rw [if_pos es, send_mid hp (by omega) (by omega)]
  have e0 : tellOf R v i (ts ++ [xr]) = .nil := by rw [tellOf, if_neg (by omega), if_neg (by omega)]
  have lg : (body ⟨R.gives v i (ts ++ [xr]), []⟩).length = lenP (R.task.cnt (ts.length + 2 + 1)) := by
    rw [body_P, length_encP, Par.gives, length_tab, ln]
  refine wrote_of (a := sumOf' R v i (ts ++ [xr])) (b := tellOf R v i (ts ++ [xr])) (c := ⟨R.gives v i (ts ++ [xr]), []⟩)
    (n := l + lenP (R.task.cnt (ts.length + 2 + 1))) (keys := []) ?_ (by rw [lg, e0, n1]; simp [body, E2E.Vec.nil, encP, encQ]) (by omega)
    (by rw [h_j_bytes.1, h_j_pcnt.1, show ∀ n, lenZ 16291530649 n = lenP n from lenZ_P] at h_j_pdone; exact h_j_pdone)
  rw [e0, show body .nil = [] from rfl, List.append_nil, List.flatten_nil, List.append_nil]
  refine Has.append.2 ⟨has_but (has_but h4 b4 fun _ a b => by keep_only a b od r2 t3 t4 k4 k5; unfold Ico; omega) b5 fun _ _ => by
    simp only [List.length_append, List.length_replicate, Ico]; omega, ?_⟩
  rw [List.length_append, List.length_replicate, ← n1, body_P, Par.gives, ln]
  exact h5
end Threshold.JPf.Pk
