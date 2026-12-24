import MoulinProg.SRunA
/-! A reply in a run before its outputs: the engine, then the tags or the step that passes the commit point. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

/-- hd holds the old round and the next th; t is the inner state after the reply. -/
theorem run_spec {o : Ops} (T : Tied O o) {W : Num → Com} {U : Setup} {P : SP} {rid : Y} {J : Join} {y : Got} {rc : Nat} (t : RunSt)
    (px sx res hd ks kt inp ix : Vec) (passes : Nat) (adm : Adm W U P) (hrid : P.rid = some rid)
    (h : Hdr (U.par P.hd) P.i (eng.ep (U.par P.hd)) (eng.es (U.par P.hd)) (eng.mx (U.par P.hd)) hd px sx)
    (keys : Keys o (U.par P.hd) P.i rid (viewOf o U P rid J y).s P.share hd ks)
    (st : eng.St o (U.par P.hd) P.i (viewOf o U P rid J y).s P.share (keyOr P) (P.t.tr P.i) px sx)
    (hl : (P.t.tr P.i).length < (U.par P.hd).stop P.i ∧ rd hd 9 = (P.t.tr P.i).length + 2)
    (loc : Located (runPlan (U.par P.hd) P.i (P.t.tr P.i).length rc) y inp ix) (hr : res.size = 4 ∧ rd res 0 ≤ 40000)
    (hkt : kt.size = 6560 ∧ Bnd kt 256 ∧ ∀ k, P.hd.kh = some k → kt.toList = keyBytes k) (ht : Has hd 544 (bytesOf (thOf o P y)))
    (pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → pkAt ks j = P.pk j)
    (seeds : P.seeds = (if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then List.range (nPairs (U.par P.hd)) else []).map (seedAt ks))
    (sv : P.hd.kind = .keygen → Has ks 1192 P.sv ∧ P.sv.length = 64)
    (hp : passes = bit ((P.t.tr P.i).length + 1 = (U.par P.hd).stop P.i ∧ (U.par P.hd).keeps P.i)) :
    j_run.Does O [passes] [px, sx, res, slice kt 0 32, hd, ks, inp, ix] fun r out =>
      let R := U.par P.hd; let tr := P.t.tr P.i; let x := innerOf o U P rid y; let v := viewOf o U P rid J y; let th := thOf o P y
      let m := R.send v P.share P.i (tr ++ [x]); let cs := (tr ++ [x]).map (·.com)
      Hdr R P.i (eng.ep R) (eng.es R) (eng.mx R) hd (out 0) (out 1) ∧ (out 2).size = 4 ∧ r ≤ 2 ∧
      (r = 0 ↔ ¬ R.Form P.i tr.length x) ∧ (r = 2 ↔ R.Form P.i tr.length x ∧ R.test (tr.map (·.com)) x.com) ∧
      (r = 2 → if tr.length + 1 = R.stop P.i ∧ R.keeps P.i then
          let Q : SP := { P with th := th, t := t, cs := some cs, out := R.out v P.i (tr ++ [x]) }
          Sends o U W Q rid th (passed o U Q cs (R.conv v P.i Q.out)) cs.length (rd res 0) hd (out 0) (out 1) (out 2) kt
        else
          let z := plain ({ m with seeds := [] }, tagsOut o U P th (tr.length + 1) m)
            (if m.seeds = [] then [] else (audOf R cs).map fun c => P.seeds.getD c [])
          eng.St o R P.i v.s P.share (keyOr P) (tr ++ [x]) (out 0) (out 1) ∧ Has (out 1) (word hd 288 + rd res 0) z ∧ rd (out 2) 1 = z.length ∧
          z.length ≤ eng.mx R + 40000 ∧ z.length ≤ 2 ^ 25 ∧ Has (out 1) 0 (body m.ent) ∧ (body m.ent).length ≤ 8192 ∧
          rd (out 2) 2 = m.ent.p.length ∧ rd (out 2) 3 = m.ent.q.length) := by
  have k1 := kind_is_one h.toParams
  have sh := h.size
  have bh := h.bnd
  have sr := hr.1
  have sk := keys.size
  have sx0 : (slice kt 0 32).size = 32 := size_slice (by omega)
  have six := loc.size
  have h9 := hl.2
  have w1 : Num.le (slice hd 288 8).toList 0 8 = word hd 288 := le_slice_zero (Nat.le_refl _)
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = rd res 0 := ⟨_, rfl⟩
  have N := fun seed => next_run O T px sx res hd ks seed inp ix adm h keys st hl loc hr seeds
  rw [← hx0] at N ⊢
  vc_start
  vc_step 1
  vc_cut seed.toList = rhoBytes (keyOr P).ρ
  · vc_split
    · vc
      exact seed_key adm (fun c => hc (k1.2 c)) hkt.2.2
    · vc
      exact seed_zero adm (k1.1 (by omega))
  have ss : seed.size = 32 := by rw [size_of_toList hcut]; simp [rhoBytes, tab]
  vc_call (N seed hcut)
  obtain ⟨n1, n2, n3, n4, n5⟩ := h_j_enext
  have ex : x = x0 := by omega
  dsimp only
  vc_split
  rotate_left
  · vc
    exact ⟨n1, sz_res, n2, n3, n4, fun e => absurd e hc⟩
  have r2 : r = 2 := hc
  obtain ⟨n6, n7⟩ := n5 r2
  vc_split
  · have c : (P.t.tr P.i).length + 1 = (U.par P.hd).stop P.i ∧ (U.par P.hd).keeps P.i := bit_eq_one.1 (hp.symm.trans hc)
    rw [if_pos c] at n7
    obtain ⟨a1, a2, a3⟩ := keeps_at adm c.2
    have S := pass_spec O T (rho := seed) (W := W) (U := U) (rid := rid) (cs := (((P.t.tr P.i) ++ [(innerOf o U P rid y)]).map (·.com))) (kt := kt) (res := wr res 0 x) (v := (viewOf o U P rid J y)) (key := P.share)
      (P := { P with th := (thOf o P y), t := t, cs := some (((P.t.tr P.i) ++ [(innerOf o U P rid y)]).map (·.com)), out := (U.par P.hd).out (viewOf o U P rid J y) P.i ((P.t.tr P.i) ++ [(innerOf o U P rid y)]) })
      (first := (U.par P.hd).conv (viewOf o U P rid J y) P.i ((U.par P.hd).out (viewOf o U P rid J y) P.i ((P.t.tr P.i) ++ [(innerOf o U P rid y)])))
      ⟨n1, a1, ⟨hrid, keys.rid_at⟩, ⟨keys.size, keys.bnd⟩, fun j hj => pk j (a3 j hj),
        fun b => keys.share (by show P.hd.kind ≠ _; rw [show P.hd.kind = .batch from b]; nofun)
          (a2 (by rw [show P.hd.kind = .batch from b]; nofun)),
        hkt.1, hkt.2.1, fun k e => ⟨adm.task.2.2.2.2.2.2 k e, hkt.2.2 k e⟩⟩
      adm.sorted (adm.writes c.2) ⟨rfl, by rw [List.length_map, List.length_append]; exact c.1, c.2⟩ ht n7.1
      (fun b => by
        obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (adm.named b).2
        exact ⟨k, e, by have := n7.2; rwa [keyOr, e] at this⟩)
      (fun b => ⟨rfl, keys, (sv b).1, (sv b).2, view_wide o U P rid J y b (by have := stop_keygen (i := P.i) (R := (U.par P.hd)) b; omega)⟩)
      (fun b => by
        have nk : P.hd.kind ≠ .keygen := by rw [show P.hd.kind = .batch from b]; nofun
        obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (adm.named nk).2
        exact ⟨priv_of (P := { P with th := _, t := t, cs := _, out := _ }) ⟨adm.com, adm.ok, adm.me, adm.task, adm.who, adm.sorted, adm.named, adm.unnamed, adm.writes, adm.share, adm.desc⟩ b
          (a2 (by rw [show P.hd.kind = .batch from b]; nofun)) keys pk _ rfl, k, e, by rw [hcut, keyOr, e]; rfl⟩) ss
      ⟨by rw [size_wr]; omega, by rw [rd_wr_same (by omega)]; omega⟩
    rw [rd_wr_same (by omega), ex] at S
    subst ex
    vc_step 1
    vc_call S
    vc
    exact ⟨h_j_pass.1, sz_res, n2, n3, n4, fun _ => by rw [if_pos c]; exact h_j_pass.2⟩
  have c : ¬ ((P.t.tr P.i).length + 1 = (U.par P.hd).stop P.i ∧ (U.par P.hd).keeps P.i) := fun c => hc (hp.trans (bit_pos c))
  rw [if_neg c] at n7
  obtain ⟨⟨u1, u2, ⟨-, u3, u4, u5⟩, u6⟩, u7⟩ := n7
  dsimp only at u1 u2 u3 u4 u5 u6
  vc_call (j_lst.spec O _ hd _ size_zeros h.toParams adm.ok adm.sorted)
  have e9 : rd hd 9 - 1 = (P.t.tr P.i).length + 1 := by omega
  rw [e9] at h_j_lst
  have bl := h_j_lst.2.1
  have l3 := h_j_lst.2.2.2.1
  have l256 := ok_places_le adm.ok
  obtain ⟨g1, g2⟩ := tags_cases (o := o) h_j_lst adm.me (thOf o P y) ((U.par P.hd).send (viewOf o U P rid J y) P.share P.i ((P.t.tr P.i) ++ [(innerOf o U P rid y)]))
  rw [← h.par.2.2.2.2.2.2.2.2] at g1 g2
  have he := n1.eng
  have o8 : 8192 ≤ outEnd (U.par P.hd) := by unfold outEnd extAt kitAt; split <;> omega
  vc_split
  rotate_left
  · vc
    refine ⟨n1, sz_res, n2, n3, n4, fun _ => ?_⟩
    rw [if_neg c, g2 hc]
    exact ⟨n6, u1, u3, by omega, by omega, u2.1, u2.2, u4, u5⟩
  obtain ⟨nm', g3, g4, g5⟩ := g1 hc
  have S := j_tags.spec O T (U.par P.hd) P (thOf o P y) nm' ((U.par P.hd).send (viewOf o U P rid J y) P.share P.i ((P.t.tr P.i) ++ [(innerOf o U P rid y)])).ent sx ks hd (wr (Lang.zeros 1) 0 (rd li 0 - 2)) (rd li 2) (rd li 3)
    (word hd 288 + x0 + rd res 1) h.toParams l3 (by omega) ⟨keys.size, keys.bnd⟩ ht ⟨by rw [g3]; rfl, g4⟩ u2 n1.bsx
    ⟨by omega, by omega, he.2.2.2⟩ fun j hj => pk j (List.mem_of_mem_drop (List.mem_of_mem_take hj))
  dsimp only at S
  rw [← u4, ← u5, ← g5] at S
  vc_step 3
  have eo : o = word hd 288 + x0 := by have := h_load64.1; omega
  rw [← eo] at S
  vc_call S
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h_j_tags
  vc
  refine ⟨n1.keep ⟨sh, bh⟩ (fun _ _ _ _ _ _ => rfl) ⟨rfl, n1.bpx⟩ ⟨s3, s4⟩, by rw [size_wr]; omega, n2, n3, n4, fun _ => ?_⟩
  rw [if_neg c, plain_tags, List.length_append, rd_wr_same (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]
  exact ⟨eng.frame _ _ _ _ _ _ _ hd _ _ _ _ n1 n6 rfl s3 (fun _ _ => rfl) fun n _ a => s6 n (by omega),
    has_append.2 ⟨u1.keep s3 fun k _ b => s6 k (by omega), by rw [← u3, ← eo]; exact s5⟩, by omega, by omega, by omega,
    u2.1.keep s3 fun k _ b => s6 k (by have := u2.2; omega), u2.2, u4, u5⟩
end Threshold.JPf
