import CoordinatorProg.LineY
import CoordinatorProg.LineTied
/-! The entry l_step. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {op : Ops} {c : Lot} {B : Ledger} {Y : Rerun}

/-- A process with the task and the place only. -/
noncomputable def bareP (c : Lot) (i : Place) : SP :=
  { p := (0, 0), hd := c.hd, name := none, i := i, nonce := fun _ => 0, dk := [], cts := [], sv := [], share := .nil, pk := fun _ => [] }
theorem step_stop (f : Fine c) (i : Place) : 16 ≤ c.R.stop i := by
  have k := (Pk.task_eq f.ok.2.1 f.ok.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold Par.stop
  rw [if_neg (by rw [k.2]; decide), k.1]
  split <;> omega
theorem step_view {Y' : Rerun} (e : Y'.i = Y.i ∧ Y'.rk = Y.rk) (a : Y.ω.1 = zeroOm.1 ∧ Y.ω.2.1 = zeroOm.2.1) (b : Y'.ω.1 = zeroOm.1 ∧ Y'.ω.2.1 = zeroOm.2.1) :
    (Y'.view op c B).s = (Y.view op c B).s := by
  unfold Rerun.view view
  dsimp only
  rw [e.1, e.2, a.1, a.2, b.1, b.2]
theorem step_text (f : Fine c) {ks : Vec} (h : Y.seeds = tab (c.seedNo Y.i) (seedAt ks)) : let m := c.R.send (Y.view op c B) zeroKey Y.i Y.tr
    Y.text op c B = plain ({ m with seeds := [] }, []) (if m.seeds = [] then [] else (audOf c.R (Y.tr.map (·.com))).map (seedAt ks)) := by
  unfold Rerun.text
  dsimp only
  rw [show c.R.send (Y.view op c B) .nil Y.i Y.tr = c.R.send (Y.view op c B) zeroKey Y.i Y.tr by
    have n : ¬ c.R.kind = .reshare := by rw [show c.R.kind = .batch from f.ok.2.1.1]; decide
    rw [Par.send, Par.send, if_neg n, if_neg n]]
  congr 1
  split
  · rfl
  · next ne =>
    refine List.map_congr_left fun u hu => ?_
    have l := Al.aud_lt _ u hu
    rw [(y_seeds (i := Y.i) f).2] at l
    rw [h, Lot.seedNo, if_pos (Al.seeds_ne ne).2, post_tab _ _ l]
theorem step_cases {r : Bytes} {y : Got} (aux ok) (kb : c.R.kind = .batch) (lt : ¬ 15 ≤ Y.tr.length)
    (ey : (runPlan c.R Y.i Y.tr.length c.R.places.length).read r = some y) : ∃ (v : Common) (Y' : Rerun),
    let x : Reply := ⟨v, { y.1.x.prv with ok := ok }⟩; let C := Bound op c B Y.i (Y.tr.length + 2) y ∧ c.R.Form Y.i Y.tr.length x ∧ c.R.test (Y.tr.map (·.com)) v
    (v.sum = y.1.x.com.sum ∧ v.ents = y.1.x.com.ents ∧ v.word = match y.1.x.com.word with
      | .salt b => if c.R.kind = .batch ∧ Y.tr.length = 1 then auditOf (nAud c.R) (nPairs c.R) b (op.ro (.pub (.audit B.rid b))).byte else .salt b
      | w => w) ∧ (Y'.i = Y.i ∧ Y'.rk = Y.rk) ∧ Y'.seeds = Y.seeds ∧ Y'.tr = Y.tr ++ [x] ∧
    (Y'.ω = Y.ω ∨ ∃ l, Y'.ω = omOf l) ∧ (∀ b, y.1.x.com.word = .salt b → Y.tr = [] →
      Y'.ω = omOf (Y.seeds.zipIdx.map fun s => op.ro (.key s.1 (.dither B.rid b Y.i s.2)))) ∧
    (C → Y.step op c B r aux ok = some Y') ∧ (¬ C → Y.step op c B r aux ok = none) := by
  unfold Rerun.step
  rw [if_neg lt, ey, Option.bind_some]
  refine ⟨_, _, ?_, ?_, ?_, ?_, ?_, ?_, fun h => if_neg (not_not_intro h), fun h => if_pos h⟩
  · refine ⟨rfl, rfl, ?_⟩
    dsimp only; cases y.1.x.com.word <;> simp only [kb, true_and]
  · exact ⟨rfl, rfl⟩
  · rfl
  · rfl
  · dsimp only; split
    · split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · intro b hb h0; dsimp only; rw [hb]; exact if_pos h0
attribute [local irreducible] Par.send plain in
theorem step_some (T : Tied O op) (z : Store) (pub sec inp e : Vec) (aux ok') (g : YRep op c B Y pub sec) (bi : Bnd inp 256) :
    l_step.Gives O [pub, sec, inp, e, e, e] fun l => Out.Did z l [] (Run op ((Y.step op c B inp.toList aux ok').map (c, B, ·))) := by
  obtain ⟨z1, z2, bp, bs⟩ := g.size
  obtain ⟨r0, r1⟩ := g.round
  have f := g.fine
  have stop := step_stop f Y.i
  have off : ∀ (p s : Vec), 0 < p.size → Out.Did z [.commit ((wr p 0 0).toList, s.toList), .reply [] []] [] (Run op none) :=
    fun p s h => y_did (y_none (rd_wr_same h))
  vc_start
  vc_step 2
  · omega
  vc_step 2
  · vc
    rw [Rerun.step, if_pos (by omega)]
    exact off _ _ (by omega)
  have lt : ¬ 15 ≤ Y.tr.length := by omega
  vc_step 3
  obtain rfl : n = Y.tr.length + 2 := by omega
  have sh := g.hdr.size
  have H := g.hdr.keep (hd' := wr (slice pub 64 608) 9 (Y.tr.length + 2)) ⟨by rw [size_wr, sh], g.hdr.bnd.wr (by omega)⟩
    (fun _ _ _ a _ _ => rd_wr_ne a) ⟨rfl, g.hdr.bpx⟩ ⟨rfl, g.hdr.bsx⟩
  have h9 : rd (wr (slice pub 64 608) 9 (Y.tr.length + 2)) 9 = Y.tr.length + 2 := rd_wr_same (by omega)
  have Ks := g.keys.keep (hd' := wr (slice pub 64 608) 9 (Y.tr.length + 2)) ⟨size_wr, fun _ _ _ => rd_wr_ne (by omega)⟩ ⟨g.keys.size, g.keys.bnd⟩ fun _ _ => rfl
  have same : ∀ k, k ≠ 9 → rd (wr (slice pub 64 608) 9 (Y.tr.length + 2)) k = rd (slice pub 64 608) k := fun _ => rd_wr_ne
  generalize wr (slice pub 64 608) 9 (Y.tr.length + 2) = u at *
  have su := H.size
  have F := runform_run O (U := c.U) (P := bareP c Y.i) _ (Lang.zeros 9) u Y.tr.length rfl size_zeros H.toParams f.ok.1 f.sorted ⟨h9, by show _ < c.R.stop Y.i; omega⟩
  rw [show listed c.U (bareP c Y.i).hd (Y.tr.length + 2) = c.R.places from if_neg fun x => by
    have k := (Pk.task_eq f.ok.2.1 f.ok.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have : c.R.k + 8 < _ := x.2
    omega] at F
  vc_call F
  have P : IsPlan (runPlan c.R Y.i Y.tr.length c.R.places.length) pl := h_j_runform.1
  vc_call (j_read.spec O _ _ pl inp size_zeros P bi)
  obtain ⟨-, a2, a3⟩ := h_j_read
  cases ey : (runPlan c.R Y.i Y.tr.length c.R.places.length).read inp.toList with
  | none =>
    rw [ey, bit_neg (by simp)] at a2
    vc_step 1
    · vc; rw [Rerun.step, if_neg lt, ey]; exact off _ _ (by omega)
    · omega
  | some y =>
  rw [ey, bit_pos (by simp)] at a2
  have L := a3 y ey
  vc_step 1
  · omega
  obtain ⟨v, Y', ⟨v1, v2, v3⟩, ei, es, et, eo, ed, c1, c0⟩ := step_cases (op := op) (B := B) aux ok' f.ok.2.1.1 lt ey
  vc_step 1
  vc_call (tied_spec O T (B := B) (n := Y.tr.length + 2) H.toParams P L
    ⟨decide_eq_false fun x => x.2.2 f.ok.2.1, by show (if _ then _ else _) = _ ∨ (if _ then _ else _) = _; split <;> simp, List.idxOf_lt_length_of_mem H.me⟩
    ⟨Keyed.y64 (g.ths _ (by omega)), Keyed.y64 (by have := g.ths (Y.tr.length + 2 + 1) (by omega); rwa [show 1024 + 64 * (Y.tr.length + 2 + 1) = 1088 + 64 * (Y.tr.length + 2) by omega] at this)⟩)
  vc_step 1
  · vc
    rw [c0 fun x => by rw [bit_pos x.1] at h_l_tied; omega]
    exact off _ _ (by omega)
  have bd : Bound op c B Y.i (Y.tr.length + 2) y := Classical.byContradiction fun x => hc (h_l_tied.trans (bit_neg x))
  vc_step 3
  have o' : Y'.ω.1 = zeroOm.1 ∧ Y'.ω.2.1 = zeroOm.2.1 := eo.elim (fun e => e ▸ g.om) fun ⟨_, e⟩ => e ▸ ⟨rfl, rfl⟩
  have ev := step_view (op := op) (c := c) (B := B) ei g.om o'
  have N := eng.next_spec O op T c.R Y.i B.rid (Y'.view op c B) zeroKey c.x.key Y.tr y _ v ok' (pxOf pub) (sxOf sec) (Lang.zeros 4) u (ksOf sec)
    (slice pub 32 32) inp ix trivial H (ev ▸ Ks) (ev ▸ g.st) (by omega) h9 L size_zeros (by rw [rd_zeros]; omega)
    (by have := g.rho.slice; rwa [show (rhoBytes c.x.key.ρ).length = 32 by simp [rhoBytes, tab]] at this) v1 v2 v3 fun h0 b hb _ hi s hs n k => by
      rw [(y_seeds (i := Y.i) f).2] at hs
      unfold Rerun.view view
      dsimp only
      rw [dif_pos ⟨by omega, n.isLt, k.isLt⟩, ed b hb h0]
      simp [omOf, g.seeds, Lot.seedNo, hi, tab, hs]
  dsimp only at N c1 c0
  rw [← et] at N
  have tx := step_text (op := op) (B := B) (Y := Y') (ks := ksOf sec) f (by rw [es, ei.1]; exact g.seeds)
  have tl : Y'.tr.length = Y.tr.length + 1 := by rw [et, List.length_append]; rfl
  rw [ei.1] at tx
  dsimp only [pxOf, sxOf, ksOf] at N tx
  vc_call N
  obtain ⟨n1, -, -, n4, n5⟩ := h_j_enext
  vc_step 1
  · vc
    rw [c0 fun x => hc (n4.2 x.2)]
    exact off _ _ (by rw [size_splice]; omega)
  have r2 : r = 2 := Classical.byContradiction hc
  obtain ⟨n6, n7⟩ := n5 r2
  rw [if_neg fun x => by omega] at n7
  obtain ⟨⟨w1, -, ⟨-, w2, -⟩, w3⟩, w4⟩ := n7
  rw [← tx] at w1 w2 w3
  rw [c1 ⟨bd, n4.1 r2⟩]
  rw [← ev] at Ks
  rw [← ei.1] at n1 n6 Ks
  rw [rd_zeros, Nat.add_zero] at w1
  clear N n5 c0 c1 n4 tx F
  have s1 := sz_pub'
  have s2 := sz_sec'
  generalize pub' = px at *
  vc_step 1
  vc_call (j_put64.spec O _ _ (size_slice (by first | omega | (rw [size_splice]; omega))) (by omega))
  vc
  have keep : ∀ k, 16 ≤ k → k < 108800 → rd (wr (splice (splice pub 108800 px) 8 pub') 0 (Y.tr.length + 2 + 1)) k = rd pub k := fun k a b => by
    rw [rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega)]
  have sz : (wr (splice (splice pub 108800 px) 8 pub') 0 (Y.tr.length + 2 + 1)).size = pub.size := by rw [size_wr, size_splice, size_splice]
  refine y_run (y_make f (px := px) (sx := sec') (hd := u) (ks := ksOf sec) (((bp.splice n1.bpx).splice (y_le h_j_put64)).wr (by omega)) (bs.splice n1.bsx)
    (by rw [sz]; omega) (by rw [size_splice]; omega) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => by rw [rd_splice_out (by omega), rd_ksOf hk])
    (fun k a b => by rw [keep _ (by omega) (by omega), same k b, rd_slice_lt a]) n1 Ks n6 ⟨by rw [rd_wr_same (by rw [size_splice, size_splice]; omega)]; omega, by omega⟩
    (g.rho.keep sz fun k a b => keep k (by omega) (by rw [show (rhoBytes c.x.key.ρ).length = 32 by simp [rhoBytes, tab]] at b; omega))
    (fun n hn => (g.ths n hn).keep sz fun k a b => keep k (by omega) (by rw [len_y] at b; omega)) o' (by rw [es, ei.1]; exact g.seeds) w1 ?_ w3)
  · rw [rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_in (by omega) (by omega) (by omega), Nat.add_sub_cancel_left]
  · rw [rd_splice_in (by omega) (by omega) (by omega), Nat.add_sub_cancel_left]
  · rw [← w2, ← h_j_put64]
    exact (Has.splice (by rw [size_splice]; omega)).keep size_wr fun k a _ => rd_wr_ne (by omega)
theorem line_step : ∀ O o, Tied O o → ∀ x (z : Store) r aux ok, Run o x z → IsBytes r → Out.Did z (marks O l_step [z.1, z.2, r, [], [], []]) []
    (Run o (x.bind fun x => (x.2.2.step o x.1 x.2.1 r aux ok).map (x.1, x.2.1, ·))) := by
  intro O o T x z s aux ok r bs
  refine y_marks rfl ?_
  cases x with
  | none =>
    have := y_zero r
    vc_start
    vc_step 2
    · vc; exact y_did r
    · omega
  | some x => exact step_some O T z z.1.toArray z.2.toArray s.toArray #[] aux ok r (Bnd.toArray (by decide) bs)
end Threshold.JPf.Ln
