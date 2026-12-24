import CoordinatorProg.LineKit
/-! Parts of l_note. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {c : Lot} {B : Ledger} {i : Place}
variable {pub a px hd inp ix : Vec} {y : Got}
open MM.Share (groups)

theorem nt_old (f : Fine c) (i : Place) : Old c.U (mock c i) := old_of f.ok.1 f.sorted (by show c.hd.kind ≠ _; rw [f.ok.2.2.1]; decide)
theorem nt_lens (f : Fine c) : c.lens.1 ≤ 1408 ∧ c.lens.2 ≤ 24576 := by
  have := f.nums.2.2.2.1
  exact ⟨Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)), Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))⟩
theorem sum_spec {w : Nat → Fq} (f : Fine c) (h : Params c.R i hd) (L : Located (c.bare 20) y inp ix) (sp : px.size = 229376) (bp : Bnd px 256)
    (hw : W4 px 22560 49152 w) : l_sum.Does O [] [px, hd, inp, ix] fun r out => let e := fun j => (y.1.x.com.ents j).q
      r = bit (FitAll ptQ c.R.f c.R.S e 0 c.lens.2) ∧ Bnd (out 0) 256 ∧
        W4 (out 0) 22560 49152 (if FitAll ptQ c.R.f c.R.S e 0 c.lens.2 then fun t => w t + (readLong ptQ c.R.f c.R.S e 49152).getD t 0 else w) := by
  have G := nt_old f i
  have eG : ((mock c i).at c.U).G = c.R.S := G.G
  have ef : ((mock c i).at c.U).f = c.R.f := G.f
  obtain ⟨l1, l2⟩ := nt_lens f
  have sh := h.size
  have bh := h.bnd
  have si := L.size
  have q3 := h.par.2.2.1
  have e1 : (2816 + rd hd 3) / (rd hd 3 + 1) = c.lens.1 := by rw [q3]; rfl
  have e2 : (49152 + rd hd 3) / (rd hd 3 + 1) = c.lens.2 := by rw [q3]; rfl
  have ln : ∀ j ∈ c.R.S, (y.1.x.com.ents j).Len c.lens := fun j hj => by
    have := (L.fits.2.2.2.2.1 j).1; simpa only [Lot.bare, on, if_pos hj, Nat.reduceLeDiff, Nat.reduceEqDiff, if_false] using this
  have rows : Rows i c.R.S (fun j => (y.1.x.com.ents j).q) c.lens.2 (Lang.zeros 1) inp ix 8 0 (lenP c.lens.1) (lenP c.lens.1) 0 := fun k hk =>
    ⟨Nat.le_of_eq (ln _ (List.getElem_mem hk)).2.symm, by
      rw [if_neg (by omega), encZ_Q, ite_self, ← (ln _ (List.getElem_mem hk)).1]; exact (L.parts _).1.2⟩
  have F := fun (r : Vec) hr => fits_old O Md.q (P := mock c i) (r := r) h G (by decide) si L.bnd L.small hr (by omega) (eG ▸ rows)
  have Q := fun (r : Vec) hr hf => longq_old O (P := mock c i) (r := r) (n := 49152) (v := Lang.zeros 1) h G si L.bnd L.small hr (by omega)
    (by rw [eG, ef]; exact rows) hf
  rw [eG, ef] at F Q
  vc_start
  vc_step 1
  obtain ⟨el, -⟩ := h_j_bytes
  obtain rfl : l = lenP c.lens.1 := by rw [el, e1]; exact lenZ_P _
  vc_call F
  obtain ⟨f1, -, -⟩ := h_j_fits
  vc_split
  · have fit : FitAll ptQ c.R.f c.R.S (fun j => (y.1.x.com.ents j).q) 0 c.lens.2 := bit_eq_one.1 (f1.symm.trans hc)
    vc_call (fun r hr => Q r hr fit)
    vc_call addw_spec O (n := 32) (by omega) hw bp h_j_longq (by omega)
    vc
    exact ⟨f1, h_j_addw.2.1, by rw [if_pos fit]; exact h_j_addw.2.2.1⟩
  · vc
    exact ⟨f1, bp, by rw [if_neg (c := FitAll ptQ ..) fun z => hc (f1.trans (bit_pos z))]; exact hw⟩
/-- Only the reply to round 7 brings w. -/
theorem nt_word {n : Nat} (f : Fine c) (h : (c.bare n).Fits y) (h2 : 2 ≤ n) : (c.bare n).roots = false ∧
    (n = 7 → ∃ w, y.1.x.com.word = .wrnd w ∧ w.length = 49152) ∧ (n ≠ 7 → ∀ w, y.1.x.com.word ≠ .wrnd w) := by
  have z := h.2.2.1
  have k := f.nums.2.2.2.2.2.2.2.1
  have e : (c.bare n).word = if n ≤ 18 then wordPlan c.R (n - 2) else (0, 0) := by unfold Lot.bare; split <;> rfl
  rw [e, wordPlan, if_neg (c := _ ≠ _) fun z => z f.ok.2.1.1, k] at z
  refine ⟨?_, fun h7 => ?_, fun h7 w ew => ?_⟩
  · unfold Lot.bare; split
    · exact decide_eq_false fun z => z.2.2 f.ok.2.1
    · rfl
  · subst h7
    generalize y.1.x.com.word = v at z
    cases v <;> simp [wordForm] at z
    exact ⟨_, rfl, z.symm⟩
  · rw [ew] at z
    replace z := congrArg Prod.fst z
    repeat' split at z
    all_goals first | omega | cases z
theorem nt_fin {B' : Ledger} {t : Vec} {th : Y} (h : BRep c B pub) (hn : B.round ≤ 20) (sa : a.size = 2 ^ 18) (ba : Bnd a 256)
    (kp : ∀ u, (2 ≤ u ∧ u < 544) ∨ (608 ≤ u ∧ u < 16384) ∨ (24576 ≤ u ∧ u < 32768) → rd a u = rd pub u) (e1 : B'.round = B.round + 1)
    (e2 : B'.ths = E2E.upd B.ths (B.round + 1) th) (ht : t.toList = bytesOf th) (ok : rd a 1 = B'.ok.toNat ∧ (B'.ok = true → B.round = 20))
    (rid : Has a 544 (bytesOf B'.rid)) (ns : ∀ k, k < c.R.places.length → Has a (16384 + 64 * k) (bytesOf (B'.ns.getD k fun _ => 0)))
    (w : W4 a 55328 49152 B'.w) : BRep c B' (wr (splice a (24640 + 64 * B.round) t) 0 (B.round + 1)) := by
  have st : t.size = 64 := (size_of_toList ht).trans (bk_y _)
  have n1 := h.fine.nums.1
  have sp := h.size.1
  have bZ := (ba.splice (o := 24640 + 64 * B.round) (Pf.bnd_of_bytes ht (Pf.bytesOf_lt _))).wr (i := 0) (v := B.round + 1) (by omega)
  have hs : Has (wr (splice a (24640 + 64 * B.round) t) 0 (B.round + 1)) (24640 + 64 * B.round) (bytesOf th) :=
    ht ▸ (Has.splice (a := a) (by omega)).keep size_wr fun u x y => rd_wr_ne (by omega)
  generalize hZ : wr (splice a (24640 + 64 * B.round) t) 0 (B.round + 1) = Z at bZ hs ⊢
  have sZ : Z.size = 2 ^ 18 := by rw [← hZ, size_wr, size_splice, sa]
  have k1 : ∀ u, 1 ≤ u → u < 24640 + 64 * B.round ∨ 24704 + 64 * B.round ≤ u → rd Z u = rd a u := fun u x y => by
    rw [← hZ, rd_wr_ne (by omega), rd_splice_out (by omega)]
  have k2 : ∀ u, (2 ≤ u ∧ u < 544) ∨ (608 ≤ u ∧ u < 16384) → rd Z u = rd pub u := fun u x => (k1 u (by omega) (by omega)).trans (kp u (by omega))
  obtain ⟨t1, t2, t3⟩ := h.task
  have wl : word Z 1024 = word pub 1024 := bk_word fun u hu => k2 _ (by omega)
  have kl := (keyBytes_bytes c.x.key).2.1 (h.fine.task.2.2.2.2.2.2 _ h.fine.ok.2.2.2)
  refine ⟨h.fine, ⟨sZ, bZ⟩, ⟨by rw [← hZ, e1]; exact rd_wr_same (by rw [size_splice]; omega), by omega, by omega, (k1 1 (by omega) (by omega)).trans ok.1⟩,
    ⟨h.hd.1.keep (by omega) ⟨size_slice (by omega), bZ.slice⟩ fun k x y _ _ _ => by rw [rd_slice_lt (by omega), rd_slice_lt (by omega), k2 _ (by omega)],
      (bk_word fun u hu => k2 _ (by omega)).trans h.hd.2.1, rid.keep (by omega) fun u x y => k1 u (by omega) (by rw [bk_y] at y; omega)⟩,
    ⟨t1.keep (by omega) fun u x y => k2 u (by omega), wl.trans t2, by omega⟩,
    h.key.keep (by omega) fun u x y => k2 u (by rw [List.length_append, kl, length_head] at y; omega),
    fun k hk => (ns k hk).keep (by omega) fun u x y => k1 u (by omega) (by rw [bk_y] at y; omega), fun k hk => ?_,
    Wd.keep (s := 4) w (by omega) fun u x y => k1 u (by omega) (by omega), fun z => by have := ok.2 z; omega⟩
  rw [e2, E2E.upd]
  split
  · next e => rw [e, show 24576 + 64 * (B.round + 1) = 24640 + 64 * B.round by omega]; exact hs
  · exact (h.ths k hk).keep (by omega) fun u x y => by rw [bk_y] at y; exact (k1 u (by omega) (by omega)).trans (kp u (by omega))
theorem nt_none (sa : a.size = 2 ^ 18) (ba : Bnd a 256) : Rep o none (wr a 0 0).toList := by
  refine ⟨by rw [length_toList', size_wr, sa], fun x m => (ba.wr (by decide)).mem m, ?_⟩
  have : (wr a 0 0).toList.getD 0 0 = 0 := getD_toList.trans (rd_wr_same (by omega))
  generalize (wr a 0 0).toList = l at this
  cases l <;> exact this
theorem rep_none {p : Bytes} (h : Rep o none p) : p.toArray.size = 2 ^ 18 ∧ Bnd p.toArray 256 ∧ rd p.toArray 0 = 0 :=
  ⟨h.1, Bnd.toArray (by decide) h.2.1, by have := h.2.2; rw [rd_toArray]; cases p <;> exact this⟩
end Threshold.JPf.Ln
