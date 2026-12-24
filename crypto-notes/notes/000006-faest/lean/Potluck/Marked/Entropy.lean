import Potluck.Marked.Tree
import Faest.Proof.VoleReg
import Faest.Proof.QS
import Faest.QProof.Ev
/-! The paper's entropy lemma: once all marked keys have uniform expansions, `a` is unpredictable from `pub`. -/
namespace Faest.Quantum.Marked
open Ctx Enum
variable {C : Ctx}

def grid (R : Nat → Nat → C.Stream) : List (List C.Stream) :=
  (List.range C.P.tau).map fun i => (List.range (C.P.N i)).map (R i)

/-- Add `o i` to the first two streams of group `i`. -/
def shifted (R : Nat → Nat → C.Stream) (o : Nat → C.Stream) (i j : Nat) : C.Stream := R i j ^^^ if j < 2 then o i else 0

theorem shape_grid (R : Nat → Nat → C.Stream) : C.Shape (grid R) := shaped_range R

theorem ent_grid (R : Nat → Nat → C.Stream) {i j} (hi : i < C.P.tau) (hj : j < C.P.N i) : C.ent (grid R) i j = R i j := by
  rw [ent, grid, range_map_getD _ _ hi, range_map_getD _ _ hj]

theorem two_le_N (hP : ParamsOK C.P) (i) : 2 ≤ C.P.N i := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (Params.d_pos hP i)

theorem bvSum_first_two {m n : Nat} (h : 2 ≤ n) (f : Nat → BitVec m) : bvSum n (fun j => if j < 2 then f j else 0) = f 0 ^^^ f 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bvSum_add, bvSum_eq_zero (n := k) fun i _ => ite_eq_right (by omega)]
  simp [bvSum_succ]

theorem uOf_shifted (hP : ParamsOK C.P) (R o) {i} (hi : i < C.P.tau) : C.uOf (grid (shifted R o)) i = C.uOf (grid R) i := by
  rw [uOf, uOf, bvSum_congr fun j => ent_grid _ hi, bvSum_congr fun j => ent_grid R hi]
  unfold shifted
  rw [bvSum_xor, bvSum_first_two (two_le_N hP i)]; simp

theorem aff_shifted (hP : ParamsOK C.P) (R o) :
    C.Aff (C.sCols (grid (shifted R o))) (C.sCols (grid R)) (C.concatBlocks fun _ => 1) o := by
  intro j hj
  have hi := Params.blk_lt hP hj
  rw [sCols_getD _ hj, sCols_getD _ hj, getLsbD_concatBlocks, decide_eq_true hj, Bool.true_and]
  generalize j - _ = b
  have := bvSum_first_two (two_le_N hP (C.P.blk j)) fun x => if x.testBit b then o (C.P.blk j) else 0
  simp only [Nat.zero_testBit, Bool.false_eq_true, ite_false] at this
  rw [show ∀ x : C.Stream, 0 ^^^ x = x by simp] at this
  rw [← this, vOf, vOf, ← bvSum_xor]
  refine bvSum_congr fun x hx => ?_
  rw [ent_grid _ hi hx, ent_grid _ hi hx, shifted]
  split <;> simp

/-- The result of `presigFrom` for a fixed hash, in terms of the values that it uses. -/
def outOf (H : Fn C.P.M) (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (ivpre iv : BitVec 128) (coms : List (List C.Com))
    (pre : PreT C) (V : Vector C.K C.P.ell) (labels : List C.Key) (ts : Fin 10 → C.Chal) : C.Pub × Vector C.K 7 :=
  let h (t inp n) : BitVec n := (H ⟨t, inp⟩).setWidth n
  let com := h .H1 (bitsL (coms.map fun l => h .H1 (bitsL l) (2 * C.P.lam))) _
  let hs := labels.zipIdx.map fun le => (h .H5 (C.h5Input iv le.2 le.1) 10, h .H5 (C.h5Input iv le.2 (le.1 ^^^ pre.1.setWidth _)) 10)
  let cmult := C.cmultOf pre.2.2 (hs.map (·.1)) (hs.map (·.2))
  let vbar : Vector C.K 10 := Vector.ofFn fun m => ⟨matVec C.T.Wtree (ts m) ^^^ matVec C.T.Wgate (C.gateRow (hs.map (·.1)) m)⟩
  let ch1 := h .H21 (C.z1 lbl com pre.2.1 cmult ivpre) _
  let ut := C.voleHash ch1 (C.bitsToField pre.1) pre.2.2
  let vt := C.voleHash ch1 V vbar
  let d := C.ext pk.x k ^^^ pre.1
  let ch2 := h .H22 (C.z2 ch1 ut vt d) _
  (⟨ivpre, coms, pre.2.1, cmult, d, ut, vt, ch2⟩, C.owfProve pk (C.ext pk.x k) V pre.2.2 vbar ch2)

theorem ev_presigFrom (hP : ParamsOK C.P) (H k pk lbl ivpre iv coms R uhi g) :
    (C.presigFrom k pk lbl ivpre iv (coms, grid R, uhi)).ev H g =
      g (outOf H k pk lbl ivpre iv coms (preOf (C.uOf (grid R)) uhi) (C.liftRows (C.sCols (grid R)))
        (C.labels (C.sCols (grid R))) fun m => C.treeShare (C.sCols (grid R)) m) := by
  rw [← signerPre_eq_preOf hP (shape_grid R), ← signerPre_Y hP (shape_grid R) uhi]
  simp only [presigFrom, hashComs, Prog.bind_eq, Prog.pure_eq, Prog.ev_bind, ev_hash, Prog.ev_pure]
  generalize C.signerPre _ _ = pre
  rw [Prog.ev_mapList fun l _ f => ev_hash C H .H1 (bitsL l) _ f,
    Prog.ev_mapList (v := fun le : C.Key × Nat => ((H ⟨.H5, C.h5Input iv le.2 le.1⟩).setWidth 10,
      (H ⟨.H5, C.h5Input iv le.2 (le.1 ^^^ pre.u.setWidth _)⟩).setWidth 10)) (by intros; rfl)]
  rfl

theorem count_le {Φ T A : Type} [Enum Φ] [Enum T] [Enum A] (ι : Φ → T × A) (hi : ∀ x y, ι x = ι y → x = y)
    (g : T × A → Rat) (h0 : ∀ x, 0 ≤ g x) {N : Rat} (hN : ∀ t, lsum elems (fun a => g (t, a)) ≤ N) :
    avg (fun x => g (ι x)) ≤ card T * N / card Φ := by
  refine div_le_div_right' Rat.natCast_nonneg ?_
  rw [← lsum_map]
  refine Rat.le_trans (lsum_le_of_subset (l₂ := elems.flatMap fun t => elems.map (t, ·)) (nodup_map_of_inj nodup hi)
    (fun x _ => List.mem_flatMap.2 ⟨x.1, complete _, List.mem_map.2 ⟨x.2, complete _, rfl⟩⟩) fun x _ => h0 x) ?_
  rw [lsum_flatMap]
  exact lsum_le_length_mul fun t _ => by rw [lsum_map]; exact hN t

theorem vbar_inj {pk w V ubar ch1 ch2} {v v' : Vector C.K 10} (e1 : C.voleHash ch1 V v = C.voleHash ch1 V v')
    (e2 : C.owfProve pk w V ubar v ch2 = C.owfProve pk w V ubar v' ch2) : v = v' := by
  refine C.voleHash_mask_inj ch1 V (fun i hi => ?_) e1
  have h7 : i < 7 := by omega
  have : (C.owfProve pk w V ubar v ch2)[i] = (C.owfProve pk w V ubar v' ch2)[i] := by rw [e2]
  rw [owfProve_getElem, owfProve_getElem, ite_eq_right (show i ≠ 6 by omega), ite_eq_right (show i ≠ 6 by omega),
    vec_getD_eq v i (by omega), vec_getD_eq v' i (by omega)] at this
  have c {a x y : C.K} (h : a + x = a + y) : x = y := GF.ext (by simpa using congrArg GF.val h)
  exact c (c this)

theorem count_pub {Φ T A B : Type} [Enum Φ] [Enum T] [Enum A] (vt : Φ → T) (a : Φ → T → A) (P : T → B)
    (hi : ∀ x y t, vt x = vt y → a x t = a y t → x = y) {g : B × A → Rat} (h0 : ∀ x, 0 ≤ g x) {N : Rat}
    (hN : ∀ t, lsum elems (fun a => g (t, a)) ≤ N) : avg (fun x => g (P (vt x), a x (vt x))) ≤ card T * N / card Φ :=
  count_le (fun x => (vt x, a x (vt x))) (fun x y e => hi x y (vt y) (by grind) (by grind))
    (fun x => g (P x.1, x.2)) (fun _ => h0 _) fun t => hN (P t)

theorem count_outOf (hW : C.WtreeInjective) (H k pk lbl ivpre iv coms pre V labels)
    {g : C.Pub × Vector C.K 7 → Rat} (h0 : ∀ x, 0 ≤ g x) {N : Rat} (hN : ∀ t, lsum elems (fun a => g (t, a)) ≤ N) :
    avg (fun ts => g (outOf H k pk lbl ivpre iv coms pre V labels ts)) ≤ card (Vector C.K 4) * N / card (Fin 10 → C.Chal) := by
  simp only [outOf]
  generalize labels.zipIdx.map _ = hs
  generalize C.cmultOf _ _ _ = cmult
  generalize (H ⟨.H21, _⟩).setWidth _ = ch1
  generalize C.voleHash ch1 (C.bitsToField pre.1) pre.2.2 = ut
  generalize C.ext pk.x k ^^^ pre.1 = d
  generalize C.gateRow _ = row
  obtain ⟨vb, hvb⟩ : ∃ vb : (Fin 10 → C.Chal) → Vector C.K 10, ∀ ts,
    (Vector.ofFn fun m : Fin 10 => (⟨matVec C.T.Wtree (ts m) ^^^ matVec C.T.Wgate (row m)⟩ : C.K)) = vb ts := ⟨_, fun _ => rfl⟩
  simp only [hvb]
  refine count_pub (fun ts => C.voleHash ch1 V (vb ts))
    (fun ts vt => C.owfProve pk (C.ext pk.x k) V pre.2.2 (vb ts) ((H ⟨.H22, C.z2 ch1 ut vt d⟩).setWidth _))
    (fun vt => (⟨ivpre, coms, pre.2.1, cmult, d, ut, vt, (H ⟨.H22, C.z2 ch1 ut vt d⟩).setWidth _⟩ : C.Pub))
    (fun x y t e1 e2 => funext fun m => hW _ _ ?_) h0 hN
  have : (vb x)[m.val] = (vb y)[m.val] := by rw [vbar_inj e1 e2]
  simpa only [← hvb, Vector.getElem_ofFn, GF.mk.injEq, BitVec.xor_left_inj] using this

/-- Streams that are zero on the witness rows and hold `φ` in the mask rows. -/
def maskRows (φ : Fin 10 → C.Chal) (i : Nat) : C.Stream := bvOfFn _ fun r =>
  decide (C.P.ell ≤ r) && (C.idx (φ (Fin.ofNat 10 ((r - C.P.ell) / C.P.d 0))) i).testBit ((r - C.P.ell) % C.P.d 0)

theorem maskRows_low (φ : Fin 10 → C.Chal) (i) {r} (h : r < C.P.ell) : (maskRows φ i).getLsbD r = false := by
  rw [maskRows, getLsbD_bvOfFn]; simp [Nat.not_le.2 h]

theorem idx_maskRows (hP : ParamsOK C.P) (φ : Fin 10 → C.Chal) (m : Fin 10) {i} (hi : i < C.P.tau) :
    C.idx (C.ulow (maskRows φ) m) i = C.idx (φ m) i := by
  rw [idx_ulow hP _ _ hi]
  refine Nat.eq_of_testBit_eq fun t => ?_
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases ht : t < C.P.d i
  · have h0 := Nat.lt_of_lt_of_le ht (Params.d_le_d0 C.P i)
    have := Nat.mul_le_mul_right (C.P.d 0) (show m.val ≤ 9 by omega)
    rw [maskRows, getLsbD_bvOfFn, show C.P.ell + m * C.P.d 0 + t - C.P.ell = m * C.P.d 0 + t by omega,
      (div_mod_block h0).1, (div_mod_block h0).2, decide_eq_true ht, decide_eq_true (by unfold Params.lhat; omega),
      decide_eq_true (by omega)]
    simp
  · simp [testBit_idx, ht]

theorem count_shifted (hP : ParamsOK C.P) (hT : C.TablesOK) (hW : C.WtreeInjective) (H k pk lbl ivpre iv coms R uhi)
    {g : C.Pub × Vector C.K 7 → Rat} (h0 : ∀ x, 0 ≤ g x) {N : Rat} (hN : ∀ t, lsum elems (fun a => g (t, a)) ≤ N) :
    avg (fun φ => (C.presigFrom k pk lbl ivpre iv (coms, grid (shifted R (maskRows φ)), uhi)).ev H g) ≤
      card (Vector C.K 4) * N / card (Fin 10 → C.Chal) := by
  have A (φ) := aff_shifted hP R (maskRows φ)
  have e1 (φ) : preOf (C.uOf (grid (shifted R (maskRows φ)))) uhi = preOf (C.uOf (grid R)) uhi :=
    preOf_congr hP (fun i hi => uOf_shifted hP R _ hi) uhi
  have e2 (φ) : C.liftRows (C.sCols (grid (shifted R (maskRows φ)))) = C.liftRows (C.sCols (grid R)) := by
    refine Vector.ext fun r hr => ?_
    rw [(A φ).liftRows hr, rowMask_const hP fun i _ => maskRows_low φ i hr]
    simp [delta_zero, GF.add_zero]
  have e3 (φ) : C.labels (C.sCols (grid (shifted R (maskRows φ)))) = C.labels (C.sCols (grid R)) := by
    refine List.ext_getElem (by simp only [labels_length]) fun e h1 h2 => ?_
    have := (A φ).labels_const (u := 0) (fun j _ _ => bv_ext fun b hb => by
      rw [BitVec.getLsbD_setWidth, maskRows_low _ _ (by have := hP.ell_ge; omega)]; simp) (e := e) (by rwa [labels_length] at h1)
    simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this
  have e4 (φ) (m : Fin 10) : C.treeShare (C.sCols (grid (shifted R (maskRows φ)))) m = C.treeShare (C.sCols (grid R)) m ^^^ φ m := by
    rw [Aff.treeShare hP hT (A φ)]
    congr 1
    refine (concatBlocks_congr hP fun i hi => ?_).trans (concatBlocks_idx hP (φ m))
    rw [idx_maskRows hP _ _ hi, idx_concatBlocks_of_lt hP hi (two_le_N hP i), one_clmul,
      pmod_of_lt (Mi_ne hT hi) (by rw [log2_Mi hT hi]; exact idx_lt _ _)]
  simp only [ev_presigFrom hP, e1, e2, e3, e4]
  rw [Reg.funMap (fun m : Fin 10 => Reg.xor_left (C.treeShare (C.sCols (grid R)) m))
    fun ts => g (outOf H k pk lbl ivpre iv coms _ _ _ ts)]
  exact count_outOf hW _ _ _ _ _ _ _ _ _ _ h0 hN

open Classical in
noncomputable def shiftAt (o : Nat → C.Stream) (q : Nat) (x : C.KeyOut) : C.KeyOut :=
  (x.1, x.2.1, x.2.2 ^^^ if ∃ i, i < C.P.tau ∧ ∃ j, j < 2 ∧ C.P.streamPlace i j = q then o (C.P.placeGroup q) else 0)

theorem shiftAt_other {o : Nat → C.Stream} {q} (h : ∀ i, i < C.P.tau → ∀ j, j < 2 → C.P.streamPlace i j ≠ q) (x) :
    shiftAt o q x = x := by
  rw [shiftAt, ite_eq_right fun ⟨i, hi, j, hj, e⟩ => h i hi j hj e]; simp

theorem leafData_shiftAt (hP : ParamsOK C.P) (o) (out : Nat → C.KeyOut) : C.leafData (fun q => shiftAt o q (out q)) =
    ((C.leafData out).1, grid (shifted (fun i j => (out (C.P.streamPlace i j)).2.2) o), (C.leafData out).2.2) := by
  refine Prod.ext rfl (Prod.ext (range_map_congr fun i hi => range_map_congr fun j hj => ?_) ?_)
  · simp only [shiftAt, shifted]
    congr 1
    by_cases h : j < 2
    · rw [ite_eq_left ⟨i, hi, j, h, rfl⟩, ite_eq_left h, Params.streamPlace]
      split <;> simp only [group_pos hP hi hj]
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨i', hi', j', hj', e⟩
      have := Params.pos_inj hP hi' (Nat.lt_of_lt_of_le hj' (two_le_N hP i')) hi hj
        (by unfold Params.streamPlace at e; split at e <;> omega)
      omega
  · simp only [leafData]
    rw [shiftAt_other fun i _ j _ => by
      have := Params.pos_ge C.P i j; have := L_big hP; unfold Params.streamPlace; split <;> omega]

theorem entropy_card (hP : ParamsOK C.P) (hM : OK C.P) {N : Rat} (h : 0 ≤ N) :
    card (Vector C.K 4) * N / card (Fin 10 → C.Chal) ≤ N / 2 ^ (5 * C.P.lam) := by
  obtain ⟨e, he⟩ : ∃ e, C.P.nD * 10 = C.P.lam * 4 + 5 * C.P.lam + e :=
    Nat.exists_eq_add_of_le (by have := hM.grind; have := Params.nD_add_w hP; omega)
  rw [card_vector, card_fun, card_gf, card_bitVec, card_fin, ← Nat.pow_mul, ← Nat.pow_mul, he, Nat.pow_add, Nat.pow_add]
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  have p (n : Nat) : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  have h1 : (1 : Rat) ≤ 2 ^ e := by exact_mod_cast Nat.one_le_two_pow
  have a := p (C.P.lam * 4); have b := p (5 * C.P.lam)
  generalize (2 : Rat) ^ (C.P.lam * 4) = x, (2 : Rat) ^ (5 * C.P.lam) = y, (2 : Rat) ^ e = z at *
  have h2 := div_le_div_right' (c := z) (by grind) (Rat.mul_le_mul_of_nonneg_left h1 h)
  rw [show x * N / (x * y * z) = N * 1 / z / y by grind]
  exact div_le_div_right' (by grind) (by rwa [Rat.mul_div_cancel (b := z) (by grind)] at h2)

theorem hyb_entropy (hP : ParamsOK C.P) (hM : OK C.P) (hT : C.TablesOK) (hW : C.WtreeInjective) (H k pk lbl ivpre iv uh)
    {g : C.Pub × Vector C.K 7 → Rat} (h0 : ∀ x, 0 ≤ g x) {N : Rat} (hN : ∀ t, lsum elems (fun a => g (t, a)) ≤ N) :
    hyb iv uh C.P.marked (fun x => (C.presigFrom k pk lbl ivpre iv x).ev H g) ≤ N / 2 ^ (5 * C.P.lam) := by
  refine avg_le fun r => Rat.le_trans ?_ (entropy_card hP hM (Rat.le_trans (lsum_nonneg fun _ _ => h0 _)
    (hN ⟨0, [], .replicate _ 0, .replicate _ 0, 0, .replicate _ 0, .replicate _ 0, 0⟩)))
  have h (φ : Fin 10 → C.Chal) := (avgF_map (shiftAt (maskRows φ)) (fun q o => by simp only [shiftAt, bv_xor_cancel_right])
    (fun q o hq => shiftAt_other (fun i hi j hj => by
      have := Params.pos_lt hP hi (Nat.lt_of_lt_of_le hj (two_le_N hP i)); unfold Params.streamPlace; split <;> omega) o)
    fun f => (C.presigFrom k pk lbl ivpre iv (C.leafData (C.outAt iv uh r C.P.marked f))).ev H g).symm
  rw [← avg_const (α := Fin 10 → C.Chal) (avgF _), avg_congr h]
  simp only [fun o => outAt_map (iv := iv) (uh := uh) (r := r) (R := C.P.marked) (shiftAt o)
    (fun q x hq => shiftAt_other (C := C) (q := q) (fun i hi j hj e => hq (e ▸ hM.stream i hi j hj)) x) (fun _ _ _ _ => rfl), leafData_shiftAt hP]
  unfold avgF
  rw [avg_comm]
  exact avg_le fun f => count_shifted hP hT hW _ _ _ _ _ _ _ _ _ h0 hN

end Faest.Quantum.Marked
