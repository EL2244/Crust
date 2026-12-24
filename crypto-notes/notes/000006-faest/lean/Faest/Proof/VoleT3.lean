import Faest.Proof.VoleTables
/-! (T3): the VOLE relations between signer and verifier, and the affine structure in `δ`. -/
namespace Faest
namespace Ctx
variable {C : Ctx}

theorem labels_length (Y : C.Cols) : (C.labels Y).length = C.P.nmult := by simp [labels]

theorem labels_getD (Y : C.Cols) {e : Nat} (he : e < C.P.nmult) :
    (C.labels Y).getD e 0 = matVec (Y.map (·.setWidth C.P.lam)) (C.T.G.getD e 0) := by
  simp [labels, List.getD_eq_getElem?_getD, he, vec_getD_eq _ _ he]

theorem getLsbD_row (Y : C.Cols) (r : Nat) {j : Nat} (hj : j < C.P.nD) :
    (C.row Y r).getLsbD j = (Y.getD j 0).getLsbD r := by
  unfold row; rw [getLsbD_bvOfFn]; simp [hj]

theorem getLsbD_gateRow (h : List (BitVec 10)) (m : Nat) {e : Nat} (he : e < C.P.nmult) :
    (C.gateRow h m).getLsbD e = (h.getD e 0).getLsbD m := by
  unfold gateRow; rw [getLsbD_bvOfFn]; simp [he, List.getD_eq_getElem?_getD]

theorem liftRows_get (Y : C.Cols) {r : Nat} (hr : r < C.P.ell) :
    (C.liftRows Y)[r] = C.delta (C.row Y r) := by simp [liftRows, delta]

theorem maskShares_get (Y : C.Cols) (g : Nat → BitVec C.P.nmult) {m : Nat} (hm : m < 10) :
    (C.maskShares Y g)[m] =
      ⟨matVec C.T.Wtree (C.treeShare Y m) ^^^ matVec C.T.Wgate (g m)⟩ := by simp [maskShares]

theorem cmultOf_get (ubar : Vector C.K 10) (h0 h1 : List (BitVec 10)) {m : Nat} (hm : m < 10) :
    (C.cmultOf ubar h0 h1)[m] = C.gateRow h0 m ^^^ C.gateRow h1 m ^^^ C.fvec ubar[m] := by
  simp [cmultOf, fvec]

/-- The bits of `δ` in the blocks whose offset has bit `r`. -/
def rowMask (δ : C.Chal) (o : Nat → C.Stream) (r : Nat) : C.Chal :=
  bvOfFn _ fun j => δ.getLsbD j && (o (C.P.blk j)).getLsbD r

section aff
variable {Y X : C.Cols} {δ : C.Chal} {o : Nat → C.Stream}

theorem Aff.row (h : C.Aff Y X δ o) (r : Nat) : C.row Y r = C.row X r ^^^ rowMask δ o r := by
  apply bv_ext; intro j hj
  rw [BitVec.getLsbD_xor, getLsbD_row _ _ hj, getLsbD_row _ _ hj, h j hj, rowMask, getLsbD_bvOfFn]
  cases δ.getLsbD j <;> simp [hj]

theorem Aff.liftRows (h : C.Aff Y X δ o) {r : Nat} (hr : r < C.P.ell) :
    (C.liftRows Y)[r] = (C.liftRows X)[r] + C.delta (rowMask δ o r) := by
  rw [liftRows_get _ hr, liftRows_get _ hr, h.row, delta_xor]

/-- If the offsets of all blocks that `δ` touches have the prefix `u`. -/
theorem Aff.labels_const (h : C.Aff Y X δ o) {u : C.Key}
    (hu : ∀ j, j < C.P.nD → δ.getLsbD j = true → (o (C.P.blk j)).setWidth C.P.lam = u)
    {e : Nat} (he : e < C.P.nmult) :
    (C.labels Y).getD e 0 = (C.labels X).getD e 0 ^^^ if (C.gamma δ).getLsbD e then u else 0 := by
  rw [labels_getD _ he, labels_getD _ he, getLsbD_gamma _ he]
  apply matVec_add_rankOne; intro j hj
  rw [getD_map_setWidth, getD_map_setWidth, h j hj, setWidth_xor', setWidth_ite]
  cases hd : δ.getLsbD j
  · rfl
  · simp only [ite_true]; rw [hu j hj hd]

theorem Aff.sub {Y' : C.Cols} {δ' : C.Chal} (h : C.Aff Y X δ o) (h' : C.Aff Y' X δ' o) :
    C.Aff Y' Y (δ ^^^ δ') o := by
  intro j hj
  rw [h j hj, h' j hj, BitVec.getLsbD_xor]
  cases δ.getLsbD j <;> cases δ'.getLsbD j <;> simp [BitVec.xor_assoc]

variable (hP : ParamsOK C.P)
include hP

theorem idx_rowMask (δ : C.Chal) (o : Nat → C.Stream) (r : Nat) {i : Nat} (hi : i < C.P.tau) :
    C.idx (rowMask δ o r) i = if (o i).getLsbD r then C.idx δ i else 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_idx, rowMask, getLsbD_bvOfFn]
  by_cases ht : t < C.P.d i
  · rw [Params.blk_lo_add hP ht]
    cases (o i).getLsbD r <;> simp [ht, testBit_idx, Params.lo_add_lt hP hi ht]
  · cases (o i).getLsbD r <;> simp [ht, testBit_idx]

theorem rowMask_const {r : Nat} {b : Bool} (hb : ∀ i, i < C.P.tau → (o i).getLsbD r = b) :
    rowMask δ o r = if b then δ else 0 := by
  apply bv_ext; intro j hj
  rw [rowMask, getLsbD_bvOfFn, hb _ (Params.blk_lt hP hj)]
  cases b <;> simp [hj]

theorem treeShare_eq (Y : C.Cols) (m : Nat) : C.treeShare Y m = C.concatBlocks fun i =>
    pmod (xorNat (C.P.d i) fun t => C.idx (C.row Y (C.P.ell + m * C.P.d 0 + t)) i <<< t)
      (C.T.Mi i) := by
  unfold treeShare
  exact concatBlocks_congr hP fun i hi => by simp [List.getD_eq_getElem?_getD, hi]

theorem idx_ulow (o : Nat → C.Stream) (m : Nat) {i : Nat} (hi : i < C.P.tau) :
    C.idx (C.ulow o m) i = ((o i).extractLsb' (C.P.ell + m * C.P.d 0) (C.P.d i)).toNat :=
  idx_concatBlocks_of_lt hP hi (BitVec.isLt _)

variable (hT : C.TablesOK)
include hT

theorem Aff.treeShare (h : C.Aff Y X δ o) (m : Nat) :
    C.treeShare Y m = C.treeShare X m ^^^ C.concatBlocks fun i =>
      pmod (clmul (C.idx δ i) (C.idx (C.ulow o m) i)) (C.T.Mi i) := by
  rw [treeShare_eq hP, treeShare_eq hP, ← concatBlocks_xor]
  refine concatBlocks_congr hP fun i hi => ?_
  rw [← pmod_xor (Mi_ne hT hi), clmul_eq_xorNat _ (idx_lt (C.ulow o m) i), ← xorNat_xor]
  congr 1
  refine xorNat_congr fun t ht => ?_
  rw [h.row, idx_xor, Nat.shiftLeft_xor_distrib, idx_rowMask hP _ _ _ hi, idx_ulow hP _ _ hi,
    ← BitVec.getLsbD, BitVec.getLsbD_extractLsb']
  simp [ht]

/-- Mask shares under an affine change of columns. -/
theorem Aff.maskShares (h : C.Aff Y X δ o) (g g' : Nat → BitVec C.P.nmult) {m : Nat} (hm : m < 10)
    (b : BitVec C.P.w) (hg : g' m = g m ^^^ (C.gamma δ &&& C.fvec (C.Phi (C.ulow o m) b))) :
    (C.maskShares Y g')[m] = (C.maskShares X g)[m] + C.Phi (C.ulow o m) b * C.delta δ := by
  apply GF.ext
  rw [GF.val_add, maskShares_get _ _ hm, maskShares_get _ _ hm, Phi_mul_delta hP hT,
    h.treeShare hP hT, hg, matVec_xor, matVec_xor]
  simp only []
  ac_rfl

end aff

section T3
variable (hP : ParamsOK C.P) {R : List (List C.Stream)} (hR : C.Shape R)
  (uhi : BitVec (10 * C.P.w)) (δ : C.Chal)
include hP hR

theorem T3_aff : C.Aff (C.verifierCols δ (C.signerPre R uhi).c R) (C.signerPre R uhi).Y δ
    (C.off R (C.signerPre R uhi).c) := by
  rw [signerPre_Y hP hR]; exact verifierCols_aff hP δ _ hR.1

theorem T3_labels {e : Nat} (he : e < C.P.nmult) :
    (C.labels (C.verifierCols δ (C.signerPre R uhi).c R)).getD e 0 =
      (C.labels (C.signerPre R uhi).Y).getD e 0 ^^^
        if (C.gamma δ).getLsbD e then (C.signerPre R uhi).u.setWidth C.P.lam else 0 :=
  (T3_aff hP hR uhi δ).labels_const (fun j hj _ => bv_ext fun r hr => by
    have := hP.ell_ge
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      off_signerPre hP hR uhi (Params.blk_lt hP hj) (by omega)]) he

/-- The verifier's labels are the list `known` of `treeBody`. -/
theorem T3_labels' :
    C.labels (C.verifierCols δ (C.signerPre R uhi).c R) =
      (C.labels (C.signerPre R uhi).Y).zipIdx.map fun (l, e) =>
        if (C.gamma δ).getLsbD e then l ^^^ (C.signerPre R uhi).u.setWidth _ else l := by
  apply List.ext_getElem (by simp [labels_length])
  intro e h1 h2
  have he : e < C.P.nmult := by rwa [labels_length] at h1
  have := T3_labels hP hR uhi δ he
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem (by rwa [labels_length])] at this
  simp only [Option.getD_some] at this
  simp only [this, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  split <;> simp

theorem T3_rows :
    C.liftRows (C.verifierCols δ (C.signerPre R uhi).c R) = Vector.ofFn fun j =>
      (C.liftRows (C.signerPre R uhi).Y)[j] +
        GF.ofBool ((C.signerPre R uhi).u.getLsbD j) * C.delta δ := by
  apply Vector.ext; intro r hr
  rw [(T3_aff hP hR uhi δ).liftRows hr,
    rowMask_const hP fun i hi => off_signerPre hP hR uhi hi hr, Vector.getElem_ofFn, GF.ofBool_mul]
  split
  · rfl
  · exact congrArg _ delta_zero

theorem T3_masks (hT : C.TablesOK) (h0 h1 h : List (BitVec 10))
    (hh : ∀ e, e < C.P.nmult →
      h.getD e 0 = if (C.gamma δ).getLsbD e then h1.getD e 0 else h0.getD e 0) :
    C.verifierMasks δ (C.cmultOf (C.signerPre R uhi).ubar h0 h1)
        (C.verifierCols δ (C.signerPre R uhi).c R) h =
      Vector.ofFn fun m => (C.maskShares (C.signerPre R uhi).Y (C.gateRow h0))[m] +
        (C.signerPre R uhi).ubar[m] * C.delta δ := by
  apply Vector.ext; intro m hm
  have hu : (C.signerPre R uhi).ubar[m] = C.Phi (C.ulow (C.off R (C.signerPre R uhi).c) m)
      (uhi.extractLsb' (m * C.P.w) C.P.w) := by
    rw [ulow_off]; simp only [signerPre_ubar hP hR, Vector.getElem_ofFn]
  rw [Vector.getElem_ofFn, Fin.getElem_fin, Fin.getElem_fin, hu]
  refine (T3_aff hP hR uhi δ).maskShares hP hT _ _ hm _ ?_
  rw [vec_getD_eq _ _ hm, cmultOf_get _ _ _ hm, hu]
  apply bv_ext; intro e he
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_gateRow _ _ he, hh e he]
  generalize (C.fvec _).getLsbD e = z
  cases (C.gamma δ).getLsbD e
  · simp only [Bool.false_eq_true, ite_false, Bool.false_and]
  · simp only [ite_true, Bool.true_and]
    generalize (h0.getD e 0).getLsbD m = x
    generalize (h1.getD e 0).getLsbD m = y
    cases x <;> cases y <;> cases z <;> rfl

end T3

section extraction
variable (hP : ParamsOK C.P) (hT : C.TablesOK) {R : List (List C.Stream)} (hR : R.length = C.P.tau)
  (c : Vector (BitVec C.P.ell) (C.P.tau - 1))
include hP hR

theorem verifierCols_sub (δ δ' : C.Chal) :
    C.Aff (C.verifierCols δ' c R) (C.verifierCols δ c R) (δ ^^^ δ') (C.off R c) :=
  (verifierCols_aff hP δ c hR).sub (verifierCols_aff hP δ' c hR)

/-- Within a class (challenges that agree on the blocks whose offset prefix is not `o`), the labels
move by `γ_e · o`. -/
theorem labels_class {δ δ' : C.Chal} {o : C.Key}
    (h : ∀ i, i < C.P.tau → (C.off R c i).setWidth C.P.lam ≠ o → C.idx δ i = C.idx δ' i)
    {e : Nat} (he : e < C.P.nmult) :
    (C.labels (C.verifierCols δ' c R)).getD e 0 = (C.labels (C.verifierCols δ c R)).getD e 0 ^^^
      if (C.gamma (δ ^^^ δ')).getLsbD e then o else 0 :=
  (verifierCols_sub hP hR c δ δ').labels_const (fun j hj hd => by
    apply Classical.byContradiction; intro hne
    rw [getLsbD_eq_idx hP, idx_xor, h _ (Params.blk_lt hP hj) hne] at hd
    simp at hd) he

include hT in
/-- The row argument of Claim 1 in the paper's proof of `thm:tight`:
two challenges on a line whose slope on rows `[0,λ)` is the bit
string `o` agree on every block whose offset prefix is not `o`. -/
theorem claim1_blocks {δ δ' : C.Chal} {o : C.Key}
    (h : ∀ p (hp : p < C.P.ell), p < C.P.lam →
      (C.liftRows (C.verifierCols δ' c R))[p] = (C.liftRows (C.verifierCols δ c R))[p] +
        GF.ofBool (o.getLsbD p) * (C.delta δ + C.delta δ'))
    {i : Nat} (hi : i < C.P.tau) (hne : (C.off R c i).setWidth C.P.lam ≠ o) :
    C.idx δ i = C.idx δ' i := by
  have hl := hP.ell_ge
  apply Classical.byContradiction; intro hd
  apply hne
  apply bv_ext; intro p hp
  have h1 := h p (by omega) hp
  rw [(verifierCols_sub hP hR c δ δ').liftRows (by omega), ← delta_xor, GF.ofBool_mul] at h1
  have h2 : C.delta (rowMask (δ ^^^ δ') (C.off R c) p) =
      C.delta (if o.getLsbD p then δ ^^^ δ' else 0#_) := by
    have := congrArg (fun x => (C.liftRows (C.verifierCols δ c R))[p] + x) h1
    simp only [← GF.add_assoc, GF.add_self, GF.zero_add] at this
    rw [this]; split
    · rfl
    · exact delta_zero.symm
  have h3 := congrArg (C.idx · i) (delta_inj hP hT h2)
  simp only [idx_rowMask hP _ _ _ hi] at h3
  have h4 : C.idx (δ ^^^ δ') i ≠ 0 := by rw [idx_xor]; exact fun e => hd (xor_eq_zero_iff.1 e)
  rw [BitVec.getLsbD_setWidth]
  clear h1 h2 h
  cases h5 : (C.off R c i).getLsbD p <;> cases h6 : o.getLsbD p <;>
    simp only [h5, h6, ite_true, Bool.false_eq_true, ite_false, idx_zero'] at h3
  · simp
  · exact absurd h3.symm h4
  · exact absurd h3 h4
  · simp [hp]

end extraction

end Ctx
end Faest
