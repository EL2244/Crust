import Potluck.Tight.Defs
import Potluck.Marked.Entropy
/-! A silent offset gives the same public part at either challenge, and values of `a` that are decoys of each other. -/
namespace Faest.Tight.Twin
open Ctx Quantum.Sim
open Quantum.Marked (grid shape_grid ent_grid)
variable {C : Ctx}

/-- The offset of group `i`, as a stream. -/
def rows (ξ : Offset C) (i : Nat) : C.Stream := .ofNat _ (xorNat 10 fun m => piece C ξ m i <<< (C.P.ell + m * C.P.d 0))

theorem rows_low (ξ : Offset C) (i) {r} (h : r < C.P.ell) : (rows ξ i).getLsbD r = false := by
  rw [rows, BitVec.getLsbD_ofNat, testBit_xorNat, parity_false, Bool.and_false]
  intro m _
  rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]

theorem piece_high (ξ : Offset C) (m i) {t} (h : ¬ t < C.P.d i) : (piece C ξ m i).testBit t = false := by
  rw [piece, testBit_idx, decide_eq_false h, Bool.false_and]

theorem idx_rows (hP : ParamsOK C.P) (ξ : Offset C) {m i} (hm : m < 10) (hi : i < C.P.tau) :
    C.idx (C.ulow (rows ξ) m) i = piece C ξ m i := by
  rw [idx_ulow hP _ _ hi]
  refine Nat.eq_of_testBit_eq fun t => ?_
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases ht : t < C.P.d i
  · have h0 := Params.d_le_d0 C.P i
    have := Nat.mul_le_mul_right (C.P.d 0) (show m ≤ 9 by omega)
    rw [rows, BitVec.getLsbD_ofNat, testBit_xorNat, parity_single hm, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left,
      decide_eq_true ht, decide_eq_true (by unfold Params.lhat; omega), decide_eq_true (by omega)]
    · rfl
    intro n _ hn
    rw [Nat.testBit_shiftLeft]
    rcases Nat.lt_or_gt_of_ne hn with h | h <;> have e := Nat.mul_le_mul_right (C.P.d 0) h <;> rw [Nat.succ_mul] at e
    · rw [piece_high _ _ _ (by omega), Bool.and_false]
    · rw [decide_eq_false (by omega), Bool.false_and]
  · rw [piece_high _ _ _ ht, decide_eq_false ht, Bool.false_and]

/-- Add `o i` to the hidden stream of group `i`. -/
def addAt (R : Nat → Nat → C.Stream) (δ : C.Chal) (o : Nat → C.Stream) (i j : Nat) : C.Stream :=
  R i j ^^^ if j = C.idx δ i then o i else 0

theorem uOf_addAt (R δ o) {i} (hi : i < C.P.tau) : C.uOf (grid (addAt R δ o)) i = C.uOf (grid R) i ^^^ o i := by
  rw [uOf, uOf, bvSum_congr fun j => ent_grid _ hi, bvSum_congr fun j => ent_grid R hi]
  unfold addAt
  rw [bvSum_xor, bvSum_single (idx_lt δ i) fun _ _ h => ite_eq_right h, ite_eq_left rfl]

theorem aff_addAt (hP : ParamsOK C.P) (R δ o) : C.Aff (C.sCols (grid (addAt R δ o))) (C.sCols (grid R)) δ o := by
  intro j hj
  have hi := Params.blk_lt hP hj
  rw [sCols_getD _ hj, sCols_getD _ hj, getLsbD_eq_idx hP]
  generalize j - _ = b
  generalize C.P.blk j = i at hi
  have := bvSum_single (f := fun x => if x = C.idx δ i then (if x.testBit b then o i else 0) else 0)
    (idx_lt δ i) fun _ _ h => ite_eq_right h
  rw [ite_eq_left rfl] at this
  rw [← this, vOf, vOf, ← bvSum_xor]
  refine bvSum_congr fun x hx => ?_
  rw [ent_grid _ hi hx, ent_grid _ hi hx, addAt]
  split <;> simp

/-- The public part, the overwritten point and `a`. -/
abbrev View (C : Ctx) := C.Pub × Cache C.P.M × Vector C.K 7

def View.map (f : Vector C.K 7 → Vector C.K 7) (v : View C) : View C := (v.1, v.2.1, f v.2.2)

variable (H : Fn C.P.M) (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (ch1 : C.Ans) (ivpre iv : BitVec 128) (cl : List (List C.Com))

def viewOf (pre : PreT C) (V : Vector C.K C.P.ell) (labels : List C.Key) (vb : (Nat → BitVec C.P.nmult) → Vector C.K 10) : View C :=
  let hs := pairsV H iv (pre.1.setWidth _) labels
  let cmult := C.cmultOf pre.2.2 (hs.map (·.1)) (hs.map (·.2))
  let vbar := vb (C.gateRow (hs.map (·.1)))
  let ut := C.voleHash (ch1.setWidth _) (C.bitsToField pre.1) pre.2.2
  let vt := C.voleHash (ch1.setWidth _) V vbar
  let ch2 := ch2V H (ch1.setWidth _) ut vt (C.ext pk.x k ^^^ pre.1)
  (⟨ivpre, cl, pre.2.1, cmult, C.ext pk.x k ^^^ pre.1, ut, vt, ch2⟩, [(⟨.H21, C.z1 lbl (C.comV H cl) pre.2.1 cmult ivpre⟩, ch1)],
    C.owfProve pk (C.ext pk.x k) V pre.2.2 vbar ch2)

def view (p : C.Pre) : View C :=
  viewOf H k pk lbl ch1 ivpre iv cl (p.u, p.c, p.ubar) (C.liftRows p.Y) (C.labels p.Y) (C.maskShares p.Y)

theorem hash_same {ch V} {φ v v' : Vector C.K 10} (hs : C.voleHash ch (.replicate _ 0) φ = .replicate _ 0)
    (h : ∀ m (_ : m < 10), v'[m] = v[m] + φ[m]) : C.voleHash ch V v' = C.voleHash ch V v := by
  refine Vector.ext fun j hj => ?_
  rw [C.voleHash_add_smul ch 1 (x := V) (y := .replicate _ 0) (mx := v) (my := φ)
    (fun i _ => by rw [GF.one_mul, Vector.getElem_replicate, GF.add_zero]) (fun i hi => by rw [GF.one_mul, h i hi]),
    hs, GF.one_mul, Vector.getElem_replicate, GF.add_zero]

theorem prove_decoy {s ξ} {v v' : Vector C.K 10} (h : ∀ m (_ : m < 10), v'[m] = v[m] + (phi C s ξ)[m]) (w V u ch2) :
    C.owfProve pk w V u v' ch2 = decoyOf C s ξ (C.owfProve pk w V u v ch2) := by
  refine Vector.ext fun j hj => ?_
  have hm : j < 10 := by omega
  rw [decoyOf, Vector.getElem_ofFn, Fin.getElem_fin, owfProve_getElem, owfProve_getElem]
  by_cases e : j = 6
  · simp only [ite_eq_left e, GF.add_zero]
  · simp only [ite_eq_right e, vec_getD_eq _ j hm, h j hm, GF.add_assoc]

theorem view_twin (hP : ParamsOK C.P) (hT : C.TablesOK) (R uhi) {δ δ' : C.Chal} {ξ}
    (hs : C.voleHash (ch1.setWidth _) (.replicate _ 0) (phi C (δ ^^^ δ') ξ) = .replicate _ 0) :
    view H k pk lbl ch1 ivpre iv cl (C.signerPre (grid (addAt R δ' (rows ξ))) uhi) =
      (view H k pk lbl ch1 ivpre iv cl (C.signerPre (grid (addAt R δ (rows ξ))) uhi)).map (decoyOf C (δ ^^^ δ') ξ) := by
  have A := (aff_addAt hP R δ (rows ξ)).sub (aff_addAt hP R δ' (rows ξ))
  simp only [view, signerPre_eq_preOf hP (shape_grid _), signerPre_Y hP (shape_grid _),
    fun δ => preOf_congr hP (fun i => uOf_addAt R δ (rows ξ) (i := i)) uhi]
  generalize C.sCols (grid (addAt R δ' _)) = Y, C.sCols (grid (addAt R δ _)) = X, δ ^^^ δ' = s at A hs ⊢
  generalize preOf _ uhi = pre
  have e1 : C.liftRows Y = C.liftRows X := by
    refine Vector.ext fun r hr => ?_
    rw [A.liftRows hr, rowMask_const hP fun i _ => rows_low ξ i hr]
    simp [delta_zero, GF.add_zero]
  have e2 : C.labels Y = C.labels X := by
    refine List.ext_getElem (by simp only [labels_length]) fun e h1 h2 => ?_
    have := A.labels_const (u := 0) (fun j _ _ => bv_ext fun b hb => by
      rw [BitVec.getLsbD_setWidth, rows_low _ _ (by have := hP.ell_ge; omega)]; simp) (e := e) (by rwa [labels_length] at h1)
    simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this
  have e3 (g) (m : Nat) (hm : m < 10) : (C.maskShares Y g)[m] = (C.maskShares X g)[m] + (phi C s ξ)[m] := by
    apply GF.ext
    rw [GF.val_add, maskShares_get _ _ hm, maskShares_get _ _ hm, A.treeShare hP hT, matVec_xor,
      concatBlocks_congr hP (g := fun i => pmod (clmul (C.idx s i) (piece C ξ m i)) (C.T.Mi i)) fun i hi => by rw [idx_rows hP ξ hm hi],
      phi, Vector.getElem_ofFn]
    simp only []
    rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_comm (matVec C.T.Wgate _)]
  simp only [e1, e2, viewOf, View.map, hash_same hs (e3 _), prove_decoy pk (e3 _)]

end Faest.Tight.Twin
