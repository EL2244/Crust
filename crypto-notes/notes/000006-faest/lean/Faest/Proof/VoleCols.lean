import Faest.Proof.VoleConvert
import Faest.Proof.Params
/-! The VOLE columns of signer and verifier in closed form. -/
namespace Faest
namespace Ctx
variable (C : Ctx)

def Shape (R : List (List C.Stream)) : Prop :=
  R.length = C.P.tau ∧ ∀ i, i < C.P.tau → (R.getD i []).length = C.P.N i

def ent (R : List (List C.Stream)) (i j : Nat) : C.Stream := (R.getD i []).getD j 0
def uOf (R : List (List C.Stream)) (i : Nat) : C.Stream := bvSum (C.P.N i) (C.ent R i)
def vOf (R : List (List C.Stream)) (i b : Nat) : C.Stream :=
  bvSum (C.P.N i) fun j => if j.testBit b then C.ent R i j else 0
/-- The signer's matrix `Y^S`. -/
def sCols (R : List (List C.Stream)) : C.Cols :=
  Vector.ofFn fun j => C.vOf R (C.P.blk j) (j - C.P.lo (C.P.blk j))
/-- `c_i ‖ 0`, with `c₀ = 0`. -/
def cext (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) (i : Nat) : C.Stream :=
  if i = 0 then 0 else (c.getD (i - 1) 0).setWidth _
/-- The offset of block `i`: `u_i ⊕ (c_i ‖ 0)`. -/
def off (R : List (List C.Stream)) (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) (i : Nat) : C.Stream :=
  C.uOf R i ^^^ C.cext c i
/-- Replace the hidden entries (the `R` of `treeBody`). -/
def setHid (R : List (List C.Stream)) (δ : C.Chal) (hid : Vector C.Stream C.P.tau) :
    List (List C.Stream) :=
  R.zipIdx.map fun (l, i) => l.set (C.idx δ i) (hid.getD i 0)
/-- `Y` is `X` plus `δ_j · o_{blk j}` in column `j`. -/
def Aff (Y X : C.Cols) (δ : C.Chal) (o : Nat → C.Stream) : Prop :=
  ∀ j, j < C.P.nD → Y.getD j 0 = X.getD j 0 ^^^ if δ.getLsbD j then o (C.P.blk j) else 0

def ulow (us : Nat → C.Stream) (m : Nat) : C.Chal :=
  C.concatBlocks fun i => ((us i).extractLsb' (C.P.ell + m * C.P.d 0) (C.P.d i)).toNat
def Phi (a : C.Chal) (b : BitVec C.P.w) : C.K :=
  ⟨matVec C.T.Wcrt a ^^^ BitVec.ofNat _ (clmul C.T.Mtree b.toNat)⟩
def fvec (u : C.K) : BitVec C.P.nmult := bvOfFn _ fun e => dot (C.T.F.getD e 0) u.val

variable {C}

theorem getD_zipIdx_map {α β : Type} (l : List α) (f : α × Nat → β) (i : Nat) (h : i < l.length)
    (a : α) (b : β) : (l.zipIdx.map f).getD i b = f (l.getD i a, i) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem cols_ext {X Y : C.Cols} (h : ∀ j, j < C.P.nD → X.getD j 0 = Y.getD j 0) : X = Y := by
  apply Vector.ext; intro j hj
  rw [← vec_getD_eq X j hj 0, ← vec_getD_eq Y j hj 0, h j hj]

theorem toCols_getD (l : List C.Stream) {j : Nat} (h : j < C.P.nD) :
    (C.toCols l).getD j 0 = l.getD j 0 := by
  unfold toCols; rw [getD_ofFn _ j h]; simp [List.getD_eq_getElem?_getD]

theorem sCols_getD (R : List (List C.Stream)) {j : Nat} (h : j < C.P.nD) :
    (C.sCols R).getD j 0 = C.vOf R (C.P.blk j) (j - C.P.lo (C.P.blk j)) := by
  unfold sCols; rw [getD_ofFn _ j h]

variable (hP : ParamsOK C.P)
include hP

theorem flatten_blocks (ll : List (List C.Stream)) (hl : ll.length = C.P.tau)
    (hd : ∀ i, i < C.P.tau → (ll.getD i []).length = C.P.d i) {j : Nat} (hj : j < C.P.nD) :
    ll.flatten.getD j 0 = (ll.getD (C.P.blk j) []).getD (j - C.P.lo (C.P.blk j)) 0 := by
  have hb := Params.blk_lt hP hj
  have := getD_flatten 0 ll C.P.lo (Params.lo_zero _)
    (fun i hi => by rw [Params.lo_succ hP, hd i (hl ▸ hi)]) (C.P.blk j) (j - C.P.lo (C.P.blk j))
    (hl ▸ hb) (by rw [hd _ hb]; exact Params.sub_lo_blk_lt hP j)
  rw [← this]; congr 1; have := Params.lo_blk_le hP j; omega

/-- Equation (1) with the corrections: holds for any value of the hidden entries. -/
theorem verifierCols_aff (δ : C.Chal) (c : Vector (BitVec C.P.ell) (C.P.tau - 1))
    {R : List (List C.Stream)} (hR : R.length = C.P.tau) :
    C.Aff (C.verifierCols δ c R) (C.sCols R) δ (C.off R c) := by
  intro j hj
  have hb := Params.blk_lt hP hj
  have hd := Params.sub_lo_blk_lt hP j
  unfold verifierCols
  rw [toCols_getD _ hj, flatten_blocks hP _ (by simpa using hR) _ hj,
    getD_zipIdx_map _ _ _ (hR ▸ hb) [], sCols_getD _ hj]
  · simp only []
    rw [getD_zipIdx_map _ _ _ (by rw [convert_snd_length]; exact hd) 0]
    simp only []
    have e := convert_verifier (C.P.d (C.P.blk j)) (C.idx δ (C.P.blk j)) (idx_lt δ _)
      (C.ent R (C.P.blk j)) _ hd
    have ea : ∀ k, (R.getD (C.P.blk j) []).toArray.getD k 0 = C.ent R (C.P.blk j) k := fun k => by
      simp [ent, List.getD_eq_getElem?_getD]
    simp only [ea, Params.N]
    rw [e, ← getLsbD_eq_idx hP δ j]
    unfold off cext uOf vOf Params.N
    cases δ.getLsbD j
    · simp
    · by_cases h0 : C.P.blk j = 0
      · simp [h0]
      · simp [h0, BitVec.xor_assoc, show 1 ≤ C.P.blk j by omega]
  · intro i hi
    rw [getD_zipIdx_map _ _ _ (hR ▸ hi) []]
    simp [convert_snd_length]

omit hP in
/-- The verifier's columns do not depend on the hidden entries. -/
theorem verifierCols_congr (δ : C.Chal) (c : Vector (BitVec C.P.ell) (C.P.tau - 1))
    {R R' : List (List C.Stream)} (hl : R.length = R'.length)
    (h : ∀ i j, i < R.length → j < C.P.N i → j ≠ C.idx δ i → C.ent R i j = C.ent R' i j) :
    C.verifierCols δ c R = C.verifierCols δ c R' := by
  unfold verifierCols
  congr 2
  apply List.ext_getElem (by simpa using hl)
  intro i h1 h2
  have h1' : i < R.length := by simpa using h1
  have h2' : i < R'.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  have := convert_verifier_congr (C.P.d i) (C.idx δ i) (idx_lt δ i) (C.ent R i) (C.ent R' i)
    (fun j hj hne => h i j h1' hj hne)
  have ea : ∀ k, R[i].toArray.getD k 0 = C.ent R i k := fun k => by
    simp [ent, List.getD_eq_getElem?_getD, h1']
  have eb : ∀ k, R'[i].toArray.getD k 0 = C.ent R' i k := fun k => by
    simp [ent, List.getD_eq_getElem?_getD, h2']
  simp only [ea, eb, Params.N]
  rw [this]

omit hP in
theorem setHid_length (R : List (List C.Stream)) (δ : C.Chal) (hid : Vector C.Stream C.P.tau) :
    (C.setHid R δ hid).length = R.length := by simp [setHid]

omit hP in
theorem setHid_getD (R : List (List C.Stream)) (δ : C.Chal) (hid : Vector C.Stream C.P.tau) {i : Nat}
    (hi : i < R.length) :
    (C.setHid R δ hid).getD i [] = (R.getD i []).set (C.idx δ i) (hid.getD i 0) := by
  unfold setHid; rw [getD_zipIdx_map _ _ _ hi []]

omit hP in
theorem Shape.setHid {R : List (List C.Stream)} (h : C.Shape R) (δ : C.Chal)
    (hid : Vector C.Stream C.P.tau) : C.Shape (C.setHid R δ hid) :=
  ⟨by rw [setHid_length, h.1], fun i hi => by
    rw [setHid_getD _ _ _ (h.1 ▸ hi), List.length_set, h.2 i hi]⟩

omit hP in
theorem ent_setHid_ne (R : List (List C.Stream)) (δ : C.Chal) (hid : Vector C.Stream C.P.tau)
    {i j : Nat} (hi : i < R.length) (hj : j ≠ C.idx δ i) :
    C.ent (C.setHid R δ hid) i j = C.ent R i j := by
  unfold ent; rw [setHid_getD _ _ _ hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]

omit hP in
theorem ent_setHid_self {R : List (List C.Stream)} (h : C.Shape R) (δ : C.Chal)
    (hid : Vector C.Stream C.P.tau) {i : Nat} (hi : i < C.P.tau) :
    C.ent (C.setHid R δ hid) i (C.idx δ i) = hid.getD i 0 := by
  unfold ent; rw [setHid_getD _ _ _ (h.1 ▸ hi)]
  have : C.idx δ i < (R.getD i []).length := by rw [h.2 i hi]; exact idx_lt δ i
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self this]; rfl

omit hP in
theorem verifierCols_setHid (δ : C.Chal) (c : Vector (BitVec C.P.ell) (C.P.tau - 1))
    (R : List (List C.Stream)) (hid : Vector C.Stream C.P.tau) :
    C.verifierCols δ c (C.setHid R δ hid) = C.verifierCols δ c R :=
  verifierCols_congr δ c (setHid_length ..) fun _ _ hi _ hj =>
    ent_setHid_ne R δ hid (by rwa [setHid_length] at hi) hj

omit hP in
/-- `u_i` is the hidden stream plus the sum of the opened ones. -/
theorem uOf_setHid {R : List (List C.Stream)} (h : C.Shape R) (δ : C.Chal)
    (hid : Vector C.Stream C.P.tau) {i : Nat} (hi : i < C.P.tau) :
    C.uOf (C.setHid R δ hid) i = hid.getD i 0 ^^^
      bvSum (C.P.N i) fun j => if j = C.idx δ i then 0 else C.ent R i j := by
  unfold uOf
  rw [bvSum_split (idx_lt δ i), ent_setHid_self h δ hid hi]
  congr 1
  refine bvSum_congr fun j _ => ?_
  split
  · rfl
  · exact ent_setHid_ne R δ hid (h.1 ▸ hi) ‹_›

omit hP in
theorem us_getD {R : List (List C.Stream)} (h : C.Shape R) {i : Nat} (hi : i < C.P.tau) :
    ((R.zipIdx.map fun (l, i) => convert (C.P.d i) l).map (·.1)).getD i 0 = C.uOf R i := by
  rw [List.map_map, getD_zipIdx_map _ _ _ (h.1 ▸ hi) []]
  exact (convert_spec _ _ (h.2 i hi)).1

theorem signerPre_Y {R : List (List C.Stream)} (h : C.Shape R) (uhi : BitVec (10 * C.P.w)) :
    (C.signerPre R uhi).Y = C.sCols R := by
  apply cols_ext; intro j hj
  have hb := Params.blk_lt hP hj
  simp only [signerPre]
  rw [toCols_getD _ hj, List.flatMap_def, List.map_map,
    flatten_blocks hP _ (by simpa using h.1) _ hj, getD_zipIdx_map _ _ _ (h.1 ▸ hb) [],
    sCols_getD _ hj]
  · exact (convert_spec _ _ (h.2 _ hb)).2 _ (Params.sub_lo_blk_lt hP j)
  · intro i hi
    rw [getD_zipIdx_map _ _ _ (h.1 ▸ hi) []]
    exact convert_snd_length _ _

theorem signerPre_u {R : List (List C.Stream)} (h : C.Shape R) (uhi : BitVec (10 * C.P.w)) :
    (C.signerPre R uhi).u = (C.uOf R 0).setWidth _ := by
  simp only [signerPre]; rw [us_getD h (Params.tau_pos hP)]

theorem signerPre_c {R : List (List C.Stream)} (h : C.Shape R) (uhi : BitVec (10 * C.P.w)) :
    (C.signerPre R uhi).c =
      Vector.ofFn fun i => (C.uOf R 0).setWidth _ ^^^ (C.uOf R (i + 1)).setWidth _ := by
  simp only [signerPre]; rw [us_getD h (Params.tau_pos hP)]
  congr 1; funext i; rw [us_getD h (by omega)]

theorem signerPre_ubar {R : List (List C.Stream)} (h : C.Shape R) (uhi : BitVec (10 * C.P.w)) :
    (C.signerPre R uhi).ubar =
      Vector.ofFn fun m => C.Phi (C.ulow (C.uOf R) m) (uhi.extractLsb' (m * C.P.w) C.P.w) := by
  simp only [signerPre, Phi, ulow]
  congr 1; funext m; congr 3
  exact concatBlocks_congr hP fun i hi => by rw [us_getD h hi]

omit hP in
theorem getLsbD_cext_of_ge (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) (i : Nat) {r : Nat}
    (hr : C.P.ell ≤ r) : (C.cext c i).getLsbD r = false := by
  unfold cext; split
  · simp
  · rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ hr]; simp

omit hP in
/-- The corrections do not touch the mask rows. -/
theorem ulow_off (R : List (List C.Stream)) (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) (m : Nat) :
    C.ulow (C.off R c) m = C.ulow (C.uOf R) m := by
  unfold ulow; congr 1; funext i; congr 1
  apply bv_ext; intro t _
  simp only [BitVec.getLsbD_extractLsb', off, BitVec.getLsbD_xor]
  rw [getLsbD_cext_of_ge c i (by omega)]; simp

/-- With the signer's corrections, every offset is `u` on the witness rows. -/
theorem off_signerPre {R : List (List C.Stream)} (h : C.Shape R) (uhi : BitVec (10 * C.P.w))
    {i r : Nat} (hi : i < C.P.tau) (hr : r < C.P.ell) :
    (C.off R (C.signerPre R uhi).c i).getLsbD r = (C.signerPre R uhi).u.getLsbD r := by
  have hl : r < C.P.lhat := by unfold Params.lhat; omega
  rw [signerPre_u hP h, signerPre_c hP h]
  unfold off cext
  split
  · subst i; simp [hr]
  · rw [getD_ofFn _ _ (by omega)]
    simp only [show i - 1 + 1 = i by omega, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, hr, hl,
      decide_true, Bool.true_and]
    cases (C.uOf R i).getLsbD r <;> simp

end Ctx
end Faest
