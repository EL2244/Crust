import Faest.Proof.Tables.OKNat
import Faest.Spec.Tables.Raw
import Faest.Proof.Params
/-! Reduction of `TablesOK` to packed checks on raw tables. -/
namespace Faest.TC

noncomputable def fslot (S x a : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul S a)) (Nat.pow 2 S)
theorem fslot_eq (S x a) : fslot S x a = slot S x a := rfl

/-- Slot `n` holds `W · (x^n mod M_i)_i`. -/
noncomputable def treeSeq (P : Params) (Mi Wl : List Nat) (N : Nat) : Nat :=
  force P.lam fun l => force (Nat.succ l) fun S => fxor P.tau fun i =>
    force (Mi.getD i 0) fun m => force (P.d i) fun d => force (P.lo i) fun o =>
      force (pack l ((Wl.drop o).take d)) fun B => fseq S m d (fun r => flin d (fslot l B) r) N 1

noncomputable def dSeq (P : Params) (r : RawTables) : Nat :=
  Nat.xor (treeSeq P r.Mi r.Wtree (2 * P.lam))
    (force P.lam fun l => force (modulus l) fun m => force (Nat.pow 2 l) fun t =>
      fseq (Nat.succ l) m l (fun x => Nat.mod x t) (2 * l) 1)

def idList (n : Nat) : List Nat := (List.range n).map (2 ^ ·)

noncomputable def crtCheck (P : Params) (r : RawTables) : Bool :=
  force P.lam fun l => force (treeSeq P r.Mi (idList P.nD) l) fun CP => fall 0 P.nD fun j => force j fun j =>
    force (Nat.mod (r.Wcrt.getD j 0) (Nat.pow 2 l)) fun w =>
      Nat.beq (flin l (fslot (Nat.succ l) CP) w) (Nat.pow 2 j)

noncomputable def multCheck (l : Nat) (r : RawTables) (DP lo n : Nat) : Bool :=
  force l fun l => force (Nat.succ l) fun S => force DP fun DP => force (rep l l) fun K => force (rep S l) fun Mk =>
    fall lo n fun j => force j fun j => force (Nat.mod (r.Wcrt.getD j 0) (Nat.pow 2 l)) fun w =>
      Nat.beq (Nat.mod (flin l (fun b => Nat.shiftRight DP (Nat.mul S b)) w) (Nat.pow 2 (Nat.mul S l)))
        (gsum (outer l K Mk) j r.F r.G r.Wgate)

noncomputable def smallCheck (P : Params) (r : RawTables) : Bool :=
  fall 0 P.tau (fun i => Nat.ble (2 ^ P.d i) (r.Mi.getD i 0) && Nat.blt (r.Mi.getD i 0) (2 ^ (P.d i + 1)))
    && Nat.beq r.Mtree ((List.range P.tau).foldl (fun acc i => fmul acc (r.Mi.getD i 0)) 1)
    && Nat.beq r.F.length P.nmult && Nat.beq r.G.length P.nmult && Nat.beq r.Wgate.length P.nmult

theorem ext_twoPow {n m : Nat} {φ ψ : BitVec n → BitVec m}
    (h1 : ∀ a b, φ (a ^^^ b) = φ a ^^^ φ b) (h2 : ∀ a b, ψ (a ^^^ b) = ψ a ^^^ ψ b)
    (h : ∀ j, j < n → φ (BitVec.twoPow n j) = ψ (BitVec.twoPow n j)) (z : BitVec n) : φ z = ψ z := by
  have z1 : φ 0 = 0 := by have := h1 0 0; simpa using this
  have z2 : ψ 0 = 0 := by have := h2 0 0; simpa using this
  rw [eq_bvSum_twoPow z, map_bvSum φ z1 h1, map_bvSum ψ z2 h2]
  exact bvSum_congr fun j hj => by split; exact h j hj; rw [z1, z2]

def mat (m n : Nat) (Wl : List Nat) : Vector (BitVec m) n := Vector.ofFn fun i => BitVec.ofNat _ (Wl.getD i 0)

theorem getD_mat {m n j : Nat} (Wl : List Nat) (h : j < n) : (mat m n Wl).getD j 0 = BitVec.ofNat m (Wl.getD j 0) :=
  getD_ofFn _ _ h _

variable {C : Ctx} (hP : Ctx.ParamsOK C.P)
include hP

theorem xorNat_blocks (f : Nat → Nat) (n : Nat) :
    xorNat (C.P.lo n) f = xorNat n fun i => xorNat (C.P.d i) fun t => f (C.P.lo i + t) := by
  induction n with
  | zero => rw [Params.lo_zero]; rfl
  | succ n ih => rw [Params.lo_succ hP, xorNat_add, ih, xorNat_succ]

theorem toNat_mat_concat (Wl : List Nat) (f : Nat → Nat) :
    (matVec (mat C.P.lam C.P.nD Wl) (C.concatBlocks f)).toNat =
      xorNat C.P.tau fun i => lin (C.P.d i) (fun t => Wl.getD (C.P.lo i + t) 0 % 2 ^ C.P.lam) (f i) := by
  rw [matVec_eq_bvSum, toNat_bvSum]
  conv => lhs; arg 1; rw [← Params.lo_tau hP]
  rw [xorNat_blocks hP]
  refine xorNat_congr fun i hi => xorNat_congr fun t ht => ?_
  rw [Ctx.getLsbD_concatBlocks_lo hP f hi ht, getD_mat _ (Params.lo_add_lt hP hi ht)]
  split <;> simp

theorem slot_treeSeq (Mi Wl : List Nat) {N n : Nat} (hn : n < N)
    (hd : ∀ i, i < C.P.tau → 2 ^ C.P.d i ≤ Mi.getD i 0 ∧ Mi.getD i 0 < 2 ^ (C.P.d i + 1)) :
    slot (C.P.lam + 1) (treeSeq C.P Mi Wl N) n =
      (matVec (mat C.P.lam C.P.nD Wl) (C.concatBlocks fun i => pmod (2 ^ n) (Mi.getD i 0))).toNat := by
  rw [toNat_mat_concat hP, treeSeq, force_eq, force_eq, fxor_eq,
    map_xorNat (slot (C.P.lam + 1) · n) (slot_zero _ _) (slot_xor _ _)]
  refine xorNat_congr fun i hi => ?_
  simp only [force_eq, flin_eq]
  refine (slot_fseq_one (fun r => xorNat_lt fun t _ => ?_) (Params.d_pos hP i) (hd i hi).1 (hd i hi).2 hn).trans ?_
  rotate_left
  · refine lin_congr fun t ht => ?_
    rw [fslot_eq, slot_pack]
    simp [List.getD_eq_getElem?_getD, ht]
  · have := Nat.two_pow_pos C.P.lam
    have h2 : fslot C.P.lam (pack C.P.lam ((Wl.drop (C.P.lo i)).take (C.P.d i))) t < 2 ^ C.P.lam :=
      Nat.mod_lt _ this
    split <;> (rw [Nat.pow_succ]; omega)

theorem mat_id (z : C.Chal) : (matVec (mat C.P.lam C.P.nD (idList C.P.nD)) z) = z.setWidth _ := by
  refine ext_twoPow (matVec_xor _) (setWidth_xor' _) (fun j hj => ?_) z
  have := Params.nD_lt hP
  rw [matVec_twoPow _ hj, getD_mat _ hj]
  refine bv_ext fun i hi => ?_
  have e : (idList C.P.nD).getD j 0 = 2 ^ j := by simp [idList, List.getD_eq_getElem?_getD, hj]
  rw [e, BitVec.getLsbD_ofNat, BitVec.getLsbD_setWidth, BitVec.getLsbD_twoPow, Nat.testBit_two_pow]
  simp [hj]

theorem tablesOK_of_checks (r : RawTables) (hT : C.T = r.toTables C.P) (DP : Nat)
    (hs : smallCheck C.P r = true) (hc : crtCheck C.P r = true) (hD : dSeq C.P r = DP)
    (hm : ∀ j, j < C.P.nD → ∃ lo n, lo ≤ j ∧ j < lo + n ∧ multCheck C.P.lam r DP lo n = true) :
    C.TablesOK := by
  simp only [smallCheck, Bool.and_eq_true, Nat.beq_eq] at hs
  obtain ⟨⟨⟨⟨hd, hp⟩, hF⟩, hG⟩, hW⟩ := hs
  have hd : ∀ i, i < C.P.tau → 2 ^ C.P.d i ≤ r.Mi.getD i 0 ∧ r.Mi.getD i 0 < 2 ^ (C.P.d i + 1) :=
    fun i hi => by simpa [Nat.blt_eq] using fall_spec hd i (by omega) (by omega)
  have hM : ∀ i, C.T.Mi i = r.Mi.getD i 0 := fun i => by rw [hT]; rfl
  have hWc : C.T.Wcrt = mat _ _ r.Wcrt := by rw [hT]; rfl
  have hWt : C.T.Wtree = mat _ _ r.Wtree := by rw [hT]; rfl
  have hWg : C.T.Wgate = mat _ _ r.Wgate := by rw [hT]; rfl
  have hFm : C.T.F = mat _ _ r.F := by rw [hT]; rfl
  have hGm : C.T.G = mat _ _ r.G := by rw [hT]; rfl
  -- residues, as an additive map
  let res (X : Nat) : C.Chal := C.concatBlocks fun i => pmod X (r.Mi.getD i 0)
  have hne : ∀ i, i < C.P.tau → r.Mi.getD i 0 ≠ 0 := fun i hi => by
    have := (hd i hi).1; have := Nat.two_pow_pos (C.P.d i); omega
  have res_xor : ∀ a b, res (a ^^^ b) = res a ^^^ res b := fun a b => by
    rw [← Ctx.concatBlocks_xor]; exact Ctx.concatBlocks_congr hP fun i hi => pmod_xor (hne i hi) a b
  have res0 : res 0 = 0 := by have := res_xor 0 0; simpa using this
  have hlt := Params.nD_lt hP
  have hw : ∀ j, r.Wcrt.getD j 0 % 2 ^ C.P.lam < 2 ^ C.P.lam := fun j => Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨fun i hi => by rw [hM]; exact hd i hi, ?_, ?_, ?_⟩
  · simp only [hM, ← fmul_eq]; rw [hT]; exact hp
  · intro z i hi
    have key : res (matVec C.T.Wcrt z).toNat = z := by
      refine ext_twoPow (φ := fun z => res (matVec C.T.Wcrt z).toNat) (ψ := id)
        (fun a b => by simp only [matVec_xor, BitVec.toNat_xor, res_xor]) (fun _ _ => rfl) (fun j hj => ?_) z
      simp only [crtCheck, force_eq] at hc
      have h := Nat.eq_of_beq_eq_true (fall_spec hc j (by omega) (by omega))
      rw [flin_eq, lin_congr (c' := fun b => (res (2 ^ b)).toNat) fun b hb => by
        rw [fslot_eq, Nat.succ_eq_add_one, slot_treeSeq hP _ _ hb hd, mat_id hP, BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega))),
        ← map_lin (fun X => (res X).toNat) (by rw [res0]; rfl) (fun a b => by rw [res_xor, BitVec.toNat_xor])] at h
      rw [matVec_twoPow _ hj, hWc, getD_mat _ hj, BitVec.toNat_ofNat]
      apply BitVec.eq_of_toNat_eq
      rw [id, BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hj), eq_lin_pow (hw j)]
      exact h
    have h2 := congrArg (C.idx · i) key
    simp only [res] at h2
    rw [Ctx.idx_concatBlocks_of_lt hP hi (by
      have := pmod_lt (hne i hi) (matVec C.T.Wcrt z).toNat
      rwa [(Nat.log2_eq_iff (hne i hi)).2 (hd i hi)] at this)] at h2
    rw [hM]; exact h2
  · let D (X : Nat) : BitVec C.P.lam :=
      BitVec.ofNat _ (pmod X (modulus C.P.lam)) ^^^ matVec C.T.Wtree (res X)
    have D_xor : ∀ a b, D (a ^^^ b) = D a ^^^ D b := fun a b => by
      simp only [D, pmod_xor (modulus_ne_zero _), res_xor, matVec_xor, BitVec.ofNat_xor]; ac_rfl
    have D0 : D 0 = 0 := by have := D_xor 0 0; simpa using this
    let g (u : BitVec C.P.lam) (δ : C.Chal) : BitVec C.P.lam :=
      matVec C.T.Wgate (bvOfFn _ fun e => dot (C.T.F.getD e 0) u && dot (C.T.G.getD e 0) δ)
    have hslot : ∀ n, n < 2 * C.P.lam → slot (C.P.lam + 1) DP n = (D (2 ^ n)).toNat := fun n hn => by
      have hb := modulus_bounds C.P.lam
      rw [← hD, dSeq]; simp only [force_eq]
      show slot _ (_ ^^^ _) _ = _
      rw [slot_xor, slot_treeSeq hP _ _ hn hd, slot_fseq_one (fun x => ?_) (by omega) hb.1 hb.2 hn,
        Nat.xor_comm, ← hWt]
      · simp only [D, BitVec.toNat_xor, BitVec.toNat_ofNat]; rfl
      · have : x % 2 ^ C.P.lam < 2 ^ C.P.lam := Nat.mod_lt _ (Nat.two_pow_pos _)
        show x % 2 ^ C.P.lam < 2 ^ (C.P.lam + 1)
        rw [Nat.pow_succ]; omega
    have key : ∀ u δ, D (clmul u.toNat (matVec C.T.Wcrt δ).toNat) = g u δ := by
      intro u δ
      refine ext_twoPow (φ := fun δ => D (clmul u.toNat (matVec C.T.Wcrt δ).toNat)) (ψ := g u)
        (fun a b => by simp only [matVec_xor, BitVec.toNat_xor, clmul_xor_right, D_xor])
        (fun a b => by simp only [g, dot_xor_right, Bool.and_xor_distrib_left, bvOfFn_xor, matVec_xor])
        (fun j hj => ?_) δ
      refine ext_twoPow (φ := fun u => D (clmul u.toNat (matVec C.T.Wcrt (BitVec.twoPow _ j)).toNat))
        (ψ := fun u => g u (BitVec.twoPow _ j))
        (fun a b => by simp only [BitVec.toNat_xor, clmul_xor_left, D_xor])
        (fun a b => by simp only [g, dot_xor_right, Bool.and_xor_distrib_right, bvOfFn_xor, matVec_xor])
        (fun a ha => ?_) u
      obtain ⟨lo, n, h1, h2, h⟩ := hm j hj
      simp only [multCheck, force_eq] at h
      have h := congrArg (slot (C.P.lam + 1) · a) (Nat.eq_of_beq_eq_true (fall_spec h j h1 h2))
      simp only [flin_eq] at h
      have e1 := slot_mod (S := C.P.lam + 1) (x := lin C.P.lam (fun b => DP >>> ((C.P.lam + 1) * b))
        (r.Wcrt.getD j 0 % 2 ^ C.P.lam)) ha
      rw [map_lin (slot (C.P.lam + 1) · a) (slot_zero _ _) (slot_xor _ _) C.P.lam,
        lin_congr (c := fun k => slot (C.P.lam + 1) (DP >>> ((C.P.lam + 1) * k)) a) (c' := fun b => (D (clmul (2 ^ a) (2 ^ b))).toNat) fun b hb => by
          rw [slot_shift, hslot _ (by omega), clmul_two_pow, Nat.shiftLeft_eq, ← Nat.pow_add],
        ← map_lin (fun X => (D (clmul (2 ^ a) X)).toNat) (by rw [clmul_zero, D0]; rfl)
          (fun x y => by rw [clmul_xor_right, D_xor, BitVec.toNat_xor]), ← eq_lin_pow (hw j)] at e1
      have h3 := e1.symm.trans h
      rw [matVec_twoPow _ hj, hWc, getD_mat _ hj, BitVec.toNat_ofNat, BitVec.toNat_twoPow,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) ha)]
      refine bv_ext fun t ht => ?_
      rw [← BitVec.testBit_toNat, h3, testBit_slot, testBit_gsum _ _ _ _ _ _ _ hF hG hW, getLsbD_matVec,
        decide_eq_true (show t < C.P.lam + 1 by omega), Bool.true_and]
      refine parity_congr fun e he => ?_
      have dt : ∀ {n k : Nat} (x : Nat), k < n → dot (BitVec.ofNat n x) (BitVec.twoPow n k) = x.testBit k :=
        fun x hk => by
          rw [dot_eq_parity, parity_single hk fun i _ hi => by simp [BitVec.getLsbD_twoPow, Ne.symm hi]]
          rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_twoPow]; simp [hk]
      rw [Nat.succ_eq_add_one, testBit_outer ha ht, getLsbD_bvOfFn, hFm, hGm, hWg, getD_mat _ he, getD_mat _ he,
        getD_mat _ he, dt _ ha, dt _ hj, BitVec.getLsbD_ofNat]
      simp [he, ht]; ac_rfl
    intro u δ
    have := key u.val δ
    simp only [D, res, ← hM] at this
    show BitVec.ofNat _ (pmod (clmul u.val.toNat (matVec C.T.Wcrt δ).toNat) _) = matVec _ (C.concatBlocks fun i =>
      pmod (clmul u.val.toNat (matVec C.T.Wcrt δ).toNat) _) ^^^ g u.val δ
    rw [← this, BitVec.xor_comm (BitVec.ofNat _ _), bv_xor_cancel_left]

omit hP in
/-- The fields of `Params` that the checks read. -/
def core (P : Params) : Params := ⟨P.lam, false, 0, P.tau, P.w, 0, P.nmult, 0, 0⟩

theorem tablesOK_of_core (r : RawTables) (hT : C.T = r.toTables C.P) (P0 : Params) (h0 : core C.P = P0) (DP : Nat)
    (hs : smallCheck P0 r = true) (hc : crtCheck P0 r = true) (hD : dSeq P0 r = DP)
    (hm : ∀ j, j < P0.nD → ∃ lo n, lo ≤ j ∧ j < lo + n ∧ multCheck P0.lam r DP lo n = true) :
    C.TablesOK := by
  subst h0; exact tablesOK_of_checks hP r hT DP hs hc hD hm

end Faest.TC
