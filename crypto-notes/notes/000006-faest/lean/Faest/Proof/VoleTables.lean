import Faest.Proof.VoleCols
import Faest.Proof.AvgEnum
import Faest.Proof.GFField
/-! Consequences (T1), (T2) of the table properties, and the rank lemma. -/
namespace Faest

theorem eq_xorNat_bits {d b : Nat} (h : b < 2 ^ d) :
    b = xorNat d fun t => if b.testBit t then 2 ^ t else 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_xorNat]
  by_cases hk : k < d
  · rw [parity_single hk]
    · cases hb : b.testBit k <;> simp
    · intro i _ hne; split <;> simp [hne]
  · rw [parity_false, Nat.testBit_lt_two_pow]
    · exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))
    · intro i hi; split <;> simp [Nat.testBit_two_pow]; omega

theorem clmul_eq_xorNat {d b : Nat} (a : Nat) (h : b < 2 ^ d) :
    clmul a b = xorNat d fun t => (if b.testBit t then a else 0) <<< t := by
  conv => lhs; rw [eq_xorNat_bits h]
  rw [map_xorNat (clmul a) (by simp) (clmul_xor_right a)]
  refine xorNat_congr fun t _ => ?_
  split <;> simp [clmul_two_pow]

namespace Ctx
variable {C : Ctx}

theorem delta_xor (a b : C.Chal) : C.delta (a ^^^ b) = C.delta a + C.delta b := by
  unfold delta; rw [matVec_xor]; rfl

theorem delta_zero : C.delta 0#_ = 0 := by unfold delta; rw [matVec_zero]; rfl

theorem getLsbD_gamma (δ : C.Chal) {e : Nat} (he : e < C.P.nmult) :
    (C.gamma δ).getLsbD e = dot (C.T.G.getD e 0) δ := by
  unfold gamma; rw [getLsbD_bvOfFn]; simp [he]

theorem Phi_xor (a a' : C.Chal) (b b' : BitVec C.P.w) :
    C.Phi (a ^^^ a') (b ^^^ b') = C.Phi a b + C.Phi a' b' := by
  apply GF.ext
  simp only [Phi, GF.val_add, matVec_xor, BitVec.toNat_xor, clmul_xor_right, BitVec.ofNat_xor]
  ac_rfl

theorem Phi_zero : C.Phi 0#_ 0#_ = 0 := by
  apply GF.ext; simp [Phi, matVec_zero]

theorem idx_zero' (i : Nat) : C.idx 0#_ i = 0 := by simp [idx]

variable (hP : ParamsOK C.P) (hT : C.TablesOK)

include hT in
theorem Mi_ne {i : Nat} (hi : i < C.P.tau) : C.T.Mi i ≠ 0 := by
  have := (hT.deg i hi).1; have := Nat.two_pow_pos (C.P.d i); omega

include hT in
theorem log2_Mi {i : Nat} (hi : i < C.P.tau) : (C.T.Mi i).log2 = C.P.d i :=
  (Nat.log2_eq_iff (Mi_ne hT hi)).2 (hT.deg i hi)

include hT in
theorem pmod_Mi_lt {i : Nat} (hi : i < C.P.tau) (a : Nat) : pmod a (C.T.Mi i) < C.P.N i := by
  have := pmod_lt (Mi_ne hT hi) a; rwa [log2_Mi hT hi] at this

include hP hT

theorem matVec_Wcrt_inj {a b : C.Chal} (h : matVec C.T.Wcrt a = matVec C.T.Wcrt b) : a = b :=
  chal_ext hP fun i hi => by rw [← hT.crt a i hi, ← hT.crt b i hi, h]

/-- (T1) -/
theorem delta_inj {a b : C.Chal} (h : C.delta a = C.delta b) : a = b :=
  matVec_Wcrt_inj hP hT (congrArg GF.val h)

theorem prod_spec (n : Nat) (hn : n ≤ C.P.tau) :
    let p := (List.range n).foldl (fun acc i => clmul acc (C.T.Mi i)) 1
    (2 ^ C.P.lo n ≤ p ∧ p < 2 ^ (C.P.lo n + 1)) ∧ ∀ i, i < n → Cong (C.T.Mi i) p 0 := by
  induction n with
  | zero => simp [Params.lo_zero]
  | succ n ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hd := hT.deg n (by omega)
    refine ⟨by rw [Params.lo_succ hP]; exact clmul_bounds h1 h2 hd.1 hd.2, fun i hi => ?_⟩
    by_cases e : i = n
    · subst e; exact Cong.mul_self _ _
    · simpa using (h3 i (by omega)).mul_right (C.T.Mi n)

theorem Mtree_bounds : 2 ^ C.P.nD ≤ C.T.Mtree ∧ C.T.Mtree < 2 ^ (C.P.nD + 1) := by
  have := (prod_spec hP hT _ (Nat.le_refl _)).1
  rwa [← hT.prod, Params.lo_tau hP] at this

theorem Mtree_cong {i : Nat} (hi : i < C.P.tau) : Cong (C.T.Mi i) C.T.Mtree 0 := by
  rw [hT.prod]; exact (prod_spec hP hT _ (Nat.le_refl _)).2 i hi

theorem Mtree_mul_lt (b : BitVec C.P.w) : clmul C.T.Mtree b.toNat < 2 ^ C.P.lam := by
  have := clmul_lt b.isLt (Mtree_bounds hP hT).2
  rwa [clmul_comm, Nat.add_comm, Params.nD_add_w hP] at this

theorem pmod_Phi (a : C.Chal) (b : BitVec C.P.w) {i : Nat} (hi : i < C.P.tau) :
    pmod (C.Phi a b).val.toNat (C.T.Mi i) = C.idx a i := by
  simp only [Phi, BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mtree_mul_lt hP hT b)]
  rw [pmod_xor (Mi_ne hT hi), hT.crt a i hi,
    (pmod_eq_zero_iff (Mi_ne hT hi)).2 (by simpa using (Mtree_cong hP hT hi).mul_right b.toNat)]
  simp

/-- (T2), injectivity -/
theorem Phi_inj {a a' : C.Chal} {b b' : BitVec C.P.w} (h : C.Phi a b = C.Phi a' b') :
    a = a' ∧ b = b' := by
  have ha : a = a' := chal_ext hP fun i hi => by rw [← pmod_Phi hP hT a b hi, h, pmod_Phi hP hT _ _ hi]
  subst ha
  refine ⟨rfl, ?_⟩
  have h1 := congrArg (fun x : C.K => (matVec C.T.Wcrt a ^^^ x.val).toNat) h
  simp only [Phi, bv_xor_cancel_left, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Mtree_mul_lt hP hT _)] at h1
  have h2 : clmul C.T.Mtree (b.toNat ^^^ b'.toNat) = 0 := by rw [clmul_xor_right, h1]; simp
  apply BitVec.eq_of_toNat_eq
  apply xor_eq_zero_iff.1
  apply Classical.byContradiction; intro hne
  have := (Mtree_bounds hP hT).1; have := Nat.two_pow_pos C.P.nD
  exact clmul_ne_zero (by omega) hne h2

/-- (T2), surjectivity -/
theorem Phi_surj (u : C.K) : ∃ a b, C.Phi a b = u := by
  obtain ⟨p, hp⟩ := surj_of_inj_card (f := fun p : C.Chal × BitVec C.P.w => C.Phi p.1 p.2)
    (by simp [← Nat.pow_add, Params.nD_add_w hP])
    (fun p q h => Prod.ext (Phi_inj hP hT h).1 (Phi_inj hP hT h).2) u
  exact ⟨_, _, hp⟩

/-- The product `Φ(a,b) · Δ` from the small products and the gates. -/
theorem Phi_mul_delta (a : C.Chal) (b : BitVec C.P.w) (s : C.Chal) :
    (C.Phi a b * C.delta s).val =
      matVec C.T.Wtree (C.concatBlocks fun i => pmod (clmul (C.idx s i) (C.idx a i)) (C.T.Mi i)) ^^^
        matVec C.T.Wgate (C.gamma s &&& C.fvec (C.Phi a b)) := by
  rw [hT.mult, BitVec.and_comm]
  congr 2
  · refine concatBlocks_congr hP fun i hi => ?_
    have hm := Mi_ne hT hi
    rw [pmod_eq_iff_cong hm, clmul_comm, ← pmod_Phi hP hT a b hi, ← hT.crt s i hi]
    exact (Cong.pmod hm _).symm.mul (Cong.pmod hm _).symm
  · rw [bvOfFn_and]; rfl

/-- Rank lemma: if `a` and `s` vanish on complementary blocks, the product lies in the span of the
gate columns `e` with `γ_e(s) = 1`. -/
theorem rank {a s : C.Chal} (b : BitVec C.P.w)
    (h : ∀ i, i < C.P.tau → C.idx a i = 0 ∨ C.idx s i = 0) :
    C.Phi a b * C.delta s = ⟨matVec C.T.Wgate (C.gamma s &&& C.fvec (C.Phi a b))⟩ := by
  apply GF.ext
  rw [Phi_mul_delta hP hT, concatBlocks_congr hP (g := C.idx 0#_), concatBlocks_idx hP, matVec_zero]
  · simp
  · intro i hi
    rcases h i hi with e | e <;> simp [e, idx_zero']

end Ctx
end Faest
