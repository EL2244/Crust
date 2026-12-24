import RecursiveGate.HonestTrees
import RecursiveGate.HonestCodewords
import RecursiveVerifier.TextStages
/-! The encoder computes the values enc; the built leaves are honest columns. -/
open Finset
set_option linter.deprecated false
namespace RecursiveGate.HonestCodewords
open TowerProofs TowerField RecursiveVerifier
open LedgerRules.BackendDecider hiding Sp
open HiddenFolds (ek ptE xw ek_xor ek_mul ek_0 ek_1)
open RecursiveVerifier.NodeText (Sp)
noncomputable def eu (a : U) : FF := ek a.toBitVec
theorem eu_xor (a b) : eu (a ^^^ b) = eu a + eu b := ek_xor _ _
theorem ad_eq (a r) {b : U} (h : b.toNat < 2) : ad a b r = if b == 1 then r ^^^ a else r := by
  obtain rfl | rfl : b = 0 ∨ b = 1 := by simp only [← UInt64.toNat_inj, UInt64.toNat_zero, UInt64.toNat_one]; omega
  · simp [ad]
  · rw [ad, show (0 - 1 : U) = -1 from rfl, UInt64.and_neg_one]; rfl
theorem xf_eq (a) : xf a = RowChecker.xtU a := (ad_eq _ _ (by have := a.toNat_lt; rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul this)).trans (by unfold RowChecker.xtU; split <;> simp)
theorem goF_eq : ∀ n a b r, goF n a b r = RowChecker.goU (4 * n) a b r
  | 0, _, _, _ => rfl
  | n + 1, a, b, r => by
    have : ∀ a r b : U, ad a (b &&& 1) r = if b &&& 1 == 1 then r ^^^ a else r := fun a r b => ad_eq _ _ (by rw [UInt64.toNat_and]; exact Nat.lt_succ_of_le Nat.and_le_right)
    simp only [goF, goF_eq n, xf_eq, this, Nat.mul_succ, RowChecker.goU]
theorem eu_km (a b) : eu (kq a b) = eu a * eu b := by rw [eu, kq, goF_eq, RowChecker.goU_eq b.toBitVec 64 a b 0 0 (by simp), eu, eu, ← ek_mul]; exact congrArg ek (by simp [kmul])
theorem tab_get {α n i} (f : ℕ → α) (d) (h : i < n) : (tab n f).getD i d = f i := by simp [tab, h]
theorem eu_xsum (f) : ∀ n, eu (xsum n f) = ∑ i ∈ range n, eu (f i)
  | 0 => ek_0
  | n + 1 => by rw [sum_range_succ, ← eu_xsum f n, ← eu_xor, xsum, Nat.fold_succ]; rfl
theorem eu_kpw (a) : ∀ n, eu (kpw a n) = eu a ^ n
  | 0 => ek_1.trans (pow_zero _).symm
  | n + 1 => by rw [kpw, eu_km, eu_kpw a n, pow_succ]
theorem bv_get (a : Ws) (i) : (bv a).getD i 0 = (a.getD i 0).toBitVec := by simp only [bv, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getD_eq_getD_getElem?]; cases a[i]? <;> rfl
theorem φ_e3 (m i) : ProductDecider.φ (e3 m i) = dE (bv m) i := by simp only [dE, bv_get]; rfl
theorem bf_get (P A B b) : ∀ n y (r : Ws), r.size = 2 * y → ∀ x < 2 * (y + n), (bf P A B b n y r).getD x 0 = if x < 2 * y then r.getD x 0 else
    let v := B.getD (x / 2) 0; let u := A.getD (x / 2) 0 ^^^ kq (P.getD (2 * (b + x / 2)) 0) v; if x % 2 = 0 then u else u ^^^ v
  | 0, _, _, _, _, h => (if_pos h).symm
  | n + 1, y, r, e, x, h => by
    rw [bf, bf_get P A B b n _ _ (by simp [e]; omega) x (by omega)]
    by_cases c : x < 2 * (y + 1); swap; rw [if_neg c, if_neg (by omega : ¬ x < 2 * y)]
    rw [if_pos c]; simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_push, e]
    obtain c | rfl | rfl : x < 2 * y ∨ x = 2 * y ∨ x = 2 * y + 1 := by omega
    · rw [if_neg (by omega), if_neg (by omega), if_pos c]
    · simp
    · simp [show (2 * y + 1) / 2 = y by omega]
variable {s : Sp} (l : np s ≤ 2 ^ 24)
include l
theorem encC_eq (f : Ws) (c) : ∀ m o t, (c + 1) * 2 ^ m ≤ np s → ∀ y < 2 ^ m, eu ((encC (pts s) f c m o t).getD y 0) = ∑ i ∈ range (2 ^ m), xw (ptE (c * 2 ^ m + y)) i * eu (f.getD (o + t * i) 0)
  | 0, o, t, _, y, h => by cases Nat.lt_one_iff.1 h; simp [encC, xw_zero]
  | m + 1, o, t, n, y, h => by
    have e : (c + 1) * 2 ^ (m + 1) = 2 * (c * 2 ^ m) + 2 * 2 ^ m := by ring
    have e' : (c + 1) * 2 ^ m = c * 2 ^ m + 2 ^ m := by ring
    have u : y / 2 < 2 ^ m := by rw [pow_succ] at h; omega
    have q : c * 2 ^ (m + 1) + y = 2 * (c * 2 ^ m + y / 2) + y % 2 := by rw [pow_succ, ← mul_assoc]; omega
    have σ := σ_ptE 1 (x := c * 2 ^ (m + 1) + y) (by omega); rw [Function.iterate_one, show (c * 2 ^ (m + 1) + y) / 2 ^ 1 = c * 2 ^ m + y / 2 by omega] at σ
    have a := encC_eq f c m o (2 * t) (by omega) _ u; have b := encC_eq f c m (o + t) (2 * t) (by omega) _ u
    have p : eu ((pts s).getD (2 * (c * 2 ^ m + y / 2)) 0) = ptE (2 * (c * 2 ^ m + y / 2)) := by rw [pts, tab_get _ _ (by omega)]; exact NodeText.om_eq (by omega)
    rw [TowerProofs.sum_pow, sum_add_distrib]; simp only [xw_two, σ, mul_assoc, ← mul_sum, show ∀ i, t * (2 * i) = 2 * t * i from fun _ => by ring, show ∀ i, o + t * (2 * i + 1) = o + t + 2 * t * i from fun _ => by ring]
    simp only [← mul_assoc 2 t]
    rw [← a, ← b, encC, Nat.one_shiftLeft, bf_get _ _ _ _ _ _ _ rfl _ (by omega), if_neg (by omega), q]; dsimp only; split
    · rw [eu_xor, eu_km, p, ‹y % 2 = 0›, add_zero]
    · rw [eu_xor, eu_xor, eu_km, p, show y % 2 = 1 by omega, ptE, om_odd HiddenFolds.cantor]; ring
theorem enc_at {n m X} (f) (a : n ≤ 2 ^ m) (b : X + 2 ^ m ≤ np s) : eu ((encC (pts s) (tab n f) (X / 2 ^ m) m 0 1).getD (X % 2 ^ m) 0) = ∑ i ∈ range n, xw (ptE X) i * eu (f i) := by
  have := Nat.div_mul_le_self X (2 ^ m)
  rw [encC_eq l _ _ _ _ _ (by rw [add_mul, one_mul]; omega) _ (Nat.mod_lt _ (by positivity)), Nat.div_add_mod', ← sum_subset (range_mono a) fun i _ n => mul_eq_zero_of_right _ ((congrArg eu (by simp [tab, mt mem_range.2 n])).trans ek_0)]
  exact sum_congr rfl fun i m => by rw [zero_add, one_mul, tab_get _ _ (mem_range.1 m)]
omit l
/-- The columns of both trees are honest -/
theorem cols {S : Shp} {d x t sl} (r0 r1) : let s := NodeText.sp S d; let F1 := fold1 s x t; gOk s x (pts s) (rows1 s F1) S.As = true →
    Cols S ⟨r0, r1, bv x.e, bv x.rr, bv x.l3, bv x.sd, bv x.g⟩ (fun a i => (t a i).toBitVec) (fun a i => (t1 s F1 a i).toBitVec) (L0 s x (pts s) sl (rows0 s t)) (L1 s (pts s) (rows1 s F1)) := by
  intro s F1 h
  simp only [gOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨l, a, b, c, r, as⟩, g⟩ := h
  have k1 : kk s ≤ 2 ^ (s.mh + s.mm) := by rw [kk, pow_add, mul_comm]; exact Nat.mul_le_mul_right _ a
  have k0 : 2 ^ s.kk * kk s ≤ 2 ^ m0 s := by rw [m0, pow_add, mul_comm]; exact Nat.mul_le_mul_right _ k1
  have k2 : 2 ^ (s.mh + s.mm) ≤ 2 ^ (s.mm + s.mq) := Nat.pow_le_pow_right two_pos (by omega)
  have md : ∀ X m, X % 2 ^ m < 2 ^ m := fun _ _ => Nat.mod_lt _ (by positivity)
  have n : np s = S.t0 * 2 ^ S.d0 + S.t1 * 2 ^ S.d1 + 2 ^ m0 s + 2 ^ (s.mm + s.mq) := rfl
  refine ⟨fun X u a v => ?_, fun X u j v => ?_, fun ρ u i v => ?_, as, fun X u => ?_⟩
  · have v : a < s.R + 3 * s.zk.toNat := v
    have w : ∀ i ∈ range s.ns, ek ((bv x.e).getD (a + i) 0) * ek ((L0 s x (pts s) sl (rows0 s t) X).getD i 0) = eu (kq (x.e.getD (a + i) 0) ((tab s.ns (sl (X / 2 ^ m0 s * 2 ^ m0 s + X % 2 ^ m0 s))).getD i 0)) := fun i m => by
      have := mem_range.1 m; rw [L0, bv_get, bv_get, lf0, tab_get _ _ (md ..), tab_get _ _ (by omega), if_pos this, eu_km]; rfl
    rw [enc, HiddenFolds.cmb_ev]; refine Eq.trans ?_ (enc_at l (t a) k0 (by omega))
    show ek ((L0 ..).getD (s.ns + a) 0) + ∑ i ∈ range s.ns, _ = _
    rw [sum_congr rfl w, ← eu_xsum, L0, bv_get, lf0, tab_get _ _ (md ..), tab_get _ _ (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, tab_get _ _ v, rows0, tab_get _ _ v, ← eu, eu_xor, add_assoc, CharTwo.add_self_eq_zero, add_zero]; rfl
  · have v : j < 3 * 2 ^ s.kk := v
    rw [enc, HiddenFolds.cmb_ev, L1, bv_get, lf1, tab_get _ _ (md ..), tab_get _ _ (by omega), if_pos v, tab_get _ _ v, rows1, tab_get _ _ v]; exact enc_at l _ k1 (by omega)
  · intro p
    have o : p < 2 ^ s.kk * kk s := by have : 2 ^ S.kk * (i + 1) ≤ 2 ^ S.kk * (2 ^ S.mm * S.H) := Nat.mul_le_mul_left _ v; rw [mul_add_one] at this; show ρ + 2 ^ S.kk * i < 2 ^ S.kk * (2 ^ S.mm * S.H); omega
    simp only [t1, Nat.mul_add_mod, Nat.mul_add_div three_pos, Nat.mul_mod_right, Nat.mul_div_cancel_left _ three_pos, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, add_zero, reduceIte]
    show ProductDecider.φ (F1.getD p 0) = _
    have z : ProductDecider.ls (tab s.k0 (e3 x.rr)) = Rn S.k0 (dE (bv x.rr)) := List.ext_getElem (by simp [ProductDecider.ls, tab, Rn]; rfl) fun i _ _ => by simp [ProductDecider.ls, tab, Rn, φ_e3]
    rw [show F1.getD p 0 = _ from tab_get _ _ o, ProductDecider.φ_add, ProductDecider.φ_sum, mle_dot _ (by rw [Rn, List.length_map, List.length_range]; exact r)]; simp only [ProductDecider.φ_mul, ProductDecider.φ_eq, ProductDecider.φ_kf, z]
    refine congrArg₂ _ rfl ?_; show ProductDecider.φ (if S.zk then _ else _) = _; split; rw [ProductDecider.φ_mul, φ_e3]; rfl; exact ProductDecider.φ_0
  · have as : S.As ≤ S.t1 * 2 ^ S.d1 := as
    have dv : ∀ m, X / 2 ^ m < S.As / 2 ^ m + 1 := fun m => Nat.lt_succ_of_le (Nat.div_le_div_right u.le)
    have := congrArg eu (g X u)
    rw [tab_get _ _ (dv _), tab_get _ _ (dv _), tab_get _ _ (dv _), enc_at l _ (by omega) (by omega), eu_xsum] at this
    rw [enc, HiddenFolds.cmb_ev]; simp only [bv_get, L1]; refine this.trans (sum_congr rfl fun i m => ?_)
    rw [eu_km, tab_get _ _ (show i < 3 * 2 ^ s.kk from mem_range.1 m), enc_at l _ (by omega) (by omega)]; exact congrArg₂ _ (sum_congr rfl fun j _ => by rw [eu_km, eu_kpw, mul_comm, eu, eu]) rfl
#print axioms cols
end RecursiveGate.HonestCodewords
