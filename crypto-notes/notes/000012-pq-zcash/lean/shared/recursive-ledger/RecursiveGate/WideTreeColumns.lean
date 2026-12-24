import RecursiveGate.HonestWideColumns
import RecursiveGate.HonestWideProver
import RecursiveGate.HonestEncoder
import RecursiveGate.HonestTreeOpens
import WideChildText.WideVerifierRun
/-! The trees built at a wide shape have honest columns. -/
open Finset
set_option linter.deprecated false
namespace RecursiveGate.HonestCodewords
open TowerProofs TowerField RecursiveVerifier
open LedgerRules.BackendDecider hiding Sp Tr
open HiddenFolds (ek ptE xw)
open RecursiveVerifier.NodeText.WideChildren (lq)
variable {S : Shp} {d : ℕ} {p : NodeText.Sp} (l : np p ≤ 2 ^ 24) {ky rr rt} {sd g : Ws}
theorem fold_eq {R n k x f} (a : n ≤ 2 ^ R) {i} (b : i < k) : ProductDecider.φ ((fold R n k x f).getD i 0) = mle (Rn R (dE (bv x))) (trunc n fun a => ProductDecider.φ (f a i)) := by
  have z : ProductDecider.ls (tab R (e3 x)) = Rn R (dE (bv x)) := List.ext_getElem (by simp [ProductDecider.ls, tab, Rn]) fun i _ _ => by simp [ProductDecider.ls, tab, Rn, φ_e3]
  rw [fold, tab_get _ _ b, ProductDecider.φ_sum, mle_dot _ (by simpa [Rn] using a)]; simp only [ProductDecider.φ_mul, ProductDecider.φ_eq, z]
theorem dm_eq : ∀ {r n}, chain S r n → dm (NodeText.sp S d) (r.map lq) = n.k ∧ n.k ≤ 2 ^ n.m
  | [], _, k => ⟨k.2.1.symm, k.1.2.1.1⟩
  | _ :: _, _, k => ⟨(congrArg _ (dm_eq k.2.2.2.2).1).trans k.2.1.symm, k.1.2.1.1⟩
include l
theorem trG_eq {n e W k m j t X a} (u : k ≤ 2 ^ m) (v : X + 2 ^ m ≤ np p) (b : a < W) : ek ((ml ((trG (pts p) ky n e W k m j t).L X)).getD a 0) = ∑ i ∈ range k, xw (ptE X) i * eu (t a i) := by
  rw [ml_get, Tr.L, trG, tab_get _ _ (Nat.mod_lt _ (by positivity)), tab_get _ _ (by omega), if_pos b, Array.getD_eq_getD_getElem? (i := a), par_get, if_pos b]; exact enc_at l _ u v
theorem col_of {n e R k m j M f} (u : k ≤ 2 ^ m) (v : n * 2 ^ e + 2 ^ m ≤ np p) (y : ∀ i < 2 ^ R * k, ProductDecider.φ (M.getD i 0) = f i) : Col (n * 2 ^ e) R k (fun X => ml ((trG (pts p) ky n e (3 * 2 ^ R) k m j (tF R M)).L X)) f := fun X a ρ b => by
  rw [show ∀ c, dE c ρ = ek (c.getD (3 * ρ) 0) + ek (c.getD (3 * ρ + 1) 0) * yF + ek (c.getD (3 * ρ + 2) 0) * yF ^ 2 from fun _ => rfl, trG_eq l u (by omega) (by omega), trG_eq l u (by omega) (by omega), trG_eq l u (by omega) (by omega)]
  simp only [sum_mul, ← sum_add_distrib, mul_assoc, ← mul_add, tF, Nat.mul_add_mod, Nat.mul_add_div three_pos, Nat.mul_mod_right, Nat.mul_div_cancel_left _ three_pos, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, add_zero, reduceIte]
  exact sum_congr rfl fun i m => congrArg _ (y _ (by have := mem_range.1 m; nlinarith))
theorem trs_ok (k : S.H ≤ 2 ^ S.mh ∧ S.mh ≤ S.mq ∧ 2 ^ S.mm * S.H + S.r + 1 ≤ 2 ^ S.mm * 2 ^ S.mq) (z : S.t1 * 2 ^ S.d1 + 2 ^ (S.mm + S.mq) ≤ np p) {L : ℕ → ℕ → List K} (o) : ∀ r n j M f, chain S r n → let y := trs (NodeText.sp S d) (pts p) ky rr sd g S.As (r.map lq) j M
    y.2 = true → (∀ i < n.k, ProductDecider.φ (M.getD i 0) = f i) → (∀ i, L (j + i) = fun X => ml ((y.1.getD i o).L X)) → ColL ⟨rt, fun l => bv (rr l), bv sd, bv g⟩ S L r j f ∧ y.1.map (·.t) = r.map (·.t) ++ [S.t1] ∧ y.1.map (·.d) = r.map (·.d) ++ [S.d1]
  | [], n, j, M, f, c => fun h y e => by
    simp only [List.map_nil, trs, gW, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    have k2 : 2 ^ (S.mh + S.mm) ≤ 2 ^ (S.mm + S.mq) := Nat.pow_le_pow_right two_pos (by omega)
    have as : S.As ≤ S.t1 * 2 ^ S.d1 := h.1
    rw [← pow_add] at k; rw [ColL, show L j = _ from e 0]
    refine ⟨⟨col_of l (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_right _ k.1) (le_trans (Nat.add_le_add_left k2 _) z) (c.2.1 ▸ y), as, fun X u => ?_⟩, rfl, rfl⟩
    have dv : ∀ m, X / 2 ^ m < S.As / 2 ^ m + 1 := fun m => Nat.lt_succ_of_le (Nat.div_le_div_right u.le)
    have x : X + 2 ^ (S.mm + S.mq) ≤ np p := by omega
    have := congrArg eu (h.2 X u)
    rw [tab_get _ _ (dv _), tab_get _ _ (dv _), tab_get _ _ (dv _), enc_at l _ (by exact Nat.le_of_succ_le k.2.2) (by exact x), eu_xsum] at this
    rw [enc, HiddenFolds.cmb_ev]; simp only [bv_get, ml_get]; refine this.trans (sum_congr rfl fun i m => ?_)
    rw [eu_km, tab_get _ _ (show i < 3 * 2 ^ (NodeText.sp S d).kk from mem_range.1 m), enc_at l _ (by exact le_trans (by show S.r + 1 ≤ _; omega) k.2.2) (by exact x)]; exact congrArg₂ _ (sum_congr rfl fun j _ => by rw [eu_km, eu_kpw, mul_comm, eu, eu]) rfl
  | u :: r, n, j, M, f, c => fun h y e => by
    have q := dm_eq (d := d) c.2.2.2.2
    simp only [List.map_cons, trs, q.1, Bool.and_eq_true, decide_eq_true_eq, pts, tab, Array.size_ofFn] at h e ⊢
    have := trs_ok k z o r u (j + 1) _ (fun i => mle (Rn u.R (dE (bv (rr j)))) fun ρ => f (ρ + 2 ^ u.R * i)) c.2.2.2.2 h.2 (fun i v => (fold_eq le_rfl v).trans (mle_cg fun a m => by
      have m : a < 2 ^ u.R := by simpa [Rn, lq] using m
      exact (if_pos m).trans (y _ (by rw [c.2.1]; show a + 2 ^ u.R * i < _; nlinarith)))) fun i => by rw [add_assoc, add_comm 1]; exact e (i + 1)
    exact ⟨⟨(show L j = _ from e 0) ▸ col_of l q.2 h.1 (c.2.1 ▸ y), this.1⟩, congrArg _ this.2.1, congrArg _ this.2.2⟩
omit l
/-- The columns of all trees are honest; strata and depths are the shape's -/
theorem colsW {w : Shw} (k : w.ok) (r : w.s.R ≤ 2 ^ w.l0.R) {t} (o) : let y := trW (NodeText.sp w.s d) ky rr sd g w.s.As (lq w.l0) (w.ls.map lq) t; y.2 = true →
    ColsW ⟨rt, fun l => bv (rr l), bv sd, bv g⟩ w (fun a i => (t a i).toBitVec) (fun l X => ml ((y.1.getD l o).L X)) ∧ ∀ j < w.ls.length + 2, (y.1.getD j o).t = (w.sh 0).t j ∧ (y.1.getD j o).d = (w.sh 0).d j := by
  intro y h
  have q := dm_eq (d := d) k.2.1; have z := k.1.2.2.1
  have n : np (wd0 (NodeText.sp w.s d) (lq w.l0)) = (w.l0.t * 2 ^ w.l0.d + 2 ^ w.l0.m) * 2 ^ 0 + w.s.t1 * 2 ^ w.s.d1 + 2 ^ _ + 2 ^ (w.s.mm + w.s.mq) := rfl
  simp only [y, trW, q.1, Bool.and_eq_true, decide_eq_true_eq] at h
  have l : np _ ≤ 2 ^ 24 := Array.size_ofFn.symm.trans_le h.1
  have := trs_ok l (rt := rt) ⟨z.1, z.2.1, z.2.2.2.1⟩ (n ▸ Nat.add_le_add_right ((Nat.le_add_left ..).trans (Nat.le_add_right ..)) _) (L := fun l X => ml ((y.1.getD l o).L X)) o _ _ 1 _ (fun i => mle (Rn w.l0.R (dE (bv (rr 0)))) fun a => ek (tb0 w (fun a i => (t a i).toBitVec) a i)) k.2.1 h.2
    (fun i v => (fold_eq r v).trans (congrArg _ (funext fun a => by simp only [trunc, tb0, v, and_true, ProductDecider.φ_kf, apply_ite ek, show ek 0 = 0 from HiddenFolds.ek_0]))) fun i => by rw [add_comm, ← q.1]; rfl
  simp only [y, trW, q.1] at this ⊢
  refine ⟨⟨fun X u a v => (trG_eq l q.2 (by rw [n, add_assoc, add_assoc]; exact le_add_right (by omega)) v).trans (HiddenFolds.cmb_ev ..).symm, this.1⟩, fun j v => ?_⟩
  cases j; exact ⟨rfl, rfl⟩
  have e := congrArg List.length this.2.1
  simp only [Shw.sh, List.map_cons, List.cons_append, List.getD_cons_succ, ← this.2]; simp at e; simp [e, Nat.lt_of_succ_lt_succ v]
#print axioms colsW
end RecursiveGate.HonestCodewords
