import IncrementalProofs.GeneralInduction
import IncrementalProofs.ShearDepthSize
import IncrementalProofs.TensorWeight
/-! Streamability with depth and size for the concrete system. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K] [CharP K 2] {n s : ℕ}

theorem tensTh_of {lam : ℕ} : ∀ j n (th : Th K lam j n), ThT j n th → TensTh j n th
  | 0, _, _, h => h
  | j+1, n, th, h => tensTh_of j (n+1) th h

/-- 2^a* -/
noncomputable def parNK (k lam l : ℕ) := 2 ^ bits lam (parA k lam l + 1)
/-- L Del, D+2 ≤ 2^a* -/
theorem parNK_ge {k lam l : ℕ} (hk : 6 ≤ k) (hlam : 1 ≤ lam) :
    parD k lam l + 2 ≤ parNK k lam l ∧ 2 ^ lam * 2 ^ parLg k lam l ≤ parNK k lam l := by
  have h := parA_spec k l hlam
  have h4 : (parE k lam l + 1) ^ 4 ≤ parNK k lam l := by
    rw [parNK, bits_eq, show 4 = 2 + 2 from rfl, pow_add]
    refine (Nat.mul_le_mul h h).trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : 2 ≤ 2 ^ lam := Nat.pow_le_pow_right (n := 2) (by norm_num) hlam
  have e1 : k * 2 ^ lam ≤ parE k lam l := Nat.le_add_right _ _
  have e2 : l ≤ parE k lam l := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_add_left _ _)
  have e3 : 6 * 2 ^ lam ≤ parE k lam l := (Nat.mul_le_mul_right _ hk).trans e1
  have e4 : lam ≤ parE k lam l := by have := Nat.lt_two_pow_self (n := lam); omega
  have e5 : Nat.log 2 (4 * k) ≤ parE k lam l := by
    have : Nat.log 2 (4 * k) < 2 * k + 1 := Nat.log_lt_of_lt_pow (by omega) (by
      have := Nat.lt_two_pow_self (n := 2 * k); rw [pow_succ]; omega)
    nlinarith
  have e6 : 2 ^ parLg k lam l ≤ 2 * (2 * 2 ^ lam * parE k lam l) := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * 2 ^ lam * parE k lam l) (by nlinarith)
    unfold parLg
    rcases hc : Nat.clog 2 (2 * 2 ^ lam * parE k lam l) with _ | c
    · nlinarith
    · rw [hc] at this; simp only [Nat.pred_succ] at this; rw [pow_succ]; omega
  refine ⟨le_trans ?_ h4, le_trans ?_ h4⟩
  · have : parD k lam l ≤ parE k lam l * parE k lam l * parE k lam l ^ 2 := by unfold parD; gcongr
    generalize parE k lam l = e at *
    have : 1 ≤ e := by omega
    nlinarith [Nat.zero_le (e^3), Nat.zero_le (e^2)]
  · refine (Nat.mul_le_mul_left _ e6).trans ?_
    generalize parE k lam l = e at *
    generalize 2 ^ lam = L at *
    have a : 2 * L ≤ e := by omega
    have b : L * (2 * (2 * L * e)) ≤ e * e * e := by
      have := Nat.mul_le_mul_right e (Nat.mul_le_mul a a); nlinarith
    nlinarith [Nat.zero_le (e^4), Nat.zero_le (e^3), Nat.zero_le (e^2)]

variable {k lam l : ℕ} (hk : 6 ≤ k) (hlam : 1 ≤ lam) {g : ℕ → K}
  (hg : LinearIndependent (ZMod 2) (fun i : Fin (l * lam) => g i))
  (hK : 2 ^ k * (parD k lam l + 2 ^ parLg k lam l + 2) ≤ Fintype.card K) (C : Circ n s)
include hk hlam hg hK
theorem sysI_hx {j : ℕ} (hj : j ≤ l) :
    (sysI k lam l g C).HX j (2 * cI (4*k)) (skI K k lam l) (parNK k lam l) where
  H := sysI_hyp hk hlam hg hK C
  hn := numI_eq
  hj := hj
  kap _ hn := sysI_kapX g k l C hn
  kinv _ hn := sysI_kinvX g k l C hn
  hx _ := sysI_hX g k l C
  hK := le_trans (le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 2)
    (Nat.le_mul_of_pos_left _ (by positivity))) hK
  n1 := (parNK_ge hk hlam).1
  n2 := le_rfl
  n3 := (parNK_ge hk hlam).2

/-- number of products in the weights -/
noncomputable def parSz (K : Type) [Field K] [Algebra (ZMod 2) K] (k lam l j : ℕ) :=
  (2 ^ lam + 1) * parNK k lam l *
    ((2 * bits lam j + 1) * l ^ 2 * skI K k lam l + skI K k lam l + 5 * bits lam j + 2)
/-- weights of depth (2l²+2) ceil(lglg 4k) + ceil(lg m) + 2 (= delS - 3 at j = l; the product
with the row and q~ add two layers), (L+1) 2^a* poly(M) products, (L+1) 2^a* terms -/
theorem sysI_famX {j : ℕ} (hj : j ≤ l) {I : Type} (c : I → Fin s → K) (w : Option (Ten K (bits lam j))) :
    Fam (StrmX K C.qt (fun i (t : Fin (bits lam j) → Bool) =>
        ((1:K), C.FK^[num t] (c i), C.FK^[num t + 1] (c i)))
        ((2 * l ^ 2 + 2) * cI (4*k) + Nat.clog 2 (bits lam j) + 2) (parSz K k lam l j)
        ((2 ^ lam + 1) * parNK k lam l)) (fun _ => True)
      fun i => (sysI k lam l g C).rootT j (w.map fun w =>
        (tw w, ∑ t, tw w t • (C.FK^[num t] (c i), C.FK^[num t + 1] (c i))))
        (c i, C.FK^[(2 ^ lam) ^ j] (c i)) := by
  have := Sys.rootT_famX (sysI_hx hk hlam hg hK C hj) c (w.map tw) fun w' e => by
    cases w <;> cases e
    exact tensTh_of _ _ _ (Sys.thT_thB (S := sysI k lam l g C) numI_eq j _)
  rw [show (2 * l ^ 2 + 2) * cI (4*k) = (l ^ 2 + 1) * (2 * cI (4*k)) by ring]
  cases w <;> exact this
#print axioms parNK_ge
#print axioms sysI_famX
end IncrementalProofs
