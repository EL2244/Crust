import Sylvanite.Spec.Lemmas.Math.Nizk.CubeMore
import Sylvanite.Spec.Lemmas.Math.Nizk.Decs
/-!
`TailA` facts: degree bounds on row polynomials, challenges and messages of transcript prefixes, the sumcheck cube sum
and fold, and the messages of an honest transcript.
-/
set_option linter.unusedSectionVars false
open Polynomial Finset
namespace Sylvanite.Nizk

namespace TailA

theorem getD_take {α} (xs : List α) {i j : ℕ} (h : j < i) (d : α) :
    (xs.take i).getD j d = xs.getD j d := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getLastD_take {α} {xs : List α} {i : ℕ} (h : i < xs.length) (d : α) :
    (xs.take (i + 1)).getLastD d = xs[i] := by
  rw [List.take_succ_eq_append_getElem h, List.getLastD_concat]

variable {F K St X : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [DecidableEq K]
  [Inhabited X] {m k l η e nz : ℕ} (T : TailA F K St X m k l η e nz)

theorem comb_repr (u : K) : T.comb (fun t => T.basis.repr u t) = u := T.basis.sum_repr u

theorem repr_comb (u : Fin e → F) (t : Fin e) : T.basis.repr (T.comb u) t = u t := by
  simp [comb, Finsupp.single_apply]

theorem natDegree_rowW (W : Fin m → Fin k → F) (ρ : Polys F m l) (i : Fin m) :
    (rowW W ρ i).natDegree ≤ k + l := by
  refine natDegree_add_le_of_degree_le ?_ (natDegree_mul_le.trans ?_)
  · rw [natDegree_le_iff_coeff_eq_zero]
    exact fun j hj => ofFn_coeff_eq_zero_of_ge _ (by omega)
  · exact Nat.add_le_add (natDegree_X_pow_le k) (ofFn_natDegree_le _)

theorem coeff_rowW (W : Fin m → Fin k → F) (ρ : Polys F m l) (i : Fin m) (c : Fin k) :
    (rowW W ρ i).coeff c = W i c := by
  simp [rowW, coeff_X_pow_mul', ofFn_coeff_eq_val_of_lt _ c.2]

theorem natDegree_rows (W : Fin m → Fin k → F) (c : Coins F K m k l η) (r : Row m e) :
    (T.rows W c r).natDegree ≤ k + l := by
  rcases r with (i | t) | t
  · exact natDegree_rowW ..
  · exact ofFn_natDegree_le _
  · exact ofFn_natDegree_le _

theorem U₀_add_U₁ (c : Coins F K m k l η) : (U₀ c).coeff 0 + (U₁ c).coeff 1 = 0 := by
  rw [U₀, ofFn_coeff_eq_val_of_lt _ (Nat.succ_pos _)]
  simp

/-! ### Prefixes -/

theorem length_chalr (xs : List X) : (T.chalr xs).length = xs.length - 3 := by simp [chalr]

theorem chalr_take (xs : List X) (j : ℕ) : T.chalr (xs.take (j + 3)) = (T.chalr xs).take j := by
  simp [chalr, List.drop_take, List.map_take]

theorem chalr_getElem {xs : List X} {j : ℕ} (h : j + 3 < xs.length) :
    (T.chalr xs).getD j 0 = (T.decr xs[j + 3]).getD 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [length_chalr]; omega)]
  simp [chalr, Nat.add_comm]

theorem chalΓ_take (xs : List X) {i : ℕ} (h : 0 < i) : T.chalΓ (xs.take i) = T.chalΓ xs := by
  rw [chalΓ, getD_take _ h, chalΓ]

theorem chalγ_take (xs : List X) {i : ℕ} (h : 2 < i) : T.chalγ (xs.take i) = T.chalγ xs := by
  rw [chalγ, getD_take _ h, chalγ]

theorem getC_take {d} (ms : List (Msg F K d η nz)) {i : ℕ} (h : 0 < i) :
    getC (ms.take i) = getC ms := by simp [getC, h]

theorem getZ_take {d} (ms : List (Msg F K d η nz)) {i : ℕ} (h : 1 < i) :
    getZ (ms.take i) = getZ ms := by simp [getZ, h]

theorem getS_take {d} (ms : List (Msg F K d η nz)) {i j : ℕ} (h : 2 + j < i) :
    getS (ms.take i) j = getS ms j := by simp [getS, h]

theorem claim_take (t : K) (ms : List (Msg F K (k + l) η nz)) (rs : List K) {i i' j : ℕ}
    (h : 2 + j ≤ i) (h' : j ≤ i') : claim t (ms.take i) (rs.take i') j = claim t ms rs j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [claim, claim, ih (by omega) (by omega), getS_take _ (by omega), getD_take _ (by omega)]

theorem take_succ_getD {rs : List K} {j : ℕ} (h : j < rs.length) :
    rs.take (j + 1) = rs.take j ++ [rs.getD j 0] := by
  rw [List.take_succ_eq_append_getElem h, List.getD_eq_getElem _ _ h]

/-- The test of a sumcheck round. -/
theorem ok_r {st ms} {xs : List X} {j : ℕ} (h : j + 3 < xs.length)
    (hok : T.ok st ms (xs.take (j + 3 + 1)) = true) :
    ∃ r, T.decr xs[j + 3] = some r ∧ r ≠ 0 ∧ r ≠ 1 := by
  have hl : (xs.take (j + 3 + 1)).length = j + 4 := by simp; omega
  simp only [ok, hl, getLastD_take h] at hok
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hok
  split at hok
  · exact ⟨_, ‹_›, by simpa using hok⟩
  · cases hok

theorem chalr_ne {st} {ms : ℕ → List (Msg F K (k + l) η nz)} {xs : List X}
    (hok : ∀ i < xs.length, T.ok st (ms i) (xs.take (i + 1)) = true) :
    ∀ r ∈ T.chalr xs, r ≠ 0 ∧ r ≠ 1 := by
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  have hj' : j + 3 < xs.length := by rw [length_chalr] at hj; omega
  obtain ⟨r, h1, h2⟩ := T.ok_r hj' (hok _ hj')
  rwa [← List.getD_eq_getElem _ 0 hj, T.chalr_getElem hj', h1]

section
variable (hμ : 1 ≤ T.μ) (hm : m + 2 * T.μ ≤ 2 ^ T.μ)
include hμ hm

/-- The sum over the cube is the target of the true projection plus `U₀[0] + U₁[1]`. -/
theorem cubeSum_form (hk : 2 * T.μ ≤ k) (st : St) (x : X) (γ : Fin nz → K) (P : Fin m → F[X])
    (u₀ u₁ : K[X]) :
    cubeSum T.μ (tabA T.μ (T.formA st x γ)) (tabW T.μ P u₀ u₁) [] =
      T.formT st x γ (T.front.proj st x fun i c => (P i).coeff c) + (u₀.coeff 0 + u₁.coeff 1) := by
  rw [cubeSum_nil hμ hm hk, add_assoc]
  congr 1
  simp only [dot, formA, formT, Front.proj, add_sub_cancel_right, map_sum, map_mul, coeff_map,
    mul_sum, sum_mul, mul_assoc]
  rw [sum_comm (s := (univ : Finset (Fin nz)))]
  exact sum_congr rfl fun i _ => sum_comm

theorem natDegree_foldAll {rs : List K} (h : rs.length = T.μ) {P : Fin m → F[X]} {u₀ u₁ : K[X]}
    {d : ℕ} (hP : ∀ i, (P i).natDegree ≤ d) (h₀ : u₀.natDegree ≤ d) (h₁ : u₁.natDegree ≤ d) :
    (foldAll T.μ rs (tabW T.μ P u₀ u₁) 0).natDegree ≤ d := by
  rw [foldAll_tabW hμ hm h]
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_) ?_) ?_ <;>
    refine (natDegree_smul_le _ _).trans ?_
  exacts [natDegree_map_le.trans (hP i), h₀, h₁]

theorem eval_foldAll {rs : List K} (h : rs.length = T.μ) (P : Fin m → F[X]) (u₀ u₁ : K[X])
    (x : F) : (foldAll T.μ rs (tabW T.μ P u₀ u₁) 0).eval (algebraMap F K x) =
      ∑ r : Fin m, eqv T.μ rs (slot T.μ r) * algebraMap F K ((P r).eval x)
        + eqv T.μ rs 0 * u₀.eval (algebraMap F K x)
        + eqv T.μ rs (2 ^ T.μ - 1) * u₁.eval (algebraMap F K x) := by
  rw [foldAll_tabW hμ hm h]
  simp [eval_finsetSum, eval_map_algebraMap, aeval_algebraMap_apply]

end

theorem transcript_getElem? (st W c) {xs : List X} {i : ℕ} (h : i < xs.length) :
    (T.iop.transcript st W c xs)[i]? = some (T.msg st W c (xs.take (i + 1))) := by
  simp [Iop.transcript, h, iop]

section Honest
variable (st : St) (W : Fin m → Fin k → F) (c : Coins F K m k l η) {xs : List X}
  (hl : xs.length = T.μ + 3)
include hl

theorem getC_transcript :
    getC (T.iop.transcript st W c xs) = degMsg (T.chalΓ xs) (T.rows W c) c.M := by
  have : (xs.take 1).length = 1 := by simp; omega
  simp [getC, T.transcript_getElem? st W c (show 0 < xs.length by omega), msg, this, chalΓ_take]

theorem getZ_transcript :
    getZ (T.iop.transcript st W c xs) = T.front.proj st (xs.getD 1 default) W := by
  have : (xs.take 2).length = 2 := by simp; omega
  simp only [getZ, T.transcript_getElem? st W c (show 1 < xs.length by omega), msg, this,
    getD_take xs (show 1 < 1 + 1 by omega)]
  simp

theorem getS_transcript {j : ℕ} (hj : j < T.μ) :
    getS (T.iop.transcript st W c xs) j =
      roundMsg T.μ (tabA T.μ (T.formA st (xs.getD 1 default) (T.chalγ xs)))
        (tabW T.μ (rowW W c.ρ) (U₀ c) (U₁ c)) ((T.chalr xs).take j) := by
  have : (xs.take (j + 3)).length = j + 3 := by simp; omega
  simp only [getS, T.transcript_getElem? st W c (show 2 + j < xs.length by omega), msg,
    show 2 + j + 1 = j + 3 by omega, this, getD_take xs (show 1 < j + 3 by omega), chalr_take,
    T.chalγ_take xs (show 2 < j + 3 by omega)]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem getV_transcript :
    getV T.μ (T.iop.transcript st W c xs) =
      toFn _ (foldAll T.μ (T.chalr xs) (tabW T.μ (rowW W c.ρ) (U₀ c) (U₁ c)) 0) := by
  simp only [getV, T.transcript_getElem? st W c (show 2 + T.μ < xs.length by omega), msg,
    List.take_of_length_le (show xs.length ≤ 2 + T.μ + 1 by omega), hl]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end Honest

end TailA
end Sylvanite.Nizk
