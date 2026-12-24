import Graupel.Statement.Reductions.StoredShares
noncomputable section
namespace Graupel.Proof.Offsets
open Classical Finset Function Polynomial
variable {K M N ι : Type} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {n : ℕ}

theorem zero_of_roots (x : ι → K) (S : Finset ι) (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (x i - x j)) (p : K[X])
    (hd : p.natDegree < #S) (h0 : ∀ i ∈ S, p.eval (x i) = 0) : p = 0 := by
  induction S using Finset.induction_on generalizing p with
  | empty => simp at hd
  | insert a S ha ih =>
    have e : (Polynomial.X - C (x a)) * (p /ₘ (Polynomial.X - C (x a))) = p :=
      mul_divByMonic_eq_iff_isRoot.2 (h0 a (mem_insert_self ..))
    generalize p /ₘ (Polynomial.X - C (x a)) = q at e
    subst e
    by_cases hq : q = 0
    · rw [hq, mul_zero]
    have := Nontrivial.of_polynomial_ne hq
    rw [(monic_X_sub_C (x a)).natDegree_mul' hq, natDegree_X_sub_C, card_insert_of_notMem ha] at hd
    refine absurd (ih (fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) q (by omega) fun i hi => ?_) hq
    have u := h i (mem_insert_of_mem hi) a (mem_insert_self ..) fun e => ha (e ▸ hi)
    have z := h0 i (mem_insert_of_mem hi)
    rw [eval_mul, eval_sub, eval_X, eval_C] at z
    exact u.mul_right_eq_zero.1 z
theorem interpolate [DecidableEq ι] (x : ι → K) (S : Finset ι) (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (x i - x j)) (p : K[X])
    (hd : p.natDegree < #S) (a : K) : ∑ j ∈ S, weight x S a j * p.eval (x j) = p.eval a := by
  let L : K[X] := ∑ j ∈ S, (∏ k ∈ S.erase j, (Polynomial.X - C (x k)) * C (Ring.inverse (x j - x k))) * C (p.eval (x j))
  have ev (b : K) : L.eval b = ∑ j ∈ S, weight x S b j * p.eval (x j) := by
    simp only [L, weight, eval_finsetSum, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
  have deg : L.natDegree ≤ #S - 1 := natDegree_sum_le_of_forall_le _ _ fun j hj => by
    refine (natDegree_mul_C_le ..).trans ((natDegree_prod_le ..).trans ?_)
    rw [← card_erase_of_mem hj, card_eq_sum_ones]
    exact sum_le_sum fun k _ => (natDegree_mul_C_le ..).trans (natDegree_X_sub_C_le _)
  have z : L - p = 0 := zero_of_roots x S h _ ((natDegree_sub_le ..).trans_lt (max_lt (by omega) hd)) fun i hi => by
    rw [eval_sub, ev, sum_eq_single_of_mem i hi fun j _ hj => ?_, weight, prod_eq_one fun k hk => ?_, one_mul, sub_self]
    · exact Ring.mul_inverse_cancel _ (h i hi k (mem_of_mem_erase hk) (ne_of_mem_erase hk).symm)
    · rw [weight, prod_eq_zero (mem_erase.2 ⟨hj.symm, hi⟩) (by rw [sub_self, zero_mul]), zero_mul]
  rw [← ev, sub_eq_zero.1 z]

namespace Setting
variable {G : Setting K N n}
omit [AddCommGroup N] [Module K N] in
theorem away_degree (r : ℕ) : (G.away r).natDegree ≤ #(G.corrupt r) := by
  refine (natDegree_prod_le ..).trans ?_
  rw [card_eq_sum_ones]
  refine sum_le_sum fun k _ => (natDegree_sub_le ..).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le ..).trans natDegree_X_le
omit [AddCommGroup N] [Module K N] in
theorem away_zero (r : ℕ) : (G.away r).eval 0 = 1 := by simp [away, eval_prod]
omit [AddCommGroup N] [Module K N] in
theorem ell_eq (r : ℕ) (i : Fin n) : G.ell r i = ∏ k ∈ G.corrupt r, (1 - Ring.inverse (G.pt k) * G.pt i) := by
  simp [ell, away, eval_prod]
omit [AddCommGroup N] [Module K N] in
theorem Fits.ell_corrupt (h : G.Fits) {r : ℕ} {k : Fin n} (hk : k ∈ G.corrupt r) : G.ell r k = 0 := by
  rw [ell_eq]; exact prod_eq_zero hk (by rw [Ring.inverse_mul_cancel _ (h.unit k), sub_self])
omit [AddCommGroup N] [Module K N] in
theorem Fits.sum_lam (h : G.Fits) {r : ℕ} {S : Finset (Fin n)} (hS : G.Takes r S) : ∑ j ∈ S, G.lam S j * G.ell r j = 1 :=
  (interpolate G.pt S (fun i _ j _ => h.apart i j) (G.away r) (((away_degree r).trans_lt (h.few r)).trans_le hS.2) 0).trans
    (away_zero r)
omit [AddCommGroup N] [Module K N] in
theorem Fits.card_low (h : G.Fits) (r : ℕ) : #(G.corrupt r) ≤ #(G.low r) := by
  have a := h.few r
  have b : #(G.corrupt r) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have e : G.low r = ({i | i.val < G.t r - 1} : Finset (Fin n)) := by ext i; simp only [low, mem_filter, mem_univ, true_and]; omega
  rw [e, Fin.card_filter_val_lt]; omega
theorem Fits.through_add (h : G.Fits) (r : ℕ) (c d : M × N) {str str' : Fin n → M × N}
    (e : ∀ k ∈ G.low r, str' k = str k + G.ell r k • d) (i : Fin n) :
    G.through r (c + d) str' i = G.through r c str i + G.ell r i • d := by
  have one := interpolate (fun o : Option (Fin n) => o.elim 0 G.pt) (insertNone (G.low r)) (by
    rintro (_ | a) _ (_ | b) _ hne
    · exact absurd rfl hne
    · simpa using h.unit b
    · simpa using h.unit a
    · exact h.apart a b fun e => hne (congrArg some e)) (G.away r)
    (by rw [card_insertNone]; exact Nat.lt_succ_of_le ((away_degree r).trans (h.card_low r))) (G.pt i)
  rw [through, through, ell, ← one, sum_smul, ← sum_add_distrib]
  refine sum_congr rfl fun o ho => ?_
  rw [mul_smul, ← smul_add]
  rcases o with _ | k
  · simp [away_zero]
  · exact congrArg _ (e k (by simpa using ho))
omit [AddCommGroup N] [Module K N] in
theorem Fits.exists_head (h : G.Fits) {T : Task n} (hT : G.Takes T.source T.set) : ∃ j, G.Head T j := by
  have ne : (T.set \ G.corrupt T.source).Nonempty := sdiff_nonempty.2 fun e =>
    absurd ((h.few _).trans_le hT.2) (not_lt.2 (card_le_card e))
  exact ⟨_, isLeast_min' _ ne⟩
omit [CommRing K] [AddCommGroup N] [Module K N] in
theorem Head.mem {T : Task n} {j : Fin n} (h : G.Head T j) : j ∈ T.set ∧ j ∉ G.corrupt T.source := by simpa using h.1
omit [Module K N] in
theorem Fits.sum_head (h : G.Fits) {T : Task n} (hT : G.Takes T.source T.set) (φ : N) :
    ∑ j ∈ T.set, (if G.Head T j then φ else 0) = φ := by
  obtain ⟨j, hj⟩ := h.exists_head hT
  exact (sum_eq_single_of_mem j hj.mem.1 fun k _ hk => if_neg fun e : G.Head T k => hk (IsLeast.unique e hj)).trans (if_pos hj)
omit [AddCommGroup N] [Module K N] in
theorem Fits.share_add (h : G.Fits) (x : M) (a : Fin (G.t 0 - 1) → M) (i : Fin n) :
    x + ∑ k : Fin (G.t 0 - 1), G.pt i ^ (k.val + 1) • (a k + (G.away 0).coeff (k.val + 1) • x) =
      0 + ∑ k : Fin (G.t 0 - 1), G.pt i ^ (k.val + 1) • a k + G.ell 0 i • x := by
  have d : (G.away 0).natDegree < G.t 0 - 1 + 1 := by have := (away_degree 0).trans_lt (h.few 0); omega
  rw [ell, eval_eq_sum_range' d, sum_range_succ', ← Fin.sum_univ_eq_sum_range fun k => (G.away 0).coeff (k + 1) * G.pt i ^ (k + 1),
    coeff_zero_eq_eval_zero, away_zero]
  simp only [smul_add, sum_add_distrib, add_smul, sum_smul, smul_smul, mul_comm, pow_zero, mul_one, one_smul]
  abel
end Setting

theorem unit_small (k : ℕ) (h0 : 0 < k) (h : k ≤ 128) : IsUnit (k : ZMod Q) := by
  have all : ∀ k ∈ List.range 128, Nat.gcd (k + 1) Q = 1 := by decide +kernel
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h0
  exact (ZMod.isUnit_iff_coprime _ _).2 (all j (List.mem_range.2 h))
theorem meets : Meets := fun _ G hp room few => by
  refine ⟨fun i => hp i ▸ unit_small _ (by omega) (by omega), fun i j hne => ?_, room, few⟩
  have key (a b : Fin 128) (h : a.val < b.val) : IsUnit (G.pt b - G.pt a) := by
    rw [hp, hp, ← Nat.cast_sub (by omega)]; exact unit_small _ (by omega) (by omega)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact neg_sub (G.pt j) _ ▸ (key i j h).neg
  · exact key j i h
end Graupel.Proof.Offsets
