import MoulinMajority.Proof.AlgJudgeSolve
noncomputable section
namespace MoulinMajority.Judge
open Classical Finset Polynomial
variable {K : Type} [Field K]

def basisPoly (xs : List K) (a : K) : K[X] := (xs.filter (· ≠ a)).foldl (fun c b => C (a - b)⁻¹ * ((X - C b) * c)) 1
def coefficients (pts : List (K × K)) : K[X] := (pts.map fun p => C p.2 * basisPoly (pts.map Prod.fst) p.1).sum
def misses (c : K[X]) (pts : List (K × K)) : ℕ := (pts.filter fun p => c.eval p.1 ≠ p.2).length
def bwRow (f e : ℕ) (x y : K) : Row K := fun c =>
  if c < f + e + 1 then x ^ c else if c < f + 2 * e + 1 then -y * x ^ (c - (f + e + 1))
  else if c = f + 2 * e + 1 then y * x ^ e else 0
def decodePoints (pts : List (K × K)) (f : ℕ) : Option K[X] :=
  if pts.length < f + 1 then none else
  let e := (pts.length - f - 1) / 2
  match solve (f + 2 * e + 1) (pts.map fun p => bwRow f e p.1 p.2) with
  | none => none
  | some found =>
    let locator : K[X] := X ^ e + ∑ r ∈ range e, C (found (f + e + 1 + r)) * X ^ r
    let c := coefficients ((pts.filter fun p => locator.eval p.1 ≠ 0).take (f + 1))
    if misses c pts ≤ e then some c else none

theorem eq_of_agree {ι : Type} {T : Finset ι} {x : ι → K} (hx : Set.InjOn x T) {A B : K[X]} {f : ℕ} (hA : A.natDegree ≤ f)
    (hB : B.natDegree ≤ f) (hT : f + 1 ≤ #T) (h : ∀ j ∈ T, A.eval (x j) = B.eval (x j)) : A = B := by
  refine eq_of_degree_sub_lt_of_eval_finset_eq (T.image x) ?_ ?_
  · rw [card_image_of_injOn hx]
    calc (A - B).degree ≤ f := (degree_sub_le _ _).trans (max_le (degree_le_of_natDegree_le hA) (degree_le_of_natDegree_le hB))
      _ < (#T : WithBot ℕ) := by exact_mod_cast (by omega : f < #T)
  · intro y hy; obtain ⟨j, hj, rfl⟩ := mem_image.1 hy; exact h j hj
theorem foldl_natDegree (a : K) : ∀ (l : List K) (c : K[X]),
    (l.foldl (fun c b => C (a - b)⁻¹ * ((X - C b) * c)) c).natDegree ≤ c.natDegree + l.length
  | [], c => by simp
  | b :: l, c => by
    refine (foldl_natDegree a l _).trans ?_
    have h1 := natDegree_C_mul_le (a - b)⁻¹ ((X - C b) * c)
    have h2 := natDegree_mul_le (p := X - C b) (q := c)
    rw [natDegree_X_sub_C] at h2
    simp only [List.length_cons]; omega
theorem foldl_eval (a x : K) : ∀ (l : List K) (c : K[X]),
    (l.foldl (fun c b => C (a - b)⁻¹ * ((X - C b) * c)) c).eval x = c.eval x * (l.map fun b => (a - b)⁻¹ * (x - b)).prod
  | [], c => by simp
  | b :: l, c => by
    rw [List.foldl_cons, foldl_eval a x l, List.map_cons, List.prod_cons]
    simp only [eval_mul, eval_C, eval_sub, eval_X]; ring
theorem basisPoly_natDegree {xs : List K} {a : K} (ha : a ∈ xs) : (basisPoly xs a).natDegree ≤ xs.length - 1 := by
  have h1 := foldl_natDegree a (xs.filter (· ≠ a)) 1
  have h2 : (xs.filter (· ≠ a)).length < xs.length := List.length_filter_lt_length_iff_exists.2 ⟨a, ha, by simp⟩
  rw [natDegree_one] at h1
  unfold basisPoly; omega
theorem basisPoly_self (xs : List K) (a : K) : (basisPoly xs a).eval a = 1 := by
  rw [basisPoly, foldl_eval, eval_one, one_mul]
  exact List.prod_eq_one fun z hz => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    have : a - b ≠ 0 := sub_ne_zero.2 (Ne.symm (by simpa using (List.mem_filter.1 hb).2))
    exact inv_mul_cancel₀ this
theorem basisPoly_other {xs : List K} {a b : K} (hb : b ∈ xs) (hab : b ≠ a) : (basisPoly xs a).eval b = 0 := by
  rw [basisPoly, foldl_eval, eval_one, one_mul]
  exact List.prod_eq_zero (List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simpa using hab⟩, by simp⟩)
theorem list_sum_natDegree (d : ℕ) : ∀ (l : List K[X]), (∀ p ∈ l, p.natDegree ≤ d) → l.sum.natDegree ≤ d
  | [], _ => by simp
  | p :: l, h => by
    rw [List.sum_cons]
    exact (natDegree_add_le _ _).trans (max_le (h p (by simp)) (list_sum_natDegree d l fun q hq => h q (by simp [hq])))
theorem coefficients_natDegree (pts : List (K × K)) : (coefficients pts).natDegree ≤ pts.length - 1 := by
  refine list_sum_natDegree _ _ fun q hq => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  refine (natDegree_C_mul_le _ _).trans ?_
  have := basisPoly_natDegree (List.mem_map_of_mem (f := Prod.fst) hp)
  rwa [List.length_map] at this
theorem coefficients_eval {pts : List (K × K)} (hx : (pts.map Prod.fst).Nodup) {q : K × K} (hq : q ∈ pts) :
    (coefficients pts).eval q.1 = q.2 := by
  have hnd : pts.Nodup := List.Nodup.of_map _ hx
  rw [coefficients, ← coe_evalRingHom, map_list_sum, List.map_map, ← List.sum_toFinset _ hnd,
    sum_eq_single q (fun p hp hpq => ?_) (fun h => absurd (List.mem_toFinset.2 hq) h)]
  · simp [basisPoly_self]
  · have hp' := List.mem_toFinset.1 hp
    have hne : q.1 ≠ p.1 := fun e => hpq (List.inj_on_of_nodup_map hx hp' hq e.symm)
    simp [basisPoly_other (List.mem_map_of_mem (f := Prod.fst) hq) hne]
theorem misses_eq {pts : List (K × K)} (hnd : pts.Nodup) (c : K[X]) :
    misses c pts = #(pts.toFinset.filter fun p => c.eval p.1 ≠ p.2) := by
  unfold misses; rw [← List.toFinset_card_of_nodup (hnd.filter _)]; congr 1; ext p; simp
theorem within_unique {pts : List (K × K)} (hx : (pts.map Prod.fst).Nodup) {f : ℕ} (hn : f + 1 ≤ pts.length)
    {A B : K[X]} (hA : A.natDegree ≤ f) (hB : B.natDegree ≤ f) (heA : misses A pts ≤ (pts.length - f - 1) / 2)
    (heB : misses B pts ≤ (pts.length - f - 1) / 2) : A = B := by
  have hnd : pts.Nodup := List.Nodup.of_map _ hx
  rw [misses_eq hnd] at heA heB
  have hinj : Set.InjOn Prod.fst (pts.toFinset : Set (K × K)) := fun p hp q hq e =>
    List.inj_on_of_nodup_map hx (List.mem_toFinset.1 hp) (List.mem_toFinset.1 hq) e
  have hcov : pts.toFinset ⊆ (pts.toFinset.filter fun p => A.eval p.1 = p.2 ∧ B.eval p.1 = p.2) ∪
      (pts.toFinset.filter fun p => A.eval p.1 ≠ p.2) ∪ (pts.toFinset.filter fun p => B.eval p.1 ≠ p.2) := fun p hp => by
    by_cases ha : A.eval p.1 = p.2 <;> by_cases hb : B.eval p.1 = p.2 <;> simp [hp, ha, hb]
  have hcard := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [List.toFinset_card_of_nodup hnd] at hcard
  refine eq_of_agree (T := pts.toFinset.filter fun p => A.eval p.1 = p.2 ∧ B.eval p.1 = p.2)
    (hinj.mono (coe_subset.2 (filter_subset _ _))) hA hB ?_ fun p hp => ?_
  · rw [Nat.le_div_iff_mul_le two_pos] at heA heB; omega
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp; rw [h1, h2]
def qOf (f e : ℕ) (z : ℕ → K) : K[X] := ∑ c ∈ range (f + e + 1), C (z c) * X ^ c
def locOf (f e : ℕ) (z : ℕ → K) : K[X] := X ^ e + ∑ r ∈ range e, C (z (f + e + 1 + r)) * X ^ r
theorem row_solves (f e : ℕ) (z : ℕ → K) (x y : K) :
    Solves (f + 2 * e + 1) z (bwRow f e x y) ↔ (qOf f e z).eval x = y * (locOf f e z).eval x := by
  have hN : f + 2 * e + 1 = (f + e + 1) + e := by ring
  unfold Solves
  rw [hN, sum_range_add]
  have h1 : ∑ c ∈ range (f + e + 1), bwRow f e x y c * z c = (qOf f e z).eval x := by
    rw [qOf, eval_finsetSum]; refine sum_congr rfl fun c hc => ?_
    rw [bwRow, if_pos (mem_range.1 hc), eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  have h2 : ∑ r ∈ range e, bwRow f e x y (f + e + 1 + r) * z (f + e + 1 + r) =
      -y * ∑ r ∈ range e, z (f + e + 1 + r) * x ^ r := by
    rw [mul_sum]; refine sum_congr rfl fun r hr => ?_
    have := mem_range.1 hr
    rw [bwRow, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; ring
  have h3 : bwRow f e x y (f + e + 1 + e) = y * x ^ e := by
    rw [bwRow, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have h4 : (locOf f e z).eval x = x ^ e + ∑ r ∈ range e, z (f + e + 1 + r) * x ^ r := by
    simp [locOf, eval_finsetSum]
  rw [h1, h2, h3, h4]
  constructor <;> intro h <;> linear_combination h
theorem low_degree (e : ℕ) (a : ℕ → K) : (∑ r ∈ range e, C (a r) * X ^ r).degree < (e : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]; intro m hm
  rw [finsetSum_coeff]; refine sum_eq_zero fun r hr => ?_
  rw [coeff_C_mul_X_pow, if_neg (by have := mem_range.1 hr; omega)]
theorem locOf_monic (f e : ℕ) (z : ℕ → K) : (locOf f e z).Monic ∧ (locOf f e z).natDegree = e := by
  have h := low_degree e fun r => z (f + e + 1 + r)
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [locOf, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
theorem qOf_natDegree (f e : ℕ) (z : ℕ → K) : (qOf f e z).natDegree ≤ f + e :=
  natDegree_sum_le_of_forall_le _ _ fun c hc => (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hc; omega)
theorem sum_coeff (p : K[X]) {n : ℕ} (hn : p.natDegree < n) : ∑ c ∈ range n, C (p.coeff c) * X ^ c = p := by
  conv_rhs => rw [as_sum_range' p n hn]
  exact sum_congr rfl fun c _ => C_mul_X_pow_eq_monomial
theorem decode_eq {pts : List (K × K)} (hx : (pts.map Prod.fst).Nodup) {f : ℕ} (hn : f + 1 ≤ pts.length) {A : K[X]}
    (hA : A.natDegree ≤ f) (he : misses A pts ≤ (pts.length - f - 1) / 2) : decodePoints pts f = some A := by
  have hnd : pts.Nodup := List.Nodup.of_map _ hx
  have hinj : Set.InjOn Prod.fst (pts.toFinset : Set (K × K)) := fun p hp q hq e =>
    List.inj_on_of_nodup_map hx (List.mem_toFinset.1 hp) (List.mem_toFinset.1 hq) e
  set e := (pts.length - f - 1) / 2 with he_def
  have h2e : 2 * e + f + 1 ≤ pts.length := by omega
  rw [misses_eq hnd] at he
  simp only [ne_eq] at he
  set Err := pts.toFinset.filter fun p => ¬ A.eval p.1 = p.2
  have hpm : (∏ p ∈ Err, (X - C p.1)).Monic := monic_prod_of_monic _ _ fun p _ => monic_X_sub_C p.1
  set E0 : K[X] := (∏ p ∈ Err, (X - C p.1)) * X ^ (e - #Err)
  have hE0m : E0.Monic := hpm.mul (monic_X_pow _)
  have hE0d : E0.natDegree = e := by
    rw [hpm.natDegree_mul (monic_X_pow _), natDegree_prod_of_monic _ _ fun p _ => monic_X_sub_C p.1]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, natDegree_X_pow]; omega
  have hE0z : ∀ p ∈ Err, E0.eval p.1 = 0 := fun p hp => by
    rw [eval_mul, eval_prod, prod_eq_zero hp (by simp), zero_mul]
  let z0 : ℕ → K := fun c => if c < f + e + 1 then (A * E0).coeff c else E0.coeff (c - (f + e + 1))
  have hq0 : qOf f e z0 = A * E0 := by
    rw [← sum_coeff (A * E0) (n := f + e + 1) ((natDegree_mul_le).trans_lt (by omega))]
    exact sum_congr rfl fun c hc => by simp only [z0, if_pos (mem_range.1 hc)]
  have hl0 : locOf f e z0 = E0 := by
    conv_rhs => rw [← sum_coeff E0 (n := e + 1) (by omega), sum_range_succ, ← hE0d, hE0m.coeff_natDegree, hE0d, C_1, one_mul]
    rw [locOf, add_comm]
    exact congrArg (· + X ^ e) (sum_congr rfl fun r _ => by simp only [z0, if_neg (by omega : ¬ f + e + 1 + r < f + e + 1), Nat.add_sub_cancel_left])
  have hsol : ∃ z, ∀ row ∈ pts.map (fun p => bwRow f e p.1 p.2), Solves (f + 2 * e + 1) z row := ⟨z0, fun row hrow => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hrow
    rw [row_solves, hq0, hl0, eval_mul]
    by_cases hA' : A.eval p.1 = p.2
    · rw [hA']
    · rw [hE0z p (mem_filter.2 ⟨List.mem_toFinset.2 hp, hA'⟩), mul_zero, mul_zero]⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (solve_complete hsol)
  have hrel : ∀ p ∈ pts, (qOf f e z).eval p.1 = p.2 * (locOf f e z).eval p.1 := fun p hp =>
    (row_solves f e z p.1 p.2).1 (solve_sound hz _ (List.mem_map.2 ⟨p, hp, rfl⟩))
  obtain ⟨hEm, hEd⟩ := locOf_monic f e z
  have hQA : qOf f e z = A * locOf f e z := by
    have hsplit : #(pts.toFinset.filter fun p => A.eval p.1 = p.2) + #Err = pts.length := by
      rw [← List.toFinset_card_of_nodup hnd]; exact card_filter_add_card_filter_not _
    refine eq_of_agree (T := pts.toFinset.filter fun p => A.eval p.1 = p.2)
      (hinj.mono (coe_subset.2 (filter_subset _ _))) (qOf_natDegree f e z)
      ((natDegree_mul_le).trans (by omega)) (by omega) fun p hp => ?_
    obtain ⟨hp', hA'⟩ := mem_filter.1 hp
    rw [hrel p (List.mem_toFinset.1 hp'), eval_mul, hA']
  have hbad : (pts.filter fun p : K × K => decide ((locOf f e z).eval p.1 = 0)).length ≤ e := by
    have hsub := (List.filter_sublist (p := fun p : K × K => decide ((locOf f e z).eval p.1 = 0)) (l := pts)).map Prod.fst
    have hndb := hx.sublist hsub
    rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hndb]
    refine (card_le_card fun a ha => ?_).trans (((Multiset.toFinset_card_le _).trans (card_roots' _)).trans hEd.le)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    have := (List.mem_filter.1 hp).2
    simp only [decide_eq_true_eq] at this
    exact Multiset.mem_toFinset.2 ((mem_roots hEm.ne_zero).2 this)
  have hgood := List.length_eq_length_filter_add (l := pts) fun p : K × K => decide ((locOf f e z).eval p.1 ≠ 0)
  have hnot : (fun p : K × K => !decide ((locOf f e z).eval p.1 ≠ 0)) = fun p => decide ((locOf f e z).eval p.1 = 0) := by
    funext p; simp
  rw [hnot] at hgood
  have hkept : ∀ p ∈ (pts.filter fun p => decide ((locOf f e z).eval p.1 ≠ 0)).take (f + 1), A.eval p.1 = p.2 := fun p hp => by
    obtain ⟨hpts, hne⟩ := List.mem_filter.1 (List.mem_of_mem_take hp)
    have h := hrel p hpts
    rw [hQA, eval_mul] at h
    exact mul_right_cancel₀ (by simpa using hne) h
  have hxk : (((pts.filter fun p => decide ((locOf f e z).eval p.1 ≠ 0)).take (f + 1)).map Prod.fst).Nodup :=
    hx.sublist (((List.take_sublist _ _).trans List.filter_sublist).map _)
  have hlen : ((pts.filter fun p => decide ((locOf f e z).eval p.1 ≠ 0)).take (f + 1)).length = f + 1 := by
    rw [List.length_take]; omega
  have hc : coefficients ((pts.filter fun p => decide ((locOf f e z).eval p.1 ≠ 0)).take (f + 1)) = A := by
    refine eq_of_agree (T := ((pts.filter fun p => decide ((locOf f e z).eval p.1 ≠ 0)).take (f + 1)).toFinset)
      (x := Prod.fst) (fun p hp q hq e => List.inj_on_of_nodup_map hxk (List.mem_toFinset.1 hp) (List.mem_toFinset.1 hq) e)
      ((coefficients_natDegree _).trans (by omega)) hA
      (by rw [List.toFinset_card_of_nodup (List.Nodup.of_map _ hxk), hlen]) fun p hp => ?_
    rw [coefficients_eval hxk (List.mem_toFinset.1 hp), hkept p (List.mem_toFinset.1 hp)]
  unfold decodePoints
  rw [if_neg (by omega)]
  dsimp only
  rw [hz]
  dsimp only
  rw [show X ^ e + ∑ r ∈ range e, C (z (f + e + 1 + r)) * X ^ r = locOf f e z from rfl, hc,
    if_pos (by rw [misses_eq hnd]; simpa only [ne_eq] using he)]
end MoulinMajority.Judge
