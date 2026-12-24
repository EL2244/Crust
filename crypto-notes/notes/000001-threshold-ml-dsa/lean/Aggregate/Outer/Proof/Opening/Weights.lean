import Aggregate.Outer.Proof.Opening.Defs

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

variable {E : Type} [Field E] [CharP E 2] {nz : ℕ} {om0 : (ℕ → E) → E}

namespace Weights

def Lin (g : E → E) : Prop := ∃ a c : E, ∀ r, g r = a + c * r

omit [CharP E 2] in
theorem lin_const (k : E) : Lin (fun _ : E => k) := ⟨k, 0, fun r => by ring⟩

omit [CharP E 2] in
theorem lin_id : Lin (fun r : E => r) := ⟨0, 1, fun r => by ring⟩

omit [CharP E 2] in
theorem Lin.add {g h : E → E} (hg : Lin g) (hh : Lin h) : Lin (fun r => g r + h r) := by
  obtain ⟨a, c, hg⟩ := hg
  obtain ⟨a', c', hh⟩ := hh
  exact ⟨a + a', c + c', fun r => by simp only [hg, hh]; ring⟩

omit [CharP E 2] in
theorem Lin.mul_const {g : E → E} (hg : Lin g) (k : E) : Lin (fun r => g r * k) := by
  obtain ⟨a, c, hg⟩ := hg
  exact ⟨a * k, c * k, fun r => by simp only [hg]; ring⟩

omit [CharP E 2] in
theorem Lin.const_mul {g : E → E} (hg : Lin g) (k : E) : Lin (fun r => k * g r) := by
  obtain ⟨a, c, hg⟩ := hg
  exact ⟨k * a, k * c, fun r => by simp only [hg]; ring⟩

omit [CharP E 2] in
theorem lin_list_sum {α : Type*} (l : List α) (g : α → E → E) (h : ∀ x ∈ l, Lin (g x)) :
    Lin (fun r => (l.map fun x => g x r).sum) := by
  induction l with
  | nil => simpa using lin_const (0 : E)
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h x List.mem_cons_self).add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

omit [CharP E 2] in
theorem lin_sum {ι : Type*} (s : Finset ι) (g : ι → E → E) (h : ∀ i ∈ s, Lin (g i)) :
    Lin (fun r => ∑ i ∈ s, g i r) := by
  induction s using Finset.induction_on with
  | empty => simpa using lin_const (0 : E)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [CharP E 2] in
theorem lin_prod (s : Finset ℕ) (b : ℕ) (g : ℕ → E → E) (hb : Lin (g b))
    (hc : ∀ i ∈ s, i ≠ b → ∀ r, g i r = g i 0) : Lin (fun r => ∏ i ∈ s, g i r) := by
  by_cases hbs : b ∈ s
  · have key : ∀ r, ∏ i ∈ s, g i r = g b r * ∏ i ∈ s.erase b, g i 0 := fun r => by
      rw [← Finset.mul_prod_erase s _ hbs]
      congr 1
      exact Finset.prod_congr rfl fun i hi =>
        hc i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi) r
    obtain ⟨a, c, hg⟩ := hb.mul_const (∏ i ∈ s.erase b, g i 0)
    exact ⟨a, c, fun r => (key r).trans (hg r)⟩
  · refine ⟨∏ i ∈ s, g i 0, 0, fun r => ?_⟩
    rw [zero_mul, add_zero]
    exact Finset.prod_congr rfl fun i hi => hc i hi (fun h => hbs (h ▸ hi)) r

theorem affIn_of_lin {g : E → E} (h : Lin g) (r : E) : g r = (1 + r) * g 0 + r * g 1 := by
  obtain ⟨a, c, h⟩ := h
  rw [h r, h 0, h 1]
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination (-(r * a)) * h2

omit [CharP E 2] in
theorem lin_of_affine {om : (ℕ → E) → E} (h : Affine om) (p : ℕ → E) (b : ℕ) :
    Lin (fun r => om (Function.update p b r)) :=
  ⟨om (Function.update p b 0), om (Function.update p b 0) + om (Function.update p b 1),
    fun r => (h p b r).trans (by ring)⟩

theorem affine_of_lin {om : (ℕ → E) → E} (h : ∀ p b, Lin (fun r => om (Function.update p b r))) :
    Affine om := fun p b r => affIn_of_lin (h p b) r

end Weights

open Aggregate.Iop.Weights

theorem affine_extOf (mu : ℕ) (tab : ℕ → E) : Affine (extOf mu tab) := by
  refine affine_of_lin fun p b => ?_
  simp only [extOf]
  refine lin_sum _ _ fun y _ => Lin.mul_const ?_ _
  simp only [eqv]
  refine lin_prod _ b _ ?_ fun i _ hib r => by simp [hib]
  simp only [Function.update_apply, if_true]
  split_ifs
  · exact lin_id
  · exact (lin_const 1).add lin_id

theorem affine_wfun (h : Affine om0) (out : List (ℕ × E × E)) : Affine (wfun om0 out) := by
  refine affine_of_lin fun p b => ?_
  simp only [wfun]
  refine (lin_of_affine h p b).add (lin_list_sum out
    (fun e r => e.2.1 * ∏ i ∈ range e.1, (1 + Function.update p b r i +
      Function.update p b r i * sb e.2.2 i)) fun e _ => ?_)
  refine Lin.const_mul ?_ _
  refine lin_prod _ b _ ?_ fun i _ hib r => by simp [hib]
  simp only [Function.update_apply, if_true]
  exact ((lin_const 1).add lin_id).add (lin_id.mul_const _)

theorem baseW_fold (h : Affine om0) (out : List (ℕ × E × E)) {m u : ℕ} (hu : u < 2 ^ m)
    (ro : List E) (r : E) :
    baseW om0 out m (r :: ro) u =
      (1 + r) * baseW om0 out (m + 1) ro u + r * baseW om0 out (m + 1) ro (u + 2 ^ m) := by
  have hbit : u.testBit m = false := Nat.testBit_lt_two_pow hu
  have high : ∀ b, m < b → ∀ v, bitPt (m + 1) v ro b = bitPt m u (r :: ro) b := fun b hb v => by
    have h1 : ¬ b < m + 1 := by omega
    have h2 : ¬ b < m := by omega
    have h3 : b - m = b - (m + 1) + 1 := by omega
    simp only [bitPt, h1, h2, if_false, h3, List.getD_cons_succ]
  have h0 : bitPt (m + 1) u ro = Function.update (bitPt m u (r :: ro)) m 0 := by
    funext b
    rcases lt_trichotomy b m with hb | hb | hb
    · rw [Function.update_of_ne hb.ne]
      simp only [bitPt, hb, Nat.lt_succ_of_lt hb, if_true]
    · subst hb
      simp [bitPt, hbit]
    · rw [Function.update_of_ne hb.ne', high b hb]
  have h1 : bitPt (m + 1) (u + 2 ^ m) ro = Function.update (bitPt m u (r :: ro)) m 1 := by
    funext b
    rcases lt_trichotomy b m with hb | hb | hb
    · rw [Function.update_of_ne hb.ne]
      simp only [bitPt, hb, Nat.lt_succ_of_lt hb, if_true, Nat.add_comm u,
        Nat.testBit_two_pow_add_gt hb]
    · subst hb
      simp [bitPt, Nat.add_comm u, Nat.testBit_two_pow_add_eq, hbit]
    · rw [Function.update_of_ne hb.ne', high b hb]
  have hr : Function.update (bitPt m u (r :: ro)) m r = bitPt m u (r :: ro) := by
    apply Function.update_eq_self_iff.2
    simp [bitPt]
  have key := affine_wfun h out (bitPt m u (r :: ro)) m r
  rw [hr] at key
  simp only [baseW]
  rw [h0, h1]
  exact key

namespace Weights

omit [CharP E 2] in
theorem mer_apply (l : List (E × E × E)) (t : ℕ) (P : E[X]) :
    (l.map fun e => (e.1 * e.2.2 ^ t) •
        (Polynomial.leval e.2.1 : Module.Dual E E[X])).sum P =
      (l.map fun e => e.1 * e.2.2 ^ t * P.eval e.2.1).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, LinearMap.smul_apply, ih,
      Polynomial.leval_apply, smul_eq_mul]

omit [CharP E 2] in
theorem runW_apply (n c : ℕ) (st : St E nz) (t : Fin (cols c)) (P : E[X]) :
    runW om0 n c st t P =
      ∑ j ∈ range (2 ^ n), baseW om0 st.out (n + c) st.ro (t * 2 ^ n + j) * coord j P +
        (st.mer.map fun e => e.1 * e.2.2 ^ (t : ℕ) * P.eval e.2.1).sum := by
  simp only [runW, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    mer_apply]

theorem entry_lt {n c t j : ℕ} (ht : t < 2 ^ c) (hj : j < 2 ^ n) : t * 2 ^ n + j < 2 ^ (n + c) :=
  calc t * 2 ^ n + j < (t + 1) * 2 ^ n := by rw [Nat.succ_mul]; omega
    _ ≤ 2 ^ c * 2 ^ n := Nat.mul_le_mul_right _ ht
    _ = 2 ^ (n + c) := by rw [pow_add, mul_comm]

omit [CharP E 2] in
theorem list_sum_fold {α : Type*} (l : List α) (A B C : α → E) (a b : E)
    (h : ∀ e, A e = a * B e + b * C e) :
    (l.map A).sum = a * (l.map B).sum + b * (l.map C).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, ih, h e]; ring

end Weights

theorem runW_fold (h : Affine om0) (n c : ℕ) (st : St E nz) (m : E × E × E × E) (r β : E)
    (next : Fin nz → E × E) :
    runW om0 n c (st.fold c m r β next) = foldWeight (T := cols c) r (runW om0 n (c + 1) st) := by
  funext t
  refine LinearMap.ext fun P => ?_
  have ht : (t : ℕ) < 2 ^ c := cols_eq c ▸ t.2
  have hlo := runW_apply (om0 := om0) n (c + 1) st (Fin.castAdd (cols c) t) P
  have hhi := runW_apply (om0 := om0) n (c + 1) st (Fin.natAdd (cols c) t) P
  have vlo : ((Fin.castAdd (cols c) t : Fin (cols (c + 1))) : ℕ) = t := rfl
  have vhi : ((Fin.natAdd (cols c) t : Fin (cols (c + 1))) : ℕ) = 2 ^ c + t := by
    rw [← cols_eq]; rfl
  rw [vlo] at hlo
  rw [vhi] at hhi
  have hR : foldWeight (T := cols c) r (runW om0 n (c + 1) st) t P =
      (1 + r) * runW om0 n (c + 1) st (Fin.castAdd (cols c) t) P +
        r * runW om0 n (c + 1) st (Fin.natAdd (cols c) t) P := rfl
  rw [hR, hlo, hhi, runW_apply]
  have hbase : ∑ j ∈ range (2 ^ n),
      baseW om0 st.out (n + c) (r :: st.ro) (t * 2 ^ n + j) * coord j P =
      (1 + r) * ∑ j ∈ range (2 ^ n), baseW om0 st.out (n + (c + 1)) st.ro (t * 2 ^ n + j) *
        coord j P + r * ∑ j ∈ range (2 ^ n),
          baseW om0 st.out (n + (c + 1)) st.ro ((2 ^ c + t) * 2 ^ n + j) * coord j P := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have e : (2 ^ c + t) * 2 ^ n + j = t * 2 ^ n + j + 2 ^ (n + c) := by rw [pow_add]; ring
    rw [baseW_fold h st.out (entry_lt ht (Finset.mem_range.1 hj)), e, ← Nat.add_assoc n c 1]
    ring
  have hmer := list_sum_fold st.mer
    (fun e => e.1 * (1 + r + r * e.2.2 ^ 2 ^ c) * e.2.2 ^ (t : ℕ) * P.eval e.2.1)
    (fun e => e.1 * e.2.2 ^ (t : ℕ) * P.eval e.2.1)
    (fun e => e.1 * e.2.2 ^ (2 ^ c + (t : ℕ)) * P.eval e.2.1) (1 + r) r fun e => by rw [pow_add]; ring
  simp only [St.fold, List.map_map, Function.comp_def]
  rw [hbase, hmer]
  ring

theorem value_merge (n c : ℕ) (st : St E nz) (η : Fin nz → E) (P : Fin (cols c) → E[X]) :
    value (runW om0 n c (st.merge η)) P =
      value (runW om0 n c st) P + ∑ s, η s * sumAt (st.old s) P := by
  simp only [value, runW_apply, St.merge, List.map_append, List.sum_append, List.map_ofFn,
    List.sum_ofFn, Function.comp_def, sumAt, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun s (t : Fin (cols c)) => η s * ((st.old s).2 ^ (t : ℕ) * (P t).eval (st.old s).1)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun s _ => by ring

namespace Weights

theorem prod_bits {n u : ℕ} (hu : u < 2 ^ n) (ro : List E) (z : E) :
    ∏ b ∈ range n, (1 + bitPt n u ro b + bitPt n u ro b * sb z b) = bas z u := by
  rw [bas_eq_prod z hu]
  refine Finset.prod_congr rfl fun b hb => ?_
  have hb' : b < n := Finset.mem_range.1 hb
  have h2 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
  simp only [bitPt, hb', if_true]
  split_ifs
  · linear_combination h2
  · ring

theorem tableValue_append (out l : List (ℕ × E × E)) (n : ℕ) (hl : ∀ e ∈ l, e.1 = n)
    (ro : List E) (T : ℕ → E) :
    tableValue om0 (out ++ l) n ro T =
      tableValue om0 out n ro T + (l.map fun e => e.2.1 * enc n T e.2.2).sum := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l e ih =>
    have he : e.1 = n := hl e (by simp)
    rw [← List.append_assoc, List.map_append, List.sum_append, ← add_assoc,
      ← ih fun x hx => hl x (List.mem_append_left _ hx)]
    simp only [tableValue, baseW, wfun, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, enc, Finset.mul_sum, he]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [prod_bits (Finset.mem_range.1 hu)]
    ring

omit [CharP E 2] in
theorem sum_range_mul (f : ℕ → E) (a b : ℕ) :
    ∑ u ∈ range (a * b), f u = ∑ t ∈ range a, ∑ j ∈ range b, f (t * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

omit [CharP E 2] in
theorem tableOf_apply (n : ℕ) {c : ℕ} (W : Fin (cols c) → E[X]) (t : Fin (cols c)) {j : ℕ}
    (hj : j < 2 ^ n) : tableOf n W (t * 2 ^ n + j) = coord j (W t) := by
  have hd : ((t : ℕ) * 2 ^ n + j) / 2 ^ n = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hj, zero_add]
  have hm : ((t : ℕ) * 2 ^ n + j) % 2 ^ n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hlt : ((t : ℕ) * 2 ^ n + j) / 2 ^ n < cols c := by rw [hd]; exact t.2
  have hf : (⟨((t : ℕ) * 2 ^ n + j) / 2 ^ n, hlt⟩ : Fin (cols c)) = t := Fin.ext hd
  rw [tableOf, dif_pos hlt, hf, hm]

theorem eqv_bits {mu u y : ℕ} (hu : u < 2 ^ mu) (hy : y < 2 ^ mu) (ro : List E) :
    eqv mu (bitPt mu u ro) y = if y = u then 1 else 0 := by
  have h2 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun b hb => ?_
    have hb' : b < mu := Finset.mem_range.1 hb
    cases hbit : y.testBit b <;> simp [bitPt, hb', hbit]
  · have : ∃ b, b < mu ∧ y.testBit b ≠ u.testBit b := by
      by_contra hn
      refine h (Nat.eq_of_testBit_eq fun b => ?_)
      by_cases hb : b < mu
      · by_contra hne
        exact hn ⟨b, hb, hne⟩
      · have hle : 2 ^ mu ≤ 2 ^ b := Nat.pow_le_pow_right two_pos (not_lt.1 hb)
        rw [Nat.testBit_lt_two_pow (hy.trans_le hle), Nat.testBit_lt_two_pow (hu.trans_le hle)]
    obtain ⟨b, hb, hne⟩ := this
    refine Finset.prod_eq_zero (Finset.mem_range.2 hb) ?_
    cases hy' : y.testBit b <;> cases hu' : u.testBit b <;> simp_all [bitPt]

end Weights

theorem value_close {n k : ℕ} (hk : k ≤ 2 ^ n) (st : St E nz) (T o : ℕ → E) :
    value (runW om0 n 0 st) (fun _ => encP n T + overP n k o) + st.claim =
      tableValue om0 (st.close n k o).out n st.ro T + (st.close n k o).claim := by
  have hv : value (runW om0 n 0 st) (fun _ => encP n T + overP n k o) =
      runW om0 n 0 st (0 : Fin 1) (encP n T + overP n k o) :=
    Fin.sum_univ_one fun t : Fin 1 => runW om0 n 0 st t (encP n T + overP n k o)
  have hrun := runW_apply (om0 := om0) n 0 st (0 : Fin 1) (encP n T + overP n k o)
  have v0 : (((0 : Fin 1) : Fin (cols 0)) : ℕ) = 0 := rfl
  rw [v0] at hrun
  have hbase : ∑ j ∈ range (2 ^ n), baseW om0 st.out (n + 0) st.ro (0 * 2 ^ n + j) *
      coord j (encP n T + overP n k o) = tableValue om0 st.out n st.ro T := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [coord_encP_add_overP hk (Finset.mem_range.1 hj), Nat.add_zero, Nat.zero_mul, Nat.zero_add]
  have hmer := list_sum_fold st.mer
    (fun e => e.1 * e.2.2 ^ 0 * (encP n T + overP n k o).eval e.2.1)
    (fun e => e.1 * enc n T e.2.1) (fun e => e.1 * above n k o e.2.1) 1 1 fun e => by
      rw [eval_add, eval_encP, eval_overP]; ring
  have happ := tableValue_append (om0 := om0) st.out (st.mer.map fun e => (n, e.1, e.2.1)) n
    (fun e he => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 he; rfl) st.ro T
  rw [hv, hrun, hbase, hmer]
  simp only [St.close]
  rw [happ]
  simp only [List.map_map, Function.comp_def]
  ring

theorem tableValue_queries {t : ℕ} (out : List (ℕ × E × E)) (n : ℕ) (ro : List E) (T : ℕ → E)
    (g z : Fin t → E) :
    tableValue om0 (out ++ List.ofFn fun h => (n, g h, z h)) n ro T =
      tableValue om0 out n ro T + ∑ h, g h * enc n T (z h) := by
  rw [tableValue_append out _ n fun e he => by
    obtain ⟨x, rfl⟩ := (List.mem_ofFn' _ _).1 he; rfl]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]

theorem value_start (n c : ℕ) (st : St E nz) (hm : st.mer = []) (W : Fin (cols c) → E[X]) :
    value (runW om0 n c st) W = tableValue om0 st.out (n + c) st.ro (tableOf n W) := by
  have e : 2 ^ (n + c) = cols c * 2 ^ n := by rw [cols_eq, pow_add, mul_comm]
  rw [tableValue, e, sum_range_mul, ← Fin.sum_univ_eq_sum_range (fun t => ∑ j ∈ range (2 ^ n),
    baseW om0 st.out (n + c) st.ro (t * 2 ^ n + j) * tableOf n W (t * 2 ^ n + j))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [runW_apply, hm, List.map_nil, List.sum_nil, add_zero]
  exact Finset.sum_congr rfl fun j hj => by rw [tableOf_apply n W t (Finset.mem_range.1 hj)]

theorem tableValue_first (mu : ℕ) (tab T : ℕ → E) :
    tableValue (extOf mu tab) [] mu [] T = ∑ y ∈ range (2 ^ mu), tab y * T y := by
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_range.1 hu
  simp only [baseW, wfun, List.map_nil, List.sum_nil, add_zero, extOf]
  rw [Finset.sum_eq_single u]
  · rw [eqv_bits hu' hu', if_pos rfl, one_mul]
  · intro y hy hne
    rw [eqv_bits hu' (Finset.mem_range.1 hy), if_neg hne, zero_mul]
  · intro h
    exact absurd hu h

theorem tableValue_last (out : List (ℕ × E × E)) (ro : List E) (T : ℕ → E) :
    tableValue om0 out 0 ro T = wfun om0 out (fun b => ro.getD b 0) * T 0 := by
  have : bitPt 0 0 ro = fun b => ro.getD b 0 := by
    funext b
    simp [bitPt]
  simp only [tableValue, pow_zero, Finset.sum_range_one, baseW, this]

end Aggregate.Iop
