import MoulinTracked.Proof.Lines35.SignAlg
import MoulinTracked.Proof.Lines35.SignZ

open Finset Polynomial

namespace MoulinTracked.Proof.Lines35.Sign

lemma forceL_eq {α : Type} : ∀ (l : List ℕ) (k : List ℕ → α), forceL l k = k l
  | [], _ => rfl
  | a :: l, k => by rw [forceL, force_eq, forceL_eq l]

lemma rwsN_eq (ν a M : ℕ) (μt μf : List ℕ) : ∀ n k, rwsN ν a M μt μf n (rws ν a M μt μf k) = rws ν a M μt μf (k + n)
  | 0, _ => rfl
  | n + 1, k => by
    simp only [rwsN, forceQ, force_eq]
    rw [show k + (n + 1) = k + 1 + n by ring, ← rwsN_eq ν a M μt μf n (k + 1)]
    rfl

section
variable {R S : Type} [CommSemiring R] [CommSemiring S]

def Quad.get (q : Quad R) (f : ℕ) : R := if f = 0 then q.t0 else if f = 1 then q.t1 else if f = 2 then q.t2 else q.t3
def sel (r : Quad R × Quad R) (f : ℕ) (b : Bool) : R := (if b then r.1 else r.2).get f
def qz : Quad R × Quad R := (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
def Quad.map (φ : R →+* S) (q : Quad R) : Quad S := ⟨φ q.t0, φ q.t1, φ q.t2, φ q.t3⟩
def rmap (φ : R →+* S) (r : Quad R × Quad R) : Quad S × Quad S := (r.1.map φ, r.2.map φ)

lemma lgs_map (φ : R →+* S) : ∀ (l : List R) rs b, φ (lgs l rs b) = lgs (l.map φ) (rs.map (rmap φ)) b
  | [], _, _ => by simp [lgs]
  | _ :: _, [], _ => rfl
  | μ :: l, r :: rs, b => by cases b <;> simp [lgs, lgs_map φ l rs, rmap, Quad.map]

lemma rws_map (φ : R →+* S) (ν a M : R) (μt μf : List R) :
    ∀ n, (rws ν a M μt μf n).map (rmap φ) = rws (φ ν) (φ a) (φ M) (μt.map φ) (μf.map φ) n
  | 0 => by simp [rws, rmap, Quad.map, small]
  | n + 1 => by
    rw [rws, rws, List.map_cons, ← rws_map φ ν a M μt μf n]
    congr 1
    rcases rws ν a M μt μf n with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, rs⟩⟩⟩⟩ <;>
      simp [nxt, rmap, Quad.map, quad, lgs_map]

lemma lgs_eq (l : List R) : ∀ (rs : List (Quad R × Quad R)) (j : ℕ) (b : Bool), lgs (l.drop j) rs b =
    ∑ i ∈ range rs.length, l.getD (j + i) 0 * sel (rs.getD i qz) 0 (fl b i) + l.getD (j + rs.length) 0 := by
  intro rs
  induction rs with
  | nil => intro j b; rcases h : l.drop j with _ | ⟨μ, t⟩ <;> simp [lgs, ← List.head?_drop, h]
  | cons r rs ih =>
    intro j b
    by_cases h : j < l.length
    · rw [List.drop_eq_getElem_cons h, lgs, ih, List.length_cons, sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, fl, add_zero, List.getD_eq_getElem _ _ h,
        show ∀ i, j + 1 + i = j + (i + 1) from fun i => by ring]
      cases b <;> simp [sel, Quad.get] <;> ring
    · have z : ∀ i, l.getD (j + i) 0 = 0 := fun i => List.getD_eq_default _ _ (by omega)
      simp only [List.drop_eq_nil_of_le (not_lt.1 h), lgs, z, zero_mul, sum_const_zero, add_zero]

def row (ν a M : R) (μt μf : List R) (k : ℕ) : Quad R × Quad R := (rws ν a M μt μf k).getD 3 qz

lemma rws_get (ν a M : R) (μt μf : List R) : ∀ n, (rws ν a M μt μf n).length = n + 4 ∧
    ∀ i, i ≤ n + 3 → (rws ν a M μt μf n).getD i qz = row ν a M μt μf (n + 3 - i)
  | 0 => ⟨rfl, fun i hi => by interval_cases i <;> rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := rws_get ν a M μt μf n
    refine ⟨by rw [rws, List.length_cons, h1], fun i hi => ?_⟩
    rcases i with _ | i
    · rfl
    · rw [rws, List.getD_cons_succ, h2 i (by omega), show n + 1 + 3 - (i + 1) = n + 3 - i by omega]

lemma dot_eq : ∀ (a b : List R), dot a b = ∑ i ∈ range b.length, a.getD i 0 * b.getD i 0
  | [], b => by cases b <;> simp [dot]
  | _ :: _, [] => rfl
  | x :: a, y :: b => by rw [dot, dot_eq a b, List.length_cons, sum_range_succ', add_comm]; rfl

end

lemma eval_hor (x : ℕ) : ∀ l : List ℕ, (hor (X : ℕ[X]) l).eval x = hor x l
  | [] => by simp [hor]
  | a :: l => by simp [hor, eval_hor x l]

lemma coeff_hor : ∀ (l : List ℕ) (t : ℕ), (hor (X : ℕ[X]) l).coeff t = l.getD t 0
  | [], _ => by simp [hor]
  | a :: l, 0 => by simp [hor]
  | a :: l, t + 1 => by rw [hor, coeff_add, coeff_X_mul, coeff_hor l t, ← C_eq_natCast, coeff_C_succ, zero_add]; rfl

def muOf (μt μf : List ℕ) (b : Bool) (g : ℕ) : ℕ := (if b then μt else μf).getD (g - 4) 0

noncomputable def mt (ν m : ℕ) (μt μf : List ℕ) (k f : ℕ) (b : Bool) : ℕ[X] :=
  sel (row (C ν) (C ν + X) (C m * X) (μt.map C) (μf.map C) k) f b

noncomputable def tau (ν m : ℕ) (μt μf : List ℕ) (k f : ℕ) (b : Bool) : ℕ[X] :=
  if k ≤ 3 then gap ν f (k - f) else ∑ d ∈ Ioc f 4, gap ν f (d - 1 - f) * mt ν m μt μf (k - d) (4 - d) (fl b d) +
    (∑ d ∈ Ioc 4 k, C (muOf μt μf b (d - 1)) * mt ν m μt μf (k - d) 0 (fl b d) + C (muOf μt μf b k))

lemma mt_eq (ν m : ℕ) (μt μf : List ℕ) {k f : ℕ} (hf : f ≤ k) (h3 : f ≤ 3) (b : Bool) :
    mt ν m μt μf k f b = C m * X * tau ν m μt μf k f b := by
  unfold tau
  split_ifs with hk
  · interval_cases k <;> interval_cases f <;> cases b <;> simp [mt, row, rws, sel, Quad.get, small, gap]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
  obtain ⟨h1, h2⟩ := rws_get (C ν) (C ν + X) (C m * X) (μt.map C) (μf.map C) n
  have e : row (C ν) (C ν + X) (C m * X) (μt.map C) (μf.map C) (n + 4) =
      nxt (C ν) (C ν + X) (C m * X) (μt.map C) (μf.map C) (rws (C ν) (C ν + X) (C m * X) (μt.map C) (μf.map C) n) := rfl
  have lg : ∀ (rs : List (Quad ℕ[X] × Quad ℕ[X])) (b : Bool), rs.length = n → (∀ i, i < n → rs.getD i qz =
      row (C ν) (C ν + X) (C m * X) (μt.map C) (μf.map C) (n - 1 - i)) → lgs ((if b then μt else μf).map C) rs (!b) =
      ∑ d ∈ Ioc 4 (n + 4), C (muOf μt μf b (d - 1)) * mt ν m μt μf (n + 4 - d) 0 (fl b d) + C (muOf μt μf b (n + 4)) := by
    intro rs b hl hr
    have g : ∀ (l : List ℕ) i, (l.map (C : ℕ →+* ℕ[X])).getD i 0 = C (l.getD i 0) := fun l i => by
      rw [← map_zero (C : ℕ →+* ℕ[X]), List.getD_map]
    rw [← List.drop_zero (l := List.map _ _), lgs_eq, hl, zero_add, g, ← Ico_add_one_add_one_eq_Ioc,
      sum_Ico_eq_sum_range, show n + 4 + 1 - (4 + 1) = n by omega]
    refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) rfl
    rw [zero_add, g, hr i (mem_range.1 hi), muOf, mt, show 4 + 1 + i - 1 - 4 = i by omega,
      show n + 4 - (4 + 1 + i) = n - 1 - i by omega, fl_add]
    cases b <;> rfl
  rcases hr : rws (C ν) (C ν + X) (C m * X) (μt.map C) (μf.map C) n with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, rs⟩⟩⟩⟩ <;>
    rw [hr] at h1 h2 <;> simp only [List.length_cons, List.length_nil] at h1 <;> try omega
  have l1 := fun b => lg rs b (by omega) fun i hi => by
    have := h2 (i + 4) (by omega); rwa [show n + 3 - (i + 4) = n - 1 - i by omega] at this
  have e1 : ∀ f b, mt ν m μt μf (n + 3) f b = sel r1 f b := fun f b => congrArg (sel · f b) (h2 0 (by omega)).symm
  have e2 : ∀ f b, mt ν m μt μf (n + 2) f b = sel r2 f b := fun f b => congrArg (sel · f b) (h2 1 (by omega)).symm
  have e3 : ∀ f b, mt ν m μt μf (n + 1) f b = sel r3 f b := fun f b => congrArg (sel · f b) (h2 2 (by omega)).symm
  have e4 : ∀ f b, mt ν m μt μf n f b = sel r4 f b := fun f b => congrArg (sel · f b) (h2 3 (by omega)).symm
  have lt := l1 true
  have lf := l1 false
  simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false, Bool.not_false] at lt lf
  rw [mt, e, hr]
  cases b
  · rw [← lf]
    interval_cases f <;> simp [sum_Ioc_succ_top, e1, e2, e3, e4, nxt, sel, Quad.get, quad, gap, fl, -mul_eq_mul_left_iff] <;> ring
  · rw [← lt]
    interval_cases f <;> simp [sum_Ioc_succ_top, e1, e2, e3, e4, nxt, sel, Quad.get, quad, gap, fl, -mul_eq_mul_left_iff] <;> ring

theorem tau_eq (ν m K : ℕ) (μt μf : List ℕ) : TauEq ν m K (muOf μt μf) (tau ν m μt μf) where
  small _ _ _ hk _ := if_pos hk
  big k f b h4 _ _ := by
    rw [tau, if_neg (by omega)]
    refine congrArg₂ _ (sum_congr rfl fun d hd => ?_) (congrArg (· + _) (sum_congr rfl fun d _ => ?_))
    · have := mem_Ioc.1 hd
      rw [mt_eq _ _ _ _ (by omega) (by omega)]
    · rw [mt_eq _ _ _ _ (by omega) (by omega)]

lemma odds_get : ∀ (l : List (Quad ℕ × Quad ℕ)) (i : ℕ), (odds l).getD i 0 = (l.getD (2 * i) qz).1.t0
  | [], _ => rfl
  | [_], 0 => rfl
  | [_], _ + 1 => rfl
  | _ :: _ :: _, 0 => rfl
  | _ :: _ :: rs, i + 1 => odds_get rs i

lemma avals_get (ν m x : ℕ) (μt μf : List ℕ) {Lm i : ℕ} (hi : i + 4 ≤ Lm) :
    (avals ν m x μt μf Lm).getD i 0 = (C m * X * tau ν m μt μf (2 * (i + 4) - 1) 0 true).eval x := by
  have hm := fun n => rws_map (evalRingHom x) (C ν) (C ν + X) (C m * X) (μt.map C) (μf.map C) n
  simp only [coe_evalRingHom, eval_C, eval_add, eval_X, eval_mul, List.map_map,
    show eval x ∘ (C : ℕ → ℕ[X]) = id from funext fun _ => eval_C, List.map_id] at hm
  obtain ⟨h1, h2⟩ := rws_get ν (ν + x) (m * x) μt μf (2 * Lm - 4)
  rw [← mt_eq _ _ _ _ (by omega) (by omega), avals, rwsN_eq, zero_add, odds_get, List.getD_eq_getElem?_getD,
    List.getElem?_drop, List.getElem?_reverse (by omega), ← List.getD_eq_getElem?_getD, h2 _ (by omega), h1,
    show 2 * Lm - 4 + 3 - (2 * Lm - 4 + 4 - 1 - (7 + 2 * i)) = 2 * (i + 4) - 1 by omega, row, ← hm, mt, row,
    show (qz : Quad ℕ × Quad ℕ) = rmap (evalRingHom x) qz by simp [qz, rmap, Quad.map], List.getD_map]
  rfl

lemma chkRow_get {β : ℕ} : ∀ (l : List ℕ) (t x : ℕ), chkRow β l t x = true → ∀ j, j < l.length →
    x / β ^ j % β ≤ (t + j) * l.getD j 0
  | [], _, _, _, _, h => absurd h (by simp)
  | a :: l, t, x, h, j, hj => by
    simp only [chkRow, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases j with _ | j
    · simpa using h.1
    · have := chkRow_get l _ _ h.2 j (by simpa using hj)
      rwa [Nat.div_div_eq_div_mul, ← pow_succ', show t + 1 + j = t + (j + 1) by ring] at this

lemma unp_length : ∀ n x, (unp n x).length = n
  | 0, _ => rfl
  | n + 1, _ => by rw [unp, List.length_cons, unp_length n]

noncomputable def zp (m : ℕ) (xs : List ℕ) (n : ℕ) : ℕ[X] := hor X (unp (min (2 * n) m + 1) (xs.getD n 0))

theorem chkZ_ok {B ν m : ℕ} {μt μf z0 xs : List ℕ} (h : chkZ B ν m μt μf z0 xs = true) (hx : xs ≠ []) :
    ZEq m (xs.length - 1) (tau ν m μt μf) (fun n => z0.getD n 0) (zp m xs) := by
  simp only [chkZ, forceL_eq, force_eq] at h
  generalize hβ : 2 ^ B + 1 = β at h
  let v : ℕ → ℕ → List ℕ := fun x n => (List.range n).reverse.map fun j => (zp m xs j).eval x
  have acc : ∀ x n, n < xs.length → dot (avals ν m x μt μf (xs.length - 1)) ((v x n).drop 3) =
      (∑ l ∈ Icc 4 n, C m * X * tau ν m μt μf (2 * l - 1) 0 true * zp m xs (n - l)).eval x := fun x n hn => by
    rw [dot_eq, eval_finsetSum, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [v, List.length_drop, List.length_map, List.length_reverse, List.length_range]
    rw [show n + 1 - 4 = n - 3 by omega]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [avals_get _ _ _ _ _ (by omega), eval_mul (q := zp m xs _), add_comm 4 i, List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_drop, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
    rw [show n - 1 - (3 + i) = n - (i + 4) by omega]
  have key : ∀ (ys : List ℕ) (n : ℕ), xs.drop n = ys → chkRows β m (avals ν m β μt μf (xs.length - 1))
      (avals ν m 1 μt μf (xs.length - 1)) z0 ys n (v β n) (v 1 n) = true → ∀ k, n ≤ k → k < xs.length →
      z0.getD k 0 ≤ (zp m xs k).coeff 0 ∧ ∀ t, 1 ≤ t → t ≤ 2 * k → t ≤ m → (∑ l ∈ Icc 4 k,
        C m * X * tau ν m μt μf (2 * l - 1) 0 true * zp m xs (k - l)).coeff t ≤ t * (zp m xs k).coeff t := by
    intro ys
    induction ys with
    | nil => intro n e _ k h1 h2; have := List.drop_eq_nil_iff.1 e; omega
    | cons y ys ih =>
      intro n e hc k h1 h2
      have hn : n < xs.length := by omega
      rw [List.drop_eq_getElem_cons hn, List.cons.injEq] at e
      have ey : xs.getD n 0 = y := (List.getD_eq_getElem _ _ hn).trans e.1
      simp only [chkRows, forceL_eq, force_eq, Bool.and_eq_true, decide_eq_true_eq, acc _ n hn] at hc
      obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
      rcases h1.eq_or_lt with rfl | h1
      · refine ⟨by rw [zp, coeff_hor, ey]; simpa [List.getD_eq_getElem?_getD, List.head?_eq_getElem?] using c1,
          fun t t1 t2 t3 => ?_⟩
        have := chkRow_get _ _ _ c3 (t - 1) (by rw [List.length_tail, unp_length]; omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', Nat.sub_add_cancel t1, ← coeff_eq t c2, show 1 + (t - 1) = t by omega] at this
        rw [zp, coeff_hor, ey]
        convert this using 2
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_tail, Nat.sub_add_cancel t1]
      · refine ih (n + 1) e.2 ?_ k h1 h2
        simpa only [v, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
          zp, ey, eval_hor] using c4
  have hl := List.length_pos_iff.2 hx
  exact ⟨fun n hn => (key xs 0 rfl h n (Nat.zero_le _) (by omega)).1,
    fun n t hn => (key xs 0 rfl h n (Nat.zero_le _) (by omega)).2 t⟩

end MoulinTracked.Proof.Lines35.Sign
