import Refine.Aggregate.Proof.Table.MathPoints

namespace Refine.Aggregate.Packed

open Aggregate.Iop Refine.Aggregate.Terms Finset

def Par (E : Type) [Field E] {α : Type} (A B : List α) : Prop :=
  ∀ f : α → E, (A.map f).sum = (B.map f).sum

section Par
variable {E : Type} [Field E] {α β : Type}

theorem sum_flatMap (A : List α) (g : α → List β) (f : β → E) :
    ((A.flatMap g).map f).sum = (A.map fun a => ((g a).map f).sum).sum := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

end Par

variable {E : Type} [Field E]

def termCells (b : ℕ) (t : Term E) : List (ℕ × E × ℕ × ℕ) :=
  (List.range t.run.len).map fun k => (t.tpl, t.coef,
    2 ^ b * (t.run.r0 + t.run.sr * k) + t.ty % 2 ^ b, 2 ^ b * (t.run.c0 + t.run.sc * k) + t.ty / 2 ^ b)

def cells (b : ℕ) (L : TermList E) : List (ℕ × E × ℕ × ℕ) := L.terms.flatMap (termCells b)

def lanePoint (mu m b : ℕ) (P : ℕ → E) : ℕ → E := fun k =>
  if k < 6 then P k
  else if k < mu - b then P (k + b)
  else if k < mu - b + 5 then P (k + b)
  else if k < mu - b + (m - b) + 2 then P (k + 2 * b)
  else if k < mu - b + (m - b) + 2 + b then P (mu + 5 + (k - (mu - b + (m - b) + 2)))
  else P (6 + (k - (mu - b + (m - b) + 2 + b)))

structure Regroups (b : ℕ) (L R : TermList E) : Prop where
  mu : 6 + b ≤ L.MU
  m : 5 + b ≤ L.M
  stack : R.MU = L.MU - b ∧ R.M = L.M - b ∧ R.lty = 2 * b
  tpls : R.tpls = L.tpls
  own : ∀ t ∈ L.terms, t.ty = 0 ∧ (L.tplOf t).rb = 5
  lane : ∀ t ∈ R.terms, t.ty < 2 ^ (2 * b) ∧ (R.tplOf t).rb = 5
  par : Par E (cells 0 L) (cells b R)

theorem eqv_congr {n : ℕ} {p q : ℕ → E} (h : ∀ k < n, p k = q k) (j : ℕ) : eqv n p j = eqv n q j :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem eqv_split (b n : ℕ) (p : ℕ → E) (x i : ℕ) (hi : i < 2 ^ b) :
    eqv (b + n) p (2 ^ b * x + i) = eqv b p i * eqv n (drop b p) x := by
  unfold eqv drop
  rw [Finset.prod_range_add]
  congr 1
  · refine Finset.prod_congr rfl fun k hk => ?_
    rw [Nat.testBit_two_pow_mul_add _ hi, if_pos (Finset.mem_range.1 hk)]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Nat.testBit_two_pow_mul_add _ hi, if_neg (show ¬ b + k < b by omega), Nat.add_sub_cancel_left]

def cellVal (L : TermList E) (P : ℕ → E) (c : ℕ × E × ℕ × ℕ) : E :=
  c.2.1 * L.tplValue (L.tpls.getD c.1 ⟨0, []⟩) P *
    (eqv (L.M - 5) (drop (L.MU + 5) P) c.2.2.1 * eqv (L.MU - 6) (drop 6 P) c.2.2.2)

theorem own_value (L : TermList E) (P : ℕ → E) (own : ∀ t ∈ L.terms, t.ty = 0 ∧ (L.tplOf t).rb = 5)
    (hP : ∀ k < L.lty, P (L.MU + L.M + 2 + k) = 0) :
    L.value P = ((cells 0 L).map (cellVal L P)).sum := by
  rw [cells, sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  obtain ⟨h0, h5⟩ := own t ht
  have e : eqv L.lty (drop (L.MU + L.M + 2) P) t.ty = 1 := by
    unfold eqv drop
    refine Finset.prod_eq_one fun k hk => ?_
    simp [h0, hP k (Finset.mem_range.1 hk)]
  simp only [TermList.termValue, TermList.runValue, termCells, List.map_map, e, h5, one_mul]
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  simp [TermList.tplOf, cellVal, h0]

theorem lane_value {b : ℕ} {L R : TermList E} (h : Regroups b L R) (P : ℕ → E) :
    R.value (lanePoint L.MU L.M b P) = ((cells b R).map (cellVal L P)).sum := by
  obtain ⟨hmu, hm, ⟨s1, s2, s3⟩, htp, -, lane, -⟩ := h
  rw [cells, sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  obtain ⟨hty, h5⟩ := lane t ht
  have hpos : 0 < 2 ^ b := Nat.pos_of_ne_zero (by positivity)
  have hi : t.ty % 2 ^ b < 2 ^ b := Nat.mod_lt _ hpos
  have hj : t.ty / 2 ^ b < 2 ^ b := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; rwa [two_mul] at hty
  have ety : eqv R.lty (drop (R.MU + R.M + 2) (lanePoint L.MU L.M b P)) t.ty =
      eqv b (drop (L.MU + 5) P) (t.ty % 2 ^ b) * eqv b (drop 6 P) (t.ty / 2 ^ b) := by
    conv_lhs => rw [← Nat.div_add_mod t.ty (2 ^ b), s3, two_mul]
    rw [eqv_split b b _ _ _ hi, s1, s2]
    congr 1 <;> refine eqv_congr (fun k hk => ?_) _ <;> simp only [drop, lanePoint] <;>
      split_ifs <;> first | omega | (congr 1; omega)
  have etp : R.tplValue (R.tplOf t) (lanePoint L.MU L.M b P) =
      L.tplValue (L.tpls.getD t.tpl ⟨0, []⟩) P := by
    have : L.tpls.getD t.tpl ⟨0, []⟩ = R.tplOf t := by rw [TermList.tplOf, htp]
    rw [this]
    unfold TermList.tplValue
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [h5, s1, s2]
    have c1 : ∀ j, eqv 2 (drop (L.MU - b + (L.M - b)) (lanePoint L.MU L.M b P)) j =
        eqv 2 (drop (L.MU + L.M) P) j := fun j => by
      refine eqv_congr (fun k hk => ?_) _
      simp only [drop, lanePoint]
      split_ifs <;> first | omega | (congr 1; omega)
    have c2 : ∀ j, eqv 5 (drop (L.MU - b) (lanePoint L.MU L.M b P)) j = eqv 5 (drop L.MU P) j :=
      fun j => by
      refine eqv_congr (fun k hk => ?_) _
      simp only [drop, lanePoint]
      split_ifs <;> first | omega | (congr 1; omega)
    have c3 : ∀ j, eqv 6 (lanePoint L.MU L.M b P) j = eqv 6 P j := fun j => by
      refine eqv_congr (fun k hk => ?_) _
      simp only [lanePoint]
      rw [if_pos hk]
    rw [c1, c2, c3]
  simp only [TermList.termValue, TermList.runValue, termCells, List.map_map, ety, etp, h5]
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  simp only [Function.comp, cellVal]
  have r1 : L.M - 5 = b + (R.M - 5) := by omega
  have r2 : L.MU - 6 = b + (R.MU - 6) := by omega
  rw [r1, r2, eqv_split _ _ _ _ _ hi, eqv_split _ _ _ _ _ hj]
  have a1 : ∀ x, eqv (R.M - 5) (drop (R.MU + 5) (lanePoint L.MU L.M b P)) x =
      eqv (R.M - 5) (drop b (drop (L.MU + 5) P)) x := fun x => by
    refine eqv_congr (fun k hk => ?_) _
    simp only [drop, lanePoint]
    split_ifs <;> first | omega | (congr 1; omega)
  have a2 : ∀ x, eqv (R.MU - 6) (drop 6 (lanePoint L.MU L.M b P)) x =
      eqv (R.MU - 6) (drop b (drop 6 P)) x := fun x => by
    refine eqv_congr (fun k hk => ?_) _
    simp only [drop, lanePoint]
    split_ifs <;> first | omega | (congr 1; omega)
  rw [a1, a2]
  ring

theorem regroups_value {b : ℕ} {L R : TermList E} (h : Regroups b L R) (P : ℕ → E)
    (hP : ∀ k < L.lty, P (L.MU + L.M + 2 + k) = 0) :
    R.value (lanePoint L.MU L.M b P) = L.value P := by
  rw [lane_value h, own_value L P h.own hP, h.par]

theorem lanePoint_eq (mu m b : ℕ) (P : ℕ → E) : lanePt mu m b P = lanePoint mu m b P := by
  funext k
  simp only [lanePt, laneIx, lanePoint]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem regroups_lanePt {b : ℕ} {L R : TermList E} (h : Regroups b L R) (P : ℕ → E)
    (hP : ∀ k < L.lty, P (L.MU + L.M + 2 + k) = 0) :
    R.value (lanePt L.MU L.M b P) = L.value P := by
  rw [lanePoint_eq, regroups_value h P hP]

def cellSum (b : ℕ) (w : ℕ → E → ℕ → ℕ → E) (ts : List (Term E)) : E :=
  (ts.map fun t => ((List.range t.run.len).map fun k => w t.tpl t.coef
    (2 ^ b * (t.run.r0 + t.run.sr * k) + t.ty % 2 ^ b)
    (2 ^ b * (t.run.c0 + t.run.sc * k) + t.ty / 2 ^ b)).sum).sum

theorem par_of_cellSum {b : ℕ} {L R : TermList E} (h : ∀ w, cellSum b w R.terms = cellSum 0 w L.terms) :
    Par E (cells 0 L) (cells b R) := fun f => by
  have := h fun a c x y => f (a, c, x, y)
  simp only [cells, sum_flatMap, termCells, List.map_map]
  exact this.symm

end Refine.Aggregate.Packed
