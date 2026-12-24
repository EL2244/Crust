import Aggregate.Outer.Proof.Keccak.Cube
import Aggregate.Outer.Proof.Keccak.Mask

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Keccak

variable {E : Type} [Field E] [Fintype E] [CharP E 2] {ly : Layout} {κ δ : ℚ}

namespace Top

def extB (ly : Layout) (w : ℕ → ℕ → Fin 64 → E) (p : ℕ → E) (x : Fin 5) : E :=
  ext ly (fun t y z => Btop w (kindOf ly t) (instOf ly t) x y z) p

def extO (ly : Layout) (w : ℕ → ℕ → Fin 64 → E) (p : ℕ → E) (x : Fin 5) : E :=
  ext ly (fun t y z => Otop w (kindOf ly t) (instOf ly t) x y z) p

def G (ly : Layout) (w : ℕ → ℕ → Fin 64 → E) (ζ : E) (p : ℕ → E) : E :=
  ∑ x, topWeight ly ζ p x * (chi5 (extB ly w p) x + extO ly w p x)

def deg (ly : Layout) (k : ℕ) : ℕ :=
  if (6 ≤ k ∧ k < 9) ∨ (9 + (ly.lu - 3) ≤ k ∧ k < 9 + (ly.lu - 2 + ly.lf)) then 3 else 2

omit [Field E] [Fintype E] [CharP E 2] in
theorem onB_eq (p : ℕ → E) : onB ly p = fun i => p (9 + (ly.lu - 2) + i) := by
  funext i
  rw [onB, Nat.add_assoc]

omit [Fintype E] [CharP E 2] in
theorem degIn_topWeight {a b c k : ℕ} (ζ : E) (x : Fin 5)
    (hJ : DegIn a k fun p : ℕ → E => onJ ly p) (hP : ∀ y, DegIn b k fun p : ℕ → E => pl p y)
    (hA : ∀ i, DegIn c k fun p : ℕ → E => eqv ly.lf (onB ly p) i) :
    DegIn (a + (c + b)) k fun p => topWeight ly ζ p x := by
  have hAb : DegIn c k fun p : ℕ → E => ∑ i ∈ banks ly 1, eqv ly.lf (onB ly p) i :=
    DegIn.sum _ fun i _ => hA i
  have hP' : ∀ y, DegIn (c + b) k fun p : ℕ → E => pl p y := fun y => (hP y).mono (by omega)
  have h1 : DegIn (a + (c + b)) k fun _ : ℕ → E => (1 : E) := (degIn_const 1).mono (by omega)
  unfold topWeight
  by_cases hx : x.1 < 2
  · simp only [if_pos hx]
    exact ((degIn_const _).mul (h1.add (hJ.mul ((((hP' 2).add (hP' 3)).add (hP' 4)).add
      (hAb.mul (hP 4)))))).mono (by omega)
  · simp only [if_neg hx]
    exact ((degIn_const _).mul (h1.add (hJ.mul (((((hP' 1).add (hP' 2)).add (hP' 3)).add
      (hP' 4)).add (hAb.mul ((hP 3).add (hP 4))))))).mono (by omega)

omit [Fintype E] [CharP E 2] in
theorem degIn_topWeight_deg (h : Fits ly) (ζ : E) (x : Fin 5) (k : ℕ) :
    DegIn (deg ly k - 2) k fun p => topWeight ly ζ p x := by
  have hlu : 4 ≤ ly.lu := h.1
  have J1 : DegIn 1 k fun p : ℕ → E => onJ ly p := degIn_coord _
  have J0 : 9 + (ly.lu - 3) ≠ k → DegIn 0 k fun p : ℕ → E => onJ ly p := fun hk =>
    degIn_coord_ne hk
  have P1 : ∀ y, DegIn 1 k fun p : ℕ → E => pl p y := fun y => degIn_eqv 6 3 y
  have P0 : k < 6 ∨ 6 + 3 ≤ k → ∀ y, DegIn 0 k fun p : ℕ → E => pl p y := fun hk y =>
    degIn_eqv_out y hk
  have A1 : ∀ i, DegIn 1 k fun p : ℕ → E => eqv ly.lf (onB ly p) i := fun i => by
    simp only [onB_eq]
    exact degIn_eqv _ _ i
  have A0 : k < 9 + (ly.lu - 2) ∨ 9 + (ly.lu - 2) + ly.lf ≤ k →
      ∀ i, DegIn 0 k fun p : ℕ → E => eqv ly.lf (onB ly p) i := fun hk i => by
    simp only [onB_eq]
    exact degIn_eqv_out i hk
  unfold deg
  split_ifs with hk
  · rcases hk with hk | hk
    · exact degIn_topWeight ζ x (J0 (by omega)) P1 (A0 (by omega))
    · by_cases hj : 9 + (ly.lu - 3) = k
      · exact degIn_topWeight ζ x J1 (P0 (by omega)) (A0 (by omega))
      · exact degIn_topWeight ζ x (J0 hj) (P0 (by omega)) A1
  · exact degIn_topWeight ζ x (J0 (by omega)) (P0 (by omega)) (A0 (by omega))

theorem degIn_G (h : Fits ly) (w : ℕ → ℕ → Fin 64 → E) (ζ : E) (k : ℕ) :
    DegIn (deg ly k) k (G ly w ζ) := by
  have hB : ∀ x, DegIn 1 k fun p => extB ly w p x := fun x => degIn_ext _ k
  have hO : ∀ x, DegIn 1 k fun p => extO ly w p x := fun x => degIn_ext _ k
  have h2 : 2 ≤ deg ly k := by unfold deg; split_ifs <;> omega
  refine DegIn.sum _ fun x _ => ?_
  have hc : DegIn 2 k fun p => chi5 (extB ly w p) x + extO ly w p x :=
    ((((hB x).mono (by omega)).add ((hB (x + 2)).mono (by omega))).add
      ((hB (x + 1)).mul (hB (x + 2)))).add ((hO x).mono (by omega))
  exact ((degIn_topWeight_deg h ζ x k).mul hc).mono (by omega)

theorem cls_lt (b : ℕ) : cls ly b < 4 := by unfold cls; split_ifs <;> omega

theorem jOf_lt (t : ℕ) : jOf ly t < 2 := Nat.mod_lt _ (by norm_num)

omit [Fintype E] [CharP E 2] in
theorem onJ_bitsOf (j : ℕ) :
    onJ ly (bitsOf j : ℕ → E) = if jOf ly (j / 512) = 1 then 1 else 0 := by
  have : j / 512 / 2 ^ (ly.lu - 3) = j / 2 ^ (9 + (ly.lu - 3)) := by
    rw [Nat.div_div_eq_div_mul, pow_add]; norm_num
  simp only [onJ, bitsOf, jOf, this, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

omit [Fintype E] in
theorem Ab_bitsOf (h : Fits ly) (j : ℕ) :
    ∑ b ∈ banks ly 1, eqv ly.lf (onB ly (bitsOf j : ℕ → E)) b =
      if cls ly (bOf ly (j / 512)) = 1 then 1 else 0 := by
  have e : j / 2 ^ (9 + (ly.lu - 2)) % 2 ^ ly.lf = bOf ly (j / 512) := by
    rw [bOf, Nat.div_div_eq_div_mul, pow_add]; norm_num
  have hb : bOf ly (j / 512) < 2 ^ ly.lf := Nat.mod_lt _ (by positivity)
  rw [onB_eq, Finset.sum_congr rfl fun b hb' => eqv_bitsOf _ (lt_of_mem_banks h hb'), e,
    Finset.sum_ite_eq]
  simp only [mem_banks h hb (by norm_num : 1 < 4)]

omit [Fintype E] in
theorem mask_value {j c y : ℕ} (hj : j < 2) (hc : c < 4) (hy : y < 8) (x : Fin 5) (J A : E)
    (P : ℕ → E) (hJ : J = if j = 1 then 1 else 0) (hA : A = if c = 1 then 1 else 0)
    (hP : ∀ i < 8, P i = if y = i then 1 else 0) :
    (if x.1 < 2 then 1 + J * (P 2 + P 3 + P 4 + A * P 4)
      else 1 + J * (P 1 + P 2 + P 3 + P 4 + A * (P 3 + P 4))) =
      if mask (4 * j + c) x y then 1 else 0 := by
  have hd : (4 * j + c) / 4 = j := by omega
  have hm : (4 * j + c) % 4 = c := by omega
  have h2 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [hP 1 (by norm_num), hP 2 (by norm_num), hP 3 (by norm_num), hP 4 (by norm_num), hJ, hA]
  unfold mask
  rw [hd, hm]
  by_cases hc1 : c = 1 <;> interval_cases j <;> interval_cases y <;> fin_cases x <;>
    simp [hc1, h2]

theorem topWeight_bitsOf (h : Fits ly) (ζ : E) (j : ℕ) (x : Fin 5) :
    topWeight ly ζ (bitsOf j) x =
      ζ ^ x.1 * if mask (kindOf ly (j / 512)) x (j / 64 % 8) then 1 else 0 := by
  unfold topWeight kindOf
  simp only []
  rw [mask_value (jOf_lt _) (cls_lt _) (Nat.mod_lt _ (by norm_num)) x _ _ (pl (bitsOf j))
    (onJ_bitsOf j) (Ab_bitsOf h j) fun i hi => pl_bitsOf j hi]

theorem G_bitsOf (h : Fits ly) (w : ℕ → ℕ → Fin 64 → E) (ζ : E) {j : ℕ}
    (hj : j < 2 ^ (9 + ly.fv)) :
    G ly w ζ (bitsOf j) = ∑ x : Fin 5, ζ ^ x.1 * err ly w x (j / 512) (j / 64 % 8) (zOf j) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have hB : extB ly w (bitsOf j) = fun x' => Btop w (kindOf ly (j / 512)) (instOf ly (j / 512)) x'
      (j / 64 % 8) (zOf j) := funext fun x' => ext_bitsOf _ hj
  rw [topWeight_bitsOf h, hB, extO, ext_bitsOf _ hj, err]
  split_ifs <;> simp

theorem chance_top (h : Fits ly) (w : ℕ → ℕ → Fin 64 → E)
    (hP : ¬ ∀ t < 2 ^ ly.fv, ∀ y < 8, ∀ z x, err ly w x t y z = 0) :
    Compressed.chance {d : E × (Fin (9 + ly.fv) → E) | (0 : E) = ∑ j ∈ range (2 ^ (9 + ly.fv)),
      eqv (9 + ly.fv) (fun k => if h : k < 9 + ly.fv then d.2 ⟨k, h⟩ else 0) j *
        G ly w d.1 (bitsOf j)} ≤ ((13 + ly.fv : ℕ) : ℚ) / Fintype.card E := by
  push Not at hP
  obtain ⟨t, ht, y, hy, z, x, hx⟩ := hP
  have hz := z.2
  have hj : z.1 + 64 * y + 512 * t < 2 ^ (9 + ly.fv) := by rw [pow_add]; norm_num; omega
  have e1 : (z.1 + 64 * y + 512 * t) / 512 = t := by omega
  have e2 : (z.1 + 64 * y + 512 * t) / 64 % 8 = y := by omega
  have e3 : zOf (z.1 + 64 * y + 512 * t) = z := Fin.ext (by simp only [zOf]; omega)
  let q : E[X] := ∑ x' : Fin 5, monomial x'.1 (err ly w x' t y z)
  have hq0 : q ≠ 0 := by
    intro h0
    have : q.coeff x.1 = err ly w x t y z := by
      simp only [q, finsetSum_coeff, coeff_monomial, Fin.val_inj]
      simp
    rw [h0, coeff_zero] at this
    exact hx this.symm
  have hqd : q.natDegree ≤ 4 :=
    natDegree_sum_le_of_forall_le _ _ fun x' _ => (natDegree_monomial_le _).trans (by omega)
  have hev : ∀ ζ, G ly w ζ (bitsOf (z.1 + 64 * y + 512 * t)) = q.eval ζ := fun ζ => by
    rw [G_bitsOf h w ζ hj, e1, e2, e3]
    simp only [q, eval_finsetSum, eval_monomial, mul_comm]
  have key := chance_fst_or_snd_le {ζ : E | q.eval ζ = 0}
    (fun ζ => {r : Fin (9 + ly.fv) → E | ∑ j ∈ range (2 ^ (9 + ly.fv)),
      eqv (9 + ly.fv) (fun k => if h : k < 9 + ly.fv then r ⟨k, h⟩ else 0) j *
        G ly w ζ (bitsOf j) = 0})
    (chance_roots q hq0 hqd) (y := ((9 + ly.fv : ℕ) : ℚ) / Fintype.card E) (by positivity)
    fun ζ hζ => chance_extension_zero _ (fun j => G ly w ζ (bitsOf j))
      ⟨_, hj, by rw [hev]; exact hζ⟩
  refine (chance_mono fun d hd => ?_).trans (key.trans (le_of_eq ?_))
  · exact Or.inr (Eq.symm hd)
  · push_cast; ring

section Carried
omit [Fintype E] [CharP E 2]
variable (w : ℕ → ℕ → Fin 64 → E) (k n : ℕ) (z : Fin 64)

theorem carVal_append (a b : List (Carried E)) :
    carVal w (a ++ b) k n z = carVal w a k n z + carVal w b k n z := by
  simp [carVal]

theorem carVal_flatMap {ι : Type} (l : List ι) (F : ι → List (Carried E)) :
    carVal w (l.flatMap F) k n z = (l.map fun i => carVal w (F i) k n z).sum := by
  induction l with
  | nil => simp [carVal]
  | cons a l ih => rw [List.flatMap_cons, carVal_append, ih]; simp

theorem carVal_lane (l : ℕ) (cw : E) :
    carVal w ([(0, .inl (24 + l), cw), (1, .inl (24 + l), cw)] ++
      (if l < 7 then [(4, .inl (49 + l), cw), (5, .inl (49 + l), cw)] else []) ++
      (if 17 ≤ l then [(5, .inl (39 + l), cw)] else [])) k n z =
    cw * ((if k = 0 ∨ k = 1 then w n (24 + l) z else 0) +
      (if (k = 4 ∨ k = 5) ∧ l < 7 then w n (49 + l) z else 0) +
      (if k = 5 ∧ 17 ≤ l then w n (39 + l) z else 0)) := by
  by_cases h7 : l < 7 <;> by_cases h17 : 17 ≤ l <;> by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;>
    by_cases h4 : k = 4 <;> by_cases h5 : k = 5 <;>
    first | omega | (simp [carVal, h7, h17, h0, h1, h4, h5, eq_comm (b := k)])

theorem carVal_constants (hk : k < 8) (i : ℕ) (c : E) :
    carVal w (constants i c) k n z = if k % 4 < 2 then c * bitOf (rc (k / 4) i) z else 0 := by
  interval_cases k <;> simp [carVal, constants]

theorem carVal_and (a b c : E) (y : ℕ) :
    carVal w [(2, .inl y, a), (2, .inl (8 + y), b), (2, .inl (16 + y), c)] k n z =
      if k = 2 then a * w n y z + b * w n (8 + y) z + c * w n (16 + y) z else 0 := by
  by_cases h : k = 2 <;> simp [carVal, h, eq_comm (b := k), add_assoc]

theorem row_value (hk : k < 8) (hna : k = 2 → 0 < ly.na) (wt : Fin 5 → E) (η : E) (p : ℕ → E) :
    ∑ x : Fin 5, η ^ (x.1 + 1) * ∑ y ∈ range 8, pl p y * Btop w k n x y z +
      ∑ x : Fin 5, wt x * ∑ y ∈ range 8, pl p y * Otop w k n x y z =
    ∑ x : Fin 5, ∑ y : Fin 5, η ^ (x.1 + 1) * pl p y * lin3 (Si w k n 5) x y z +
      carVal w (topCarried ly wt η p) k n z := by
  have hand : carVal w (if 0 < ly.na then (List.range 8).flatMap fun y =>
      [(2, .inl y, (wt 1 + wt 4 + η ^ 2) * pl p y), (2, .inl (8 + y), (wt 0 + wt 2 + η ^ 3) * pl p y),
        (2, .inl (16 + y), wt 0 * pl p y)] else []) k n z =
      if k = 2 then ∑ y ∈ range 8, ((wt 1 + wt 4 + η ^ 2) * pl p y * w n y z +
        (wt 0 + wt 2 + η ^ 3) * pl p y * w n (8 + y) z + wt 0 * pl p y * w n (16 + y) z) else 0 := by
    have lr : ∀ (m : ℕ) (f : ℕ → E), ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
      intro m f
      induction m with
      | zero => simp
      | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
    by_cases h2 : k = 2
    · rw [if_pos (hna h2), if_pos h2, carVal_flatMap]
      simp only [carVal_and, if_pos h2]
      exact lr _ _
    · rw [if_neg h2]
      split_ifs
      · rw [carVal_flatMap]
        simp only [carVal_and, if_neg h2]
        simp
      · simp [carVal]
  rw [topCarried, carVal_append, carVal_append, hand, carVal_constants w k n z hk, carVal_flatMap]
  simp only [carVal_flatMap, carVal_lane, ← Fin.sum_univ_def]
  generalize hL : lin3 (Si w k n 5) = L
  simp only [Btop, Bi, Otop, hL, lane]
  interval_cases k <;> simp [Fin.sum_univ_five, Finset.sum_range_succ] <;> ring

end Carried

theorem kindOf_lt (t : ℕ) : kindOf ly t < 8 := by
  have := jOf_lt (ly := ly) t
  have := cls_lt (ly := ly) (bOf ly t)
  unfold kindOf
  omega

theorem na_pos {t : ℕ} (h : kindOf ly t = 2) : 0 < ly.na := by
  have h1 := cls_lt (ly := ly) (bOf ly t)
  have h2 : cls ly (bOf ly t) = 2 := by unfold kindOf at h; omega
  unfold cls at h2
  split_ifs at h2 <;> omega

omit [Fintype E] [CharP E 2] in
theorem form_value (w : ℕ → ℕ → Fin 64 → E) (wt : Fin 5 → E) (c η : E) (p : ℕ → E) :
    ∑ x : Fin 5, η ^ (x.1 + 1) * extB ly w p x + ∑ x, wt x * extO ly w p x =
      formValue ly w 5 ⟨c, η, p, topCarried ly wt η p⟩ := by
  have pull : ∀ (a : Fin 5 → E) (F : Fin 5 → ℕ → Fin 64 → E),
      ∑ x, a x * ∑ t ∈ range (2 ^ ly.fv), eqT ly p t * ∑ z : Fin 64, eqv 6 p z * F x t z =
      ∑ t ∈ range (2 ^ ly.fv), eqT ly p t * ∑ z : Fin 64, eqv 6 p z * ∑ x, a x * F x t z := by
    intro a F
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
  simp only [extB, extO, ext, formValue]
  rw [pull, pull, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mul_add, row_value w _ _ z (kindOf_lt t) na_pos]

end Top

open Aggregate.Iop.Keccak.Top in
theorem tracks_top (hB : Bounds E (13 + ly.fv) κ δ) (h : Fits ly) (w : ℕ → ℕ → Fin 64 → E) :
    Tracks κ δ (∀ t < 2 ^ ly.fv, ∀ y < 8, ∀ z x, err ly w x t y z = 0)
      (fun g => g.claim = formValue ly w 5 g) (top ly) := by
  unfold top
  refine tracks_ground hB (by omega) le_rfl
    (Q := fun d : E × (Fin (9 + ly.fv) → E) => (0 : E) = ∑ j ∈ range (2 ^ (9 + ly.fv)),
      eqv (9 + ly.fv) (fun k => if h : k < 9 + ly.fv then d.2 ⟨k, h⟩ else 0) j *
        G ly w d.1 (bitsOf j)) (fun d => ?_) (fun hP d => ?_) (chance_top h w)
  · refine (tracks_rounds (fun k => 1 + if h : k < 9 + ly.fv then d.2 ⟨k, h⟩ else 0)
      (fun k => if h : k < 9 + ly.fv then d.2 ⟨k, h⟩ else 0) (deg ly) (9 + ly.fv)
      (fun k _ claim q hq => ?_) (G ly w d.1) (fun k _ => degIn_G h w d.1 k) 0).bind fun o => ?_
    · exact tracks_eqRound hB (n := deg ly k) (by unfold deg; split_ifs <;> omega)
        (by unfold deg; split_ifs <;> omega) _ claim q hq
    · refine ((tracks_close hB (topWeight ly d.1 o.2) (extB ly w o.2) o.1
        (∑ x, topWeight ly d.1 o.2 x * extO ly w o.2 x)).congr ?_ fun _ => Iff.rfl).bind
        fun c => tracks_ret ?_
      · simp only [G, mul_add, Finset.sum_add_distrib]
      · rw [form_value w _ c.1]
  · symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have ht : j / 512 < 2 ^ ly.fv := by
      rw [pow_add] at hj'
      omega
    rw [G_bitsOf h w _ hj']
    simp [hP _ ht _ (Nat.mod_lt _ (by norm_num : 0 < 8))]

end Aggregate.Iop.Keccak
