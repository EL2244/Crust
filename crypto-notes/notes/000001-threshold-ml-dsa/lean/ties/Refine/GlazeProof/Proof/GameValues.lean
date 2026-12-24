import Refine.GlazeProof.Proof.GameRelation
import Refine.GlazeProof.Proof.GameLists
/-! # Leaves and identities in the terms of the game -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset
open Common (Bytes Seed Dig fixed)
open Fips204.Keccak (encodeString)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Setting}

theorem numbers192 : level192.nu = 221 ∧ level192.nc = 56 ∧ level192.nr = 88 ∧ (∀ j < 146, level192.first j = j) ∧
    (∀ k < 5, level192.first (146 + k) = 146 + 11 * k) ∧ ∀ k < 5, level192.first (146 + 5 + k) = 201 + 4 * k := by decide +kernel

/-- A message of the right lengths has typed values. -/
theorem carries_of (m : Message) (h : Shaped level192 m) : ∃ π₀ : Glaze.Game.Proof, ∀ shown, Carries { π₀ with shown } m := by
  obtain ⟨n1, n2, -⟩ := numbers192
  refine ⟨⟨fun i => m.root.getD i 0, fun j r => m.test.getD (j * 83 + r) 0,
    fun c => m.later.getD (laterPlaces.idxOf (c.1.1.val, c.1.2.val)) 0,
    (fun j r => (m.q1.getD j []).getD r 0, fun j r => (m.q2.getD j []).getD r 0),
    (fun i g => m.v.getD (i * 221 + g) 0, fun i k u => m.vbar.getD ((i * 4 + k) * 27 + u) 0), m.nonce, fun _ => none⟩, fun shown =>
    ⟨(ofFn_getD _ h.root _).symm, (flat_of_list _ ?_ _).symm, (listed_of _ h.later).symm, (rows_of_list _ h.q1.1 h.q1.2 _).symm,
      (rows_of_list _ h.q2.1 h.q2.2 _).symm, (flat_of_list _ ?_ _).symm, (cube_of_list _ h.vbar _).symm, rfl⟩⟩
  · rw [h.test, n2]; rfl
  · rw [h.v, n1]; rfl

theorem col_eq (π : Glaze.Game.Proof) (m : Message) (h : Carries π m) (i : Fin 6) (g : ℕ) (hg : g < 221) (g' : Fin 224)
    (e : g'.val = g) (w : Fin 6 → Fin 4 → Fin 27 → Score) : Values.col (π.v.1, w) i g' = m.v.getD (i * 221 + g) 0 := by
  subst e
  rw [h.2.2.2.2.2.1, flat_getD _ _ _ i.2 hg, Values.col, dif_pos hg]

theorem combined_eq (π : Glaze.Game.Proof) (m : Message) (h : Carries π m) (x : Score) (i : Fin 6) (k : Fin 4) :
    combined level192 m x i k = (rowOf k (π.v.col i) (π.v.2 i k)).eval x := by
  obtain ⟨n1, n2, -⟩ := numbers192
  have hk := k.2
  rw [rowOf, through_eval, Fin.sum_univ_eq_sum_range (fun t => (if t < 56 then π.v.col i (Fin.ofNat _ (56 * k + t))
    else π.v.2 i k (Fin.ofNat _ (t - 56))) * (lagrange 83 t x : Score)) 83, show 83 = 56 + 27 from rfl, sum_range_add, combined, n1, n2]
  refine congrArg₂ (· + ·) (sum_congr rfl fun c hc => ?_) (sum_congr rfl fun t ht => ?_)
  · have := mem_range.1 hc
    rw [if_pos this]
    split
    · rename_i c1
      rw [col_eq π m h i (k * 56 + c) c1 _ (by show (56 * k.val + c) % 224 = _; omega) π.v.2]
      exact mul_comm _ _
    · rename_i c1
      rw [Values.col, dif_neg (by show ¬ (56 * k.val + c) % 224 < 221; omega)]
      exact (zero_mul _).symm
  · have : t < 27 := mem_range.1 ht
    rw [if_neg (by omega), h.2.2.2.2.2.2.1, show level192.queries = 27 from rfl, cube_getD _ _ _ _ i.2 k.2 this,
      show Fin.ofNat 27 (56 + t - 56) = ⟨t, this⟩ from Fin.ext (by show (56 + t - 56) % 27 = t; omega)]
    exact mul_comm _ _

theorem leaf_values (π : Glaze.Game.Proof) (m : Message) (h : Carries π m) (hc : m.cols.length = 27 * 64) (γ : List (List F))
    (e : List F) (n : ℕ) (hn : n < 27) (p : Fin 8192) :
    let y := Glaze.Game.leafValues (fun j k r => (γ.getD j []).getD (22 * k + r) 0) π.test (fun i => e.getD i 0) π.v p
      fun k r => m.cols.getD ((n * 4 + k) * 16 + r) 0
    leafValues level192 m e γ n (point p) = flat y.1 ++ List.ofFn y.2 := by
  intro y
  obtain ⟨n1, n2, n3, -⟩ := numbers192
  have ofFn_range : ∀ {α : Type} (n : ℕ) (f : ℕ → α), (List.range n).map f = List.ofFn fun i : Fin n => f i := fun n f =>
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  have rows : ((List.range 4).flatMap fun k => layer level192 m e (part m.cols ((n * 4 + k) * 16) 16) (point p) k) = flat y.1 := by
    rw [flat, List.flatMap, ofFn_range]
    refine congrArg (fun f => (List.ofFn f).flatten) (funext fun k => ?_)
    have hk := k.2
    have top : part m.cols ((n * 4 + k) * 16) 16 = List.ofFn fun r : Fin 16 => m.cols.getD ((n * 4 + k) * 16 + r) 0 := by
      rw [← ofFn_getD (n := 16) (part m.cols ((n * 4 + k) * 16) 16) (by simp [part, hc]; omega) 0]
      exact congrArg List.ofFn (funext fun r => part_getD _ _ _ _ r.2 _)
    have rhs : (fun i : Fin 6 => combined level192 m (point p) i k - eval (part m.cols ((n * 4 + k) * 16) 16) (e.getD i 0)) =
        fun i : Fin 6 => (rowOf k (π.v.col i) (π.v.2 i k)).eval (pointAt p) -
          ∑ r : Fin 16, (e.getD i 0 : Score) ^ r.val * m.cols.getD ((n * 4 + k) * 16 + r) 0 := by
      funext i
      rw [top, eval_ofFn, ← combined_eq π m h]
      exact congrArg₂ (· - ·) rfl (sum_congr rfl fun r _ => mul_comm _ _)
    rw [layer]
    erw [rhs]
    rw [top]
    refine Eq.trans ?_ (List.ofFn_add (n := 16) (m := 6) (f := y.1 k)).symm
    refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun r => ?_)) (congrArg (List.ofFn (n := 6)) (funext fun r : Fin 6 => ?_))
    · refine Eq.trans ?_ (dif_pos r.2).symm
      rfl
    · refine Eq.trans ?_ (dif_neg (by show ¬ 16 + r.val < 16; omega)).symm
      rw [show Fin.ofNat 6 ((Fin.natAdd 16 r).val - 16) = r from Fin.ext (by
        have := r.2; show (16 + r.val - 16) % 6 = r.val; omega)]
      rfl
  unfold leafValues
  dsimp only
  rw [rows, ofFn_range]
  refine congrArg (fun l => flat y.1 ++ l) (congrArg (List.ofFn (n := 20)) (funext fun j : Fin 20 => ?_))
  rw [n2, n3, h.2.1, show 56 + level192.queries = 83 from rfl, part_flat _ _ j.2, ← poly_eval]
  refine congrArg (_ - ·) ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => (γ.getD j []).getD i 0 * (flat y.1).getD i 0) (4 * 22), ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => sum_congr rfl fun r _ => ?_
  rw [finProdFinEquiv_apply_val, show r.val + 22 * k.val = k.val * 22 + r.val by ring, flat_getD _ _ _ k.2 r.2, Nat.mul_comm]
  rfl

theorem identities_iff (K : Naming Γ) (b s d x) (π : Glaze.Game.Proof) (m : Message) (h : Carries π m) (γ : List (List F))
    (sγ : Sized γ 5 762) (e : List F) (he : Points level192 e) : Checks level192 (inputOf K b s d x) m γ e ↔
    Identities (Γ := Γ) (b, s, d, x, π.root, π.test, π.later) (fun j => mixOf (γ.getD j [])) π.q (fun i => e.getD i 0) π.v.1 := by
  obtain ⟨n1, n2, n3, f1, f2, f3⟩ := numbers192
  refine Iff.trans ⟨fun c (j : Fin 5) (i : Fin 6) => c j j.2 i i.2, fun c j hj i hi => c ⟨j, hj⟩ ⟨i, hi⟩⟩ (forall₂_congr fun j i => ?_)
  have hj := j.2
  have lγ : (γ.getD j []).length = 762 := by
    rw [List.getD_eq_getElem _ _ (by rw [sγ.1]; exact j.2)]; exact sγ.2 _ (List.getElem_mem _)
  have far : 2 ^ 20 ≤ (e.getD i 0).val := by
    rw [List.getD_eq_getElem _ _ (by rw [he.1]; exact i.2)]; exact he.2.2 _ (List.getElem_mem _)
  generalize hz : e.getD i 0 = z at far ⊢
  have nz : z ≠ 0 := fun h0 => by simp [h0] at far
  have op : (inputOf K b s d x).opened = listed x leafPlaces := rfl
  have q1 : m.q1.getD j [] = List.ofFn (π.q.1 j) := by
    rw [h.2.2.2.1, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hj), List.getElem_ofFn]
  have q2 : m.q2.getD j [] = List.ofFn (π.q.2 j) := by
    rw [h.2.2.2.2.1, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hj), List.getElem_ofFn]
  have lv : m.v.length = 6 * 221 := by rw [h.2.2.2.2.2.1, flat_length]
  have hi := i.2
  have val : ∀ t k sh, level192.columns t = k + 1 → 16 * (k + 1) + 6 - (level192.degree t + 1) = sh → level192.first t + k < 221 →
      value level192 m e i t = ∑ c ∈ range k, m.v.getD (i * 221 + (level192.first t + c)) 0 * z ^ (16 * c) +
        m.v.getD (i * 221 + (level192.first t + k)) 0 * z ^ (16 * k) / z ^ sh := by
    intro t k sh h1 h2 h3
    have lp : (part m.v (i * 221 + level192.first t) k).length = k := by simp [part, lv]; omega
    simp only [value, h1, n1, hz, Nat.add_sub_cancel, show level192.points = 6 from rfl, h2, eval, lp, ← pow_mul, Nat.add_assoc]
    refine congrArg (· + _) (sum_congr rfl fun c hc => ?_)
    rw [part_getD _ _ _ _ (mem_range.1 hc), Nat.add_assoc]
  have rows : (fun r : Fin 146 => Values.col (π.v.1, 0) i (r.castLE (by norm_num)) + (added x π.later r).eval (z : Score)) =
      fun r : Fin 146 => value level192 m e i r + ∑ c ∈ range 16,
        offsets (inputOf K b s d x).opened m.later (r, c) * lagrange (16 + level192.points) c z := by
    funext r
    have hr := r.2
    rw [val r 0 0 (by simp [Level.columns, Level.degree, hr]; rfl) (by simp [Level.degree, hr]; rfl) (by rw [f1 _ hr]; omega),
      f1 _ hr, col_eq π m h i r (by omega) _ rfl, added, through_eval,
      Fin.sum_univ_eq_sum_range (fun t => (if h : t < 16 then offset x π.later (r, ⟨t, h⟩) else 0) * (lagrange 22 t z : Score)) 22,
      show 22 = 16 + 6 from rfl, sum_range_add, op, h.2.2.1]
    refine congrArg₂ (· + ·) (by simp) ?_
    rw [sum_eq_zero (s := range 6) fun t _ => by rw [dif_neg (by omega), zero_mul], add_zero]
    refine sum_congr rfl fun c hc => ?_
    rw [dif_pos (mem_range.1 hc), ← offsets_listed]
    rfl
  have m1 : maskOne (z : Score) (Values.col (π.v.1, 0) i) j = value level192 m e i (146 + j) := by
    rw [val _ 10 8 (by rw [Level.columns, Level.degree, if_neg (by omega), if_pos (by show _ < 146 + 5; omega)]; rfl)
      (by rw [Level.degree, if_neg (by omega), if_pos (by show _ < 146 + 5; omega)]; rfl) (by rw [f2 _ hj]; omega), f2 _ hj, maskOne, sum_range_succ]
    refine congrArg₂ (· + ·) (sum_congr rfl fun c hc => ?_) ?_
    · have := mem_range.1 hc
      rw [if_pos this, col_eq π m h i (146 + 11 * j + c) (by omega) _ (Nat.mod_eq_of_lt (by omega))]
    · rw [if_neg (by omega), col_eq π m h i (146 + 11 * j + 10) (by omega) _ (Nat.mod_eq_of_lt (by omega)), mul_div_assoc,
        show 16 * 10 = 152 + 8 from rfl, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ nz)]
  have m2 : maskTwo (z : Score) (Values.col (π.v.1, 0) i) j = value level192 m e i (146 + level192.reps + j) := by
    rw [show level192.reps = 5 from rfl, val _ 3 12 (by
        rw [Level.columns, Level.degree, if_neg (by omega), if_neg (by show ¬ _ < 146 + 5; omega)]; rfl)
      (by rw [Level.degree, if_neg (by omega), if_neg (by show ¬ _ < 146 + 5; omega)]; rfl) (by rw [f3 _ hj]; omega), f3 _ hj,
      maskTwo, sum_range_succ]
    refine congrArg₂ (· + ·) (sum_congr rfl fun c hc => ?_) ?_
    · have := mem_range.1 hc
      rw [if_pos this, col_eq π m h i (201 + 4 * j + c) (by omega) _ (Nat.mod_eq_of_lt (by omega))]
    · rw [if_neg (by omega), col_eq π m h i (201 + 4 * j + 3) (by omega) _ (Nat.mod_eq_of_lt (by omega)), mul_div_assoc,
        show 16 * 3 = 36 + 12 from rfl, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ nz)]
  have bs : (fun c : Fin 16 => (basis c).eval (z : Score)) = fun c : Fin 16 => lagrange 16 c z := by
    funext c
    rw [basis, through_eval, sum_eq_single c (fun t _ ht => by rw [Pi.single_eq_of_ne ht, zero_mul]) (by simp), Pi.single_eq_same,
      one_mul]
  have vn : vanish.eval (z : Score) = ∏ t ∈ range 16, (z - (t + 1 : ℕ)) := by
    simp only [vanish, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have ov : overΩ (poly (π.q.2 j) * Polynomial.X) = ∑ t ∈ range 16, eval (List.ofFn (π.q.2 j)) (t + 1 : ℕ) * (t + 1 : ℕ) := by
    simp only [overΩ, Polynomial.eval_mul, Polynomial.eval_X, poly_eval]
  simp only [hz]
  rw [rows, m1, m2, bs, vn, ov, poly_eval, poly_eval, mix_targets _ lγ K b s d x]
  have a1 := mix_rules _ lγ fun r => value level192 m e i r + ∑ c ∈ range 16,
    offsets (inputOf K b s d x).opened m.later (r, c) * lagrange (16 + level192.points) c z
  have a2 := mix_spread _ lγ K b s d x (fun c => lagrange 16 c z) fun r => value level192 m e i r + ∑ c ∈ range 16,
    offsets (inputOf K b s d x).opened m.later (r, c) * lagrange (16 + level192.points) c z
  unfold Relations
  dsimp only
  rw [q1, q2, ← a1, ← a2]
theorem identities (K : Naming Γ) (b s d x) (π : Glaze.Game.Proof) (m : Message) (h : Carries π m) (γ : List (List F))
    (sγ : Sized γ 5 762) (e : List F) (he : Points level192 e) (c : Checks level192 (inputOf K b s d x) m γ e) :
    Identities (Γ := Γ) (b, s, d, x, π.root, π.test, π.later) (fun j => mixOf (γ.getD j [])) π.q (fun i => e.getD i 0) π.v.1 :=
  (identities_iff K b s d x π m h γ sγ e he).1 c

end Refine.Glaze.Argument
