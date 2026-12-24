import Refine.GlazeNamed.Argument.Proof.GameForms
import Glaze.Centred.Game.Proof.Premises.Shells
/-! # Each law of the game is a global constraint -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset MvPolynomial
open Common (Bytes Seed Dig fixed)
open Fips204.Keccak (encodeString)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Glaze.Game.Setting}

/-- The laws in the order of the global constraints. -/
def lawList : List Law :=
  (List.finRange 128).map .kappa ++
  [.norm, .one false, .index false, .one true, .index true, .split, .ends false, .ends true] ++
  (List.finRange 256).map .product ++ [.pad, .room false, .room true] ++ (List.finRange 257).map .rotate ++
  [.cut, .quotient, .score] ++ (List.finRange 4).map .link
theorem lawList_place : lawList.map lawPlace = List.range 659 := by decide +kernel
theorem mem_lawList (l : Law) : l ∈ lawList := by
  rcases l with t | _ | (_ | _) | (_ | _) | _ | (_ | _) | t | _ | (_ | _) | t | _ | _ | _ | j <;> simp [lawList]
theorem sum_laws (f : Law → Score) : ∑ l, f l = (lawList.map f).sum := by
  rw [← List.sum_toFinset f (List.Nodup.of_map lawPlace (lawList_place ▸ List.nodup_range))]
  exact sum_congr (eq_univ_iff_forall.2 fun l => List.mem_toFinset.2 (mem_lawList l)).symm fun _ _ => rfl
theorem combine_laws (γ : List F) (h : γ.length = 762) (g : Law → F) :
    combine (γ.drop 103) (lawList.map g) = ∑ l, mixOf γ (.inr l) * g l := by
  have n : lawList.length = 659 := by simpa using congrArg List.length lawList_place
  rw [sum_laws, combine]
  congr 1
  refine List.ext_getElem (by simp [n, h]) fun i h1 h2 => ?_
  have hi : i < lawList.length := by simpa using h2
  have p : lawPlace lawList[i] = i := by
    have := List.getElem_of_eq lawList_place (i := i) (by simpa using hi)
    simpa using this
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_drop, mixOf, p]
  rw [List.getD_eq_getElem _ _ (by omega)]

/-- The global constraint of a law. -/
def globalOf (s : Input) : Law → Global
  | .kappa t => ⟨fun r => r.one (key t) -
      if t.val = 0 then r.digits keyDigit 0 5 else r.digits keyDigit (5 + 3 * (t.val - 1)) 3, 0⟩
  | .norm => ⟨fun r => ∑ t ∈ range 257, ∑ k ∈ range 4, ∑ k' ∈ range 4, 9 ^ (k + k') * r.two (aDigit k t) (aDigit k' t) +
      r.digits digit 0 8, (4101 ^ 2 - half 8 : ℤ)⟩
  | .one false => ⟨fun r => ∑ t ∈ range 32, r.one (hotJ t), 1⟩
  | .index false => ⟨fun r => ∑ t ∈ range 32, ((t + 32 - s.shifts.getD 0 0) % 32 : ℕ) * r.one (hotJ t) - r.one (tail 0), 0⟩
  | .one true => ⟨fun r => ∑ t ∈ range 32, r.one (hotJ' t), 1⟩
  | .index true => ⟨fun r => ∑ t ∈ range 32, ((t + 32 - s.shifts.getD 1 0) % 32 : ℕ) * r.one (hotJ' t) - r.one (tail 1), 0⟩
  | .split => ⟨fun r => ∑ u ∈ range 32, r.one (hotH u) - r.one (hotJ 31), 0⟩
  | .ends false => ⟨fun r => r.one (vecK 257) - r.shellEnd s.low - r.digits digit 8 4, half 4⟩
  | .ends true => ⟨fun r => r.shellEnd s.high - r.one (vecK 257) - r.digits digit 12 4, half 4⟩
  | .product t => ⟨fun r => r.one (vecK t) - ∑ m ∈ range 256, turned s.challenge m t * r.kappa m, 0⟩
  | .pad => ⟨fun r => r.one (vecK 256) - r.digits digit 16 6, half 6⟩
  | .room false => ⟨fun r => -r.kk - r.digits digit 22 6, (half 6 - s.b ^ 2 : ℤ)⟩
  | .room true => ⟨fun r => r.kk + 2 * r.one (vecK 256) - r.digits digit 28 6, (half 6 + s.b ^ 2 : ℤ)⟩
  | .rotate t => ⟨fun r => r.one (vecF t) - ∑ i ∈ range 257, s.rotation.getD (257 * t + i) 0 * r.a i, 0⟩
  | .cut => ⟨fun r => ∑ t ∈ range 257, r.two (vecK t) (vecF t) - 9 ^ 6 * r.one (vecF 257) - r.digits digit 42 6, 0⟩
  | .quotient => ⟨fun r => r.one (vecF 257) - r.digits digit 34 8, 0⟩
  | .score => ⟨fun r => s.m0 * r.two (vecK 257) (vecF 257) - r.one (tail 2) - r.digits digit 48 10 - 99514690 * r.one (digit 58),
      -s.sent - s.halfB2⟩
  | .link j => ⟨fun r => r.one (tail (3 + j)) + s.lambda.getD j 0 * r.one (tail 2), s.links.getD j 0⟩
theorem range_fin {α : Type} (n : ℕ) (f : ℕ → α) : (List.range n).map f = (List.finRange n).map fun t => f t.val := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl
theorem globals_eq (s : Input) : globals s = lawList.map (globalOf s) := by
  simp only [globals, lawList, List.map_append, List.map_map, range_fin]
  rfl

theorem getD_flat_at {α : Type} {m n : ℕ} (x : Fin m → Fin n → α) (d : α) (t : Fin m) (i : Fin n) :
    (flat x).getD (n * t + i) d = x t i := by
  induction m with
  | zero => exact t.elim0
  | succ m ih =>
    rw [flat, List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun t => ?_) t
    · rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]; simp
    · rw [List.getD_append_right _ _ _ _ (by simp [Nat.mul_succ]; omega), List.length_ofFn, Fin.val_succ,
        show n * (t.val + 1) + i.val - n = n * t.val + i.val by rw [Nat.mul_succ]; omega]
      exact ih (fun i => x i.succ) t
theorem getD_ofFn_fin {α : Type} {n : ℕ} (x : Fin n → α) (d : α) (i : Fin n) : (List.ofFn x).getD i d = x i := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp
theorem ends_cast (e : ℕ → ℤ) (h : ∀ t, 0 ≤ e t) (t : ℕ) (ht : t < 63) :
    ((((List.range 63).map fun t => (e t).toNat).getD t 0 : ℕ) : F) = (e t : Score) := by
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, List.getElem_range, ← Int.cast_natCast, Int.toNat_of_nonneg (h t)]
theorem lowEnd_nonneg (t : ℕ) : 0 ≤ lowEnd t :=
  Int.floor_nonneg.2 (mul_nonneg (by norm_num) (Prem.end_spec t).1)
theorem highEnd_nonneg (t : ℕ) : 0 ≤ highEnd t :=
  Int.ceil_nonneg (mul_nonneg (by norm_num) (Prem.end_spec (t + 1)).1)
theorem b_nonneg (ρ : Row) : 0 ≤ ρ.b := by
  have := Real.log_pos (x := 2) (by norm_num)
  exact Int.floor_nonneg.2 (by unfold Row.scale; positivity)
theorem Is.bound (e : ℕ → ℤ) (h : ∀ t, 0 ≤ e t) :
    Is (∑ t ∈ range 31, (e t : Form) * Glaze.Game.entry (1696 + t) +
      ∑ u ∈ range 32, (e (31 + u) : Form) * Glaze.Game.entry (1760 + u))
      (fun R => R.shellEnd ((List.range 63).map fun t => (e t).toNat)) 0 := by
  refine ((Is.sum _ fun t ht => Is.scale (e t) (map_intCast _ _).symm (Is.at 106 t rfl (by have := mem_range.1 ht; omega))).add
    (Is.sum _ fun u hu => Is.scale (e (31 + u)) (map_intCast _ _).symm
      (Is.at 110 u rfl (by have := mem_range.1 hu; omega)))).congr (fun R => ?_) (add_zero _)
  refine congrArg₂ (· + ·) (sum_congr rfl fun t ht => ?_) (sum_congr rfl fun u hu => ?_)
  · exact congrArg (· * R.one (hotJ t)) (ends_cast e h t (by have := mem_range.1 ht; omega)).symm
  · exact congrArg (· * R.one (hotH u)) (ends_cast e h (31 + u) (by have := mem_range.1 hu; omega)).symm
theorem Is.length : Is (∑ t ∈ range 257, Glaze.Game.entry (1792 + t) ^ 2) (fun R => R.kk) 0 :=
  .sum _ fun t ht => by
    have := mem_range.1 ht
    rw [pow_two]
    exact .pair 112 t 112 t rfl (by omega) rfl (by omega) rfl
theorem Is.kappa (t : Fin 256) : Is (if t.val < 128 then Glaze.Game.entry (1104 + t) else if t.val = 128 then 0
    else -Glaze.Game.entry (1104 + (256 - t))) (fun R => R.kappa t) 0 := by
  have := t.isLt
  unfold Reading.kappa
  split_ifs
  exacts [.at 69 _ rfl (by omega), .zero, .neg (.at 69 _ rfl (by omega))]
theorem turned_sum (c : Fin 256 → ℤ) (t : Fin 256) (κ : ℕ → F) :
    ∑ e : Fin 256, (c e : F) * (if e ≤ t then κ (t - e).val else -κ (t - e).val) =
      ∑ m ∈ range 256, turned (List.ofFn c) m t * κ m := by
  rw [← Fin.sum_univ_eq_sum_range (fun m => (turned (List.ofFn c) m t : F) * κ m)]
  refine Fintype.sum_equiv (Equiv.subLeft t) _ _ fun e => ?_
  have v : (t - e).val = (256 - e.val + t.val) % 256 := Fin.val_sub t e
  have := e.isLt
  have := t.isLt
  rw [Equiv.subLeft_apply, turned]
  by_cases h : e ≤ t
  · have h' : e.val ≤ t.val := h
    rw [if_pos h, if_pos (by omega), show t.val - (t - e).val = e.val by omega, getD_ofFn_fin]
  · have h' : ¬ e.val ≤ t.val := h
    rw [if_neg h, if_neg (by omega), show t.val + 256 - (t - e).val = e.val by omega, getD_ofFn_fin]
    push_cast; ring
theorem shift_val (t : ℕ) (δ : ZMod 32) : ((t : ZMod 32) - δ).val = (t + 32 - δ.val) % 32 := by
  have := δ.val_lt
  rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val]
  congr 2
  exact (add_zero _).symm

theorem law_is (K : Naming Γ) (b s d x) (l : Law) :
    Is (l.form (Γ.row (Shown.size s)) s) (globalOf (inputOf K b s d x) l).form (-(globalOf (inputOf K b s d x) l).target) := by
  obtain ⟨n, ct, c, O, δ, δ', lam, o, ℓ, sz⟩ := s
  have nat (k : ℕ) : Is (k : Form) (fun _ => 0) k := .const _ (map_natCast _ _).symm
  have bb : Is (((Γ.row sz).b : Form) ^ 2) (fun _ => 0) (((Γ.row sz).b : Score) ^ 2) := .const _ (by rw [map_pow, map_intCast])
  have bn : (((Γ.row sz).b.toNat : ℕ) : ℤ) = (Γ.row sz).b := Int.toNat_of_nonneg (b_nonneg _)
  have r4 : ((reach 4 : ℕ) : Score) = (half 4 : ℤ) := by rw [show half 4 = (reach 4 : ℕ) by decide, Int.cast_natCast]
  have r6 : ((reach 6 : ℕ) : Score) = (half 6 : ℤ) := by rw [show half 6 = (reach 6 : ℕ) by decide, Int.cast_natCast]
  have r8 : ((reach 8 : ℕ) : Score) = (half 8 : ℤ) := by rw [show half 8 = (reach 8 : ℕ) by decide, Int.cast_natCast]
  have hot (f n : ℕ) (e : n = 16 * f) (h : n ≤ 2000) :
      Is (∑ t ∈ range 32, Glaze.Game.entry (n + t)) (fun R => ∑ t ∈ range 32, R.one (entry f t)) 0 :=
    .sum _ fun t ht => .at f t (by omega) (by have := mem_range.1 ht; omega)
  have index (f n : ℕ) (e : n = 16 * f) (h : n ≤ 2000) (δ : ZMod 32) :
      Is (∑ t ∈ range 32, ((((t : ZMod 32) - δ).val : ℕ) : Form) * Glaze.Game.entry (n + t))
        (fun R => ∑ t ∈ range 32, ((t + 32 - δ.val) % 32 : ℕ) * R.one (entry f t)) 0 :=
    .sum _ fun t ht => .scale _ (by rw [shift_val, map_natCast]) (.at f t (by omega) (by have := mem_range.1 ht; omega))
  rcases l with t | _ | (_ | _) | (_ | _) | _ | (_ | _) | t | _ | (_ | _) | t | _ | _ | _ | j
  · have := t.isLt
    by_cases h : t = 0
    · subst h
      exact ((Is.at 69 0 rfl (by omega)).sub (Is.digits 77 0 5 rfl (by omega))).congr (fun R => rfl) (by simp [globalOf])
    · have h' : t.val ≠ 0 := fun e => h (Fin.ext e)
      simp only [Law.form, globalOf, if_neg h, if_neg h']
      exact ((Is.at 69 t rfl (by omega)).sub (Is.digits 77 (5 + 3 * (t.val - 1)) 3 (by omega) (by omega))).congr
        (fun R => rfl) (by simp)
  · refine ((((Is.sum _ fun t ht => Is.square t (mem_range.1 ht)).add (Is.digits 102 0 8 rfl (by omega))).add (nat (reach 8))).sub
      (Is.const (4101 ^ 2) (by rw [map_pow, map_ofNat]))).congr (fun R => ?_) ?_
    · rw [add_zero, sub_zero]; rfl
    · simp only [globalOf, r8]; push_cast; ring
  · exact ((hot 106 1696 rfl (by omega)).sub (Is.const 1 (map_one _).symm)).congr (fun R => sub_zero _) (zero_sub _)
  · exact ((hot 108 1728 rfl (by omega)).sub (Is.const 1 (map_one _).symm)).congr (fun R => sub_zero _) (zero_sub _)
  · exact ((index 106 1696 rfl (by omega) δ).sub (Is.at 68 0 rfl (by omega))).congr (fun R => rfl) (by simp [globalOf])
  · exact ((index 108 1728 rfl (by omega) δ').sub (Is.at 68 1 rfl (by omega))).congr (fun R => rfl) (by simp [globalOf])
  · exact ((hot 110 1760 rfl (by omega)).sub (Is.at 106 31 rfl (by omega))).congr (fun R => rfl) (by simp [globalOf])
  · exact ((((Is.at 112 257 rfl (by omega)).sub (Is.bound lowEnd lowEnd_nonneg)).sub (Is.digits 102 8 4 rfl (by omega))).sub
      (nat (reach 4))).congr (fun R => sub_zero _) (by simp [globalOf, r4])
  · exact ((((Is.bound highEnd highEnd_nonneg).sub (Is.at 112 257 rfl (by omega))).sub (Is.digits 102 12 4 rfl (by omega))).sub
      (nat (reach 4))).congr (fun R => sub_zero _) (by simp [globalOf, r4])
  · have := t.isLt
    have p : Is (JointTest.polyMul (fun t : Fin 256 => if t.val < 128 then Glaze.Game.entry (1104 + t)
        else if t.val = 128 then 0 else -Glaze.Game.entry (1104 + (256 - t))) (fun k => (c k : Form)) t)
        (fun R => ∑ e : Fin 256, (c e : F) * (if e ≤ t then R.kappa (t - e).val else -R.kappa (t - e).val)) 0 := by
      refine .sum _ fun e _ => ?_
      rw [mul_comm]
      refine .scale _ (map_intCast _ _).symm ?_
      split_ifs
      exacts [.kappa _, .neg (.kappa _)]
    exact ((Is.at 112 t rfl (by omega)).sub p).congr (fun R => by
      simp only [globalOf, inputOf]
      exact congrArg (R.one (vecK t) - ·) (turned_sum c t R.kappa)) (by simp [globalOf])
  · exact (((Is.at 112 256 rfl (by omega)).sub (Is.digits 102 16 6 rfl (by omega))).sub (nat (reach 6))).congr
      (fun R => sub_zero _) (by simp [globalOf, r6])
  · refine (((bb.sub Is.length).sub (Is.digits 102 22 6 rfl (by omega))).sub (nat (reach 6))).congr (fun R => ?_) ?_
    · rw [sub_zero, zero_sub]; rfl
    · simp only [globalOf, inputOf, bn, r6]; push_cast; ring
  · refine ((((Is.scale 2 (map_ofNat _ _).symm (Is.at 112 256 rfl (by omega))).sub (bb.sub Is.length)).sub
      (Is.digits 102 28 6 rfl (by omega))).sub (nat (reach 6))).congr (fun R => ?_) ?_
    · rw [sub_zero, zero_sub, sub_neg_eq_add, add_comm]; rfl
    · simp only [globalOf, inputOf, bn, r6]; push_cast; ring
  · have := t.isLt
    refine ((Is.at 129 t rfl (by omega)).sub (Is.sum univ fun i : Fin 257 => fun _ =>
      Is.scale (O t i) (map_intCast _ _).symm (Is.dir i i.isLt))).congr (fun R => ?_) (by simp [globalOf])
    simp only [globalOf, inputOf]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((flat O).getD (257 * t + i) 0 : F) * R.a i)]
    simp only [getD_flat_at]
    rfl
  · exact (((Is.sum _ fun t ht => Is.pair 112 t 129 t rfl (by have := mem_range.1 ht; omega) rfl (by have := mem_range.1 ht; omega)
      rfl).sub (Is.scale _ (nine_C 6) (Is.at 129 257 rfl (by omega)))).sub (Is.digits 102 42 6 rfl (by omega))).congr
      (fun R => rfl) (by simp [globalOf])
  · exact ((Is.at 129 257 rfl (by omega)).sub (Is.digits 102 34 8 rfl (by omega))).congr (fun R => rfl) (by simp [globalOf])
  · have m : Is (((Γ.row sz).m₀ : Form) * Glaze.Game.entry 2049 * Glaze.Game.entry 2321)
        (fun R => ((Γ.row sz).m₀ : Score) * R.two (entry 112 257) (entry 129 257)) 0 := by
      rw [mul_assoc]; exact .scale _ (map_natCast _ _).symm (.pair 112 257 129 257 rfl (by omega) rfl (by omega) rfl)
    refine ((((((Is.const o rfl).sub (Is.at 68 2 rfl (by omega))).add (Is.const (Γ.row sz).half (map_intCast _ _).symm)).add m).sub
      (Is.digits 102 48 10 rfl (by omega))).sub (Is.scale 99514690 (map_ofNat _ _).symm (Is.at 102 58 rfl (by omega)))).congr
      (fun R => ?_) ?_
    · rw [add_zero, zero_sub, neg_add_eq_sub]; rfl
    · simp only [globalOf, inputOf]; ring
  · have := j.isLt
    refine (((Is.at 68 (3 + j) (by omega) (by omega)).add (Is.scale (lam j) rfl (Is.at 68 2 rfl (by omega)))).sub
      (Is.const (ℓ j) rfl)).congr (fun R => ?_) ?_
    · exact (sub_zero _).trans (congrArg (R.one (tail (3 + j)) + · * R.one (tail 2)) (getD_ofFn_fin lam 0 j).symm)
    · rw [add_zero, zero_sub]; exact congrArg (- ·) (getD_ofFn_fin ℓ 0 j).symm

end Refine.Glaze.Argument
