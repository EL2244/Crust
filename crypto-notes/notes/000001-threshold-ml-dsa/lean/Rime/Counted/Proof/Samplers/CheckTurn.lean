import Rime.Counted.Proof.Samplers.Accept
import Rime.Counted.Proof.Samplers.CheckLow
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q scale modq image)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ}
set_option maxRecDepth 20000
set_option exponentiation.threshold 400
namespace Samplers
theorem abs_shift {x : ℤ} (h : |x| < 2 ^ (k + b)) : |x / 2 ^ k| < 2 ^ (b + 1) := by
  have p : (0 : ℤ) < 2 ^ k := by positivity
  have p' : (0 : ℤ) < 2 ^ b := by positivity
  rw [abs_lt, pow_add] at *
  have := Int.ediv_lt_of_lt_mul p (show x < 2 ^ b * 2 ^ k by linarith)
  have := Int.le_ediv_of_mul_le p (show -2 ^ b * 2 ^ k ≤ x by linarith)
  constructor <;> linarith
theorem abs_lt_of_size {z : ℤ} (h : sized (b + 3) z w) : |z| < 2 ^ b := by rw [Int.abs_eq_natAbs]; exact_mod_cast abs_of_size h
theorem shift_made (k : ℕ) : Made (k + 2 * wd k + 41) fun c => ∀ b E (x : ℤ) w, sized (k + b + 3) x w →
    Ev E w (x / 2 ^ k) (sized (b + 5)) c (6 * k + 4 * b + 2 * wd k + 70) :=
  ⟨_, fun b E x w p => by
    have : Has _ x w := ⟨p⟩; have : Fixed k := ⟨⟩
    have h := (inferInstance : Ev E w (signed (x < 0) (if x < 0 then (x.natAbs + 2 ^ k - 1) / 2 ^ k else x.natAbs / 2 ^ k)) _ _ _)
    rw [ediv_nat, Nat.cast_pow, Nat.cast_ofNat] at h
    exact (h.tight (size_abs (abs_shift (abs_lt_of_size p)))).le (by omega), Sized.out.trans (by simp only [wd_eq, sz, Nat.size_pow]; omega)⟩
theorem ev_shift {x : ℤ} (k b : ℕ) (h : Ev E v x (sized a) c m) (l : a ≤ k + b + 3 := by decide +kernel) :
    Ev E v (x / 2 ^ k) (sized (b + 5)) (.comp (shift_made k).code c) (m + (6 * k + 4 * b + 2 * wd k + 70) + 1) :=
  h.comp fun w p => (shift_made k).spec b E x w (sized_le l p)
def rootStep (z : (ℕ × ℕ) × ℕ) : ℕ := if (z.2 + 2 ^ (27 - z.1.2)) ^ 2 ≤ z.1.1 then z.2 + 2 ^ (27 - z.1.2) else z.2
theorem rootStep_made : Made 70 fun c => ∀ E (z : _root_.Cost.Held (both (both (sized 57) (upto 27)) (sized 29))), Ev E z.w (rootStep z.a) (sized 31) c 1300 :=
  ⟨_, fun E z => (Ev.once (x := (z.a.1.1, z.a.2, z.a.2 + 2 ^ (27 - z.a.1.2))) (f := fun y => if y.2.2 ^ 2 ≤ y.1 then y.2.2 else y.2.1) (r' := sized _)
    inferInstance fun _ => inferInstance).mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem root_made : Made 102 fun c => ∀ E (x : ℕ) w, sized 57 x w → Ev E w x.sqrt (sized 29) c 37500 :=
  ⟨_, fun E x w p => by
    have l : x < 2 ^ 56 := size_lt.1 (sized_num.1 p).2
    refine (Ev.upTo (n := 28) (c := rootStep_made.code) (m := 1300) (fun i s => ∃ r, s = num r ∧ r ^ 2 ≤ x ∧ x < (r + 2 ^ (28 - i)) ^ 2 ∧ r + 2 ^ (28 - i) ≤ 2 ^ 28)
      (ev_num 0 1) (fun _ e => ⟨0, e.1, by simp, by simpa using l, by simp⟩) (fun i hi s ⟨r, e, g₁, g₂, g₃⟩ => ?_) fun s ⟨r, e, g₁, g₂, g₃⟩ => ?_).le
      (by decide +kernel)
    · have t : 2 ^ (28 - i) = 2 * 2 ^ (27 - i) := by rw [← pow_succ']; congr 1; omega
      have := Nat.two_pow_pos (27 - i)
      refine (rootStep_made.spec E ⟨((x, i), r), pair (pair w (num i)) s, ⟨p, rfl, show i ≤ 27 by omega⟩, e, e ▸ size_lt.2 (by omega)⟩).as fun _ q => ⟨_, q.1, ?_⟩
      rw [show 28 - (i + 1) = 27 - i by omega, rootStep]; dsimp only; split_ifs with h
      · exact ⟨h, by rw [add_assoc, ← two_mul, ← t]; exact g₂, by omega⟩
      · exact ⟨g₁, not_le.1 h, by omega⟩
    · have : r = x.sqrt := Nat.eq_sqrt'.2 ⟨g₁, by simpa using g₂⟩
      exact sized_num.2 ⟨this ▸ e, size_lt.2 (by simp at g₃; omega)⟩, Sized.out.trans (by decide +kernel)⟩

def psiStep (x p i : ℕ) : ℕ := 2 ^ 30 + (x * p / 2 ^ 30 + 1) * (2 ^ 40 / ((2 * (24 - i) + 1) * (2 * (24 - i) + 2)) + 1) / 2 ^ 40 + 1
def psiTo (x i : ℕ) : ℕ := (List.range i).foldl (psiStep x) (2 ^ 31)
theorem psiTo_succ (x i : ℕ) : psiTo x (i + 1) = psiStep x (psiTo x i) i := by simp [psiTo, List.range_succ]
theorem psiTo_mono {x y : ℕ} (h : x ≤ y) : ∀ i, psiTo x i ≤ psiTo y i
  | 0 => le_rfl
  | i + 1 => by have := psiTo_mono h i; simp only [psiTo_succ, psiStep]; gcongr
theorem psiTo_lt {x : ℕ} (h : x ≤ 2 ^ 36 + 1) (i : ℕ) (l : i ≤ 24) : psiTo x i < 2 ^ 42 :=
  (psiTo_mono h i).trans_lt ((by decide +kernel : ∀ i ≤ 24, psiTo (2 ^ 36 + 1) i < 2 ^ 42) i l)
theorem psi_fold (x : ℤ) (y : ℕ) (e : x = y) : ∀ i ≤ 24, ((List.range i).map fun a : ℕ => (a : ℤ)).foldl (fun p i => let j : ℤ := 24 - i
    2 ^ 30 + (x * p / 2 ^ 30 + 1) * (2 ^ 40 / ((2 * j + 1) * (2 * j + 2)) + 1) / 2 ^ 40 + 1) (2 * 2 ^ 30) = psiTo y i := fun i => by
  induction i with
  | zero => intro _; simp [psiTo]
  | succ i ih =>
    intro l; rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega), psiTo_succ, psiStep, e]
    simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, Nat.cast_add, Nat.cast_mul, Int.natCast_div, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_sub (show i ≤ 24 by omega)]
theorem psi_eq (u : ℕ) : psi u = psiTo (u * u / 2 ^ 30 + 1) 24 := by
  rw [← psi_fold (u * u / 2 ^ 30 + 1) _ (by simp only [Nat.cast_add, Nat.cast_mul, Int.natCast_div, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]) 24 le_rfl,
    psi, List.map_eq_flatMap]
  rfl
theorem psiStep_made : Made 175 fun c => ∀ E (z : _root_.Cost.Held (both (both (sized 38) (upto 24)) (sized 43))), Ev E z.w (psiStep z.a.1.1 z.a.2 z.a.1.2) (sized 100) c 5300 :=
  ⟨_, fun E z => by
    have A := (inferInstance : Ev E z.w (z.a.1.1 * z.a.2 / 2 ^ 30) (sized _) _ _).tight (b := 50) (size_lt.2 (by
      have := Nat.mul_lt_mul'' (size_lt.1 (sized_num.1 z.ok.1.1).2) (size_lt.1 (sized_num.1 z.ok.2).2); omega))
    have B := (Ev.once (E := E) (v := z.w) (x := 2 * (24 - z.a.1.2)) (f := fun j => 2 ^ 40 / ((j + 1) * (j + 2)) + 1) (r := sized 7) (r' := sized _)
      (Ev.tight inferInstance (size_lt.2 (by omega))) fun _ => inferInstance)
    have C := (Ev.beside' A B).once (f := fun y => 2 ^ 30 + (y.1 + 1) * y.2 / 2 ^ 40 + 1) (r' := sized _) fun _ => inferInstance
    exact Ev.mono (r := sized _) C (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem psiTo_made : Made 239 fun c => ∀ E (x : ℕ) (g : ℕ → ℕ) t, sized 38 x t → g 0 = 2 ^ 31 → (∀ i, g (i + 1) = psiStep x (g i) i) →
    (∀ i ≤ 24, g i < 2 ^ 42) → Ev E t (g 24) (sized 43) c 128000 :=
  ⟨_, fun E x g t q g₀ g₁ l => (Ev.upTo (n := 24) (c := psiStep_made.code) (m := 5300) (fun i s => s = num (g i)) (ev_cst (b := 32) (n := 2 ^ 31) le_rfl (by norm_num))
      (fun _ e => g₀ ▸ e.1) (fun i hi s e => (psiStep_made.spec E ⟨((x, i), g i), pair (pair t (num i)) s, ⟨q, rfl, hi.le⟩, e,
        e ▸ size_lt.2 (l i hi.le)⟩).as fun _ p => p.1.trans (congrArg num (g₁ i).symm)) fun s e => sized_num.2 ⟨e, size_lt.2 (l 24 le_rfl)⟩).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem psiEnd_made : Made 239 fun c => ∀ E (x : ℕ) t, sized 38 x t → x ≤ 2 ^ 36 + 1 → Ev E t (psiTo x 24) (sized 43) c 128000 :=
  ⟨_, fun E x t q l => psiTo_made.spec E x (psiTo x) t q (by simp [psiTo]) (psiTo_succ x) (psiTo_lt l), Sized.out⟩
theorem psi_made : Made 259 fun c => ∀ E (u : ℕ) w, upto (2 ^ 33) u w → Ev E w (psiTo (u * u / 2 ^ 30 + 1) 24) (sized 43) c 129500 :=
  ⟨_, fun E u w p => by
    have l : u * u / 2 ^ 30 + 1 ≤ 2 ^ 36 + 1 := by have := Nat.mul_le_mul p.2 p.2; omega
    have : Has (sized 35) u w := ⟨sized_le (by decide +kernel) (upto_sized p)⟩
    have X := (inferInstance : Ev E w (u * u / 2 ^ 30 + 1) (sized _) _ _).tight (b := 38) (size_lt.2 (by omega))
    exact (X.comp fun t q => psiEnd_made.spec E _ t q l).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

def clamp (a : Fin 128 → ℤ) (m : Fin 128) : ℤ := if m = 0 then 0 else max (-2 ^ 27) (min (a m) (2 ^ 27))
def mirrored (v : Fin 128 → ℤ) (m : Fin 256) : ℤ :=
  if m.val < 128 then v (.ofNat 128 m) else if 128 < m.val then -v (.ofNat 128 (256 - m)) else 0
theorem abs_clamp (a m) : |clamp a m| ≤ 2 ^ 27 := by unfold clamp; rw [abs_le]; split_ifs <;> omega
theorem abs_mirrored (a m) : |mirrored (clamp a) m| ≤ 2 ^ 27 := by unfold mirrored; split_ifs <;> simp [abs_clamp, -Int.reducePow]
def square' (a : Fin 128 → ℤ) : Fin 128 → ℤ := lowHalf (mirrored (clamp a)) (mirrored (clamp a))
def spill (v : Fin 128 → ℤ) (s : ℤ) (k t : ℕ) : ℕ := let c := 2 * (s.toNat / 255).sqrt * t / 2 ^ 8
  (k - 1) * c + 2 * ∑ m, (2 * (v m).natAbs - c)
def factor (u k : ℕ) : ℕ := 2 * psiTo (min u (2 ^ 33) * min u (2 ^ 33) / 2 ^ 30 + 1) 24 * (2 ^ 40 / (257 - k) + 1) / 2 ^ 40 + 1
def turnOn (s : (Fin 128 → ℤ) × ℤ × Bool) (v g : Fin 128 → ℤ) (u f k : ℕ) : (Fin 128 → ℤ) × ℤ × Bool :=
  (fun m => if m = 0 then 0 else v m + f * g m / 2 ^ 60, s.2.1 + (k - 1 : ℕ) * (f * g 0 / 2 ^ 60 + 1),
    s.2.2 && decide (∀ m, m = 0 ∨ (s.1 m).natAbs ≤ 2 ^ 27) && decide (u ≤ 2 ^ 33))
def turn' (s : (Fin 128 → ℤ) × ℤ × Bool) (k : ℕ × ℕ) : (Fin 128 → ℤ) × ℤ × Bool :=
  let u := spill (clamp s.1) (square' s.1 0) k.1 k.2
  turnOn s (clamp s.1) (square' s.1) u (factor u k.1) k.1
def asFun (s : Vector ℤ 128 × ℤ × Bool) : (Fin 128 → ℤ) × ℤ × Bool := ((s.1[·]), s.2)
theorem cut_nonneg (k : ℕ) : 0 ≤ Rime.cut k ∧ Rime.cut k ≤ 738 := by
  have (l : List ℤ) (h : ∀ y ∈ l, 0 ≤ y ∧ y ≤ 738) : 0 ≤ l.getD (k - 2) 0 ∧ l.getD (k - 2) 0 ≤ 738 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : l[k - 2]? with
    | none => simp
    | some y => exact h y (List.mem_of_getElem? e)
  exact this _ (by decide)
theorem turn_eq (s : Vector ℤ 128 × ℤ × Bool) (k : ℕ) (h : 1 ≤ k) (h' : k ≤ 49) : asFun (mgfStep s k) = turn' (asFun s) (k, (Rime.cut k).toNat) := by
  have v : (Vector.ofFn fun m : Fin 128 => if m = 0 then 0 else max (-2 ^ 27) (min s.1[m] (2 ^ 27))) = Vector.ofFn (clamp (asFun s).1) := rfl
  have mi (v : Fin 128 → ℤ) : ((mirror (Vector.ofFn v))[·]) = mirrored v := funext fun m => by
    simp only [mirror, mirrored, Fin.getElem_fin, Vector.getElem_ofFn]
    split_ifs <;> first | rfl | (congr 2; exact (Nat.mod_eq_of_lt (by omega)).symm) | (congr 3; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have sq : squared (mirror (Vector.ofFn (clamp (asFun s).1))) = Vector.ofFn (square' (asFun s).1) := by rw [squared, mi]; rfl
  have u : (k - 1 : ℤ) * (2 * ((square' (asFun s).1 0).toNat / 255).sqrt * Rime.cut k / 2 ^ 8) + 2 * ∑ m ∈ univ.erase 0,
      max (2 * |clamp (asFun s).1 m| - 2 * ((square' (asFun s).1 0).toNat / 255).sqrt * Rime.cut k / 2 ^ 8) 0 =
      spill (clamp (asFun s).1) (square' (asFun s).1 0) k (Rime.cut k).toNat := by
    rw [spill, ← Int.toNat_of_nonneg (cut_nonneg k).1, Int.toNat_natCast, ← sum_erase_add univ _ (mem_univ 0)]
    generalize (Rime.cut k).toNat = t; generalize ((square' (asFun s).1 0).toNat / 255).sqrt = r
    rw [show (2 * r * t / 2 ^ 8 : ℤ) = (2 * r * t / 2 ^ 8 : ℕ) by push_cast; rfl]
    generalize 2 * r * t / 2 ^ 8 = c
    rw [show clamp (asFun s).1 0 = 0 from rfl]; push_cast [h]
    simp only [Nat.zero_sub, Nat.cast_zero, add_zero]
    congr 2; exact sum_congr rfl fun m _ => by rw [Int.abs_eq_natAbs]; omega
  have f (u : ℕ) : 2 * psi (min (u : ℤ) (8 * 2 ^ 30)) * (2 ^ 40 / (257 - k) + 1) / 2 ^ 40 + 1 = factor u k := by
    rw [show min (u : ℤ) (8 * 2 ^ 30) = (min u (2 ^ 33) : ℕ) by omega, psi_eq, factor]; push_cast [show k ≤ 257 by omega]; rfl
  unfold mgfStep; dsimp only; rw [v, sq]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Fin.zero_eta, Nat.cast_ofNat]
  simp only [u, f, turn', turnOn]
  refine Prod.ext (funext fun m => by simp only [asFun, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta])
    (Prod.ext (by simp only [asFun, Nat.cast_sub h, Nat.cast_one]) ?_)
  simp only [asFun, Fin.getElem_fin]
  congr 2
  · rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq, Int.abs_eq_natAbs]; norm_cast; exact (@decide_eq_true_iff _ (_)).symm
  · rw [eq_iff_iff]; omega
end Samplers
end Rime.Counted
