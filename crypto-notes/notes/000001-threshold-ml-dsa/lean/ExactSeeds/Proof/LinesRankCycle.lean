import ExactSeeds.Proof.LinesRankCodes
/-! # Circulant codes: one rotation of each set is enough

A circulant code keeps its rank under a rotation of the parties. Each set of at most `f` of `M` parties has a rotation in which
the first `j` parties hold at most `f j / M` members, for all `j`. A walk over such sets alone is much shorter. -/
noncomputable section
namespace ExactSeeds.Proof.Rank
open Classical Finset Common Matrix Lines

/-- The walk with a credit `c`: each dealer adds `f`, and a dealer that gives no column costs `M`. -/
def paced (w t M f n : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (fun _ xs => List.rec true (fun _ _ _ => false) xs)
    (fun _ ih c xs => List.rec true (fun _ _ _ => Bool.rec false
      (Bool.rec true (skip (t * w) (ih (c + f - M)) xs []) (Nat.ble M (c + f))) (scans w t (ih (c + f)) xs)) xs) n
variable {w t M f n c : ℕ} {xs : List ℕ}
theorem paced_succ (h : paced w t M f (n + 1) c xs = true) : xs = [] ∨ (scans w t (paced w t M f n (c + f)) xs = true ∧
    (M ≤ c + f → skip (t * w) (paced w t M f n (c + f - M)) xs [] = true)) := by
  cases xs with
  | nil => exact .inl rfl
  | cons x xs =>
    right
    have e : paced w t M f (n + 1) c (x :: xs) = Bool.rec false (Bool.rec true
      (skip (t * w) (paced w t M f n (c + f - M)) (x :: xs) []) (Nat.ble M (c + f)))
      (scans w t (paced w t M f n (c + f)) (x :: xs)) := rfl
    rw [e] at h
    cases hb : scans w t (paced w t M f n (c + f)) (x :: xs) with
    | false => simp only [hb] at h; exact absurd h (by simp)
    | true => simp only [hb] at h; exact ⟨rfl, fun hf => by rw [Nat.ble_eq.mpr hf] at h; exact h⟩
theorem paced_zero (h : paced w t M f 0 c xs = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs => exact absurd h (by rw [show paced w t M f 0 c (x :: xs) = false from rfl]; simp)
theorem paced_sound {F V : Type} [Field F] [AddCommGroup V] [Module F V] {φ : ℕ → V →ₗ[F] F} (hN : ((N : ℕ) : F) = 0)
    {u : V} (C : ℕ → Prop) (hC : ∀ j, M * Nat.count C j ≤ f * j) (hu : ∀ e, ¬ C e → ∀ s < t, φ (t * e + s) u = 0) :
    ∀ (n d c : ℕ) (xs : List ℕ), c + M * Nat.count C d = f * d → Inv w φ (t * d) xs u → paced w t M f n c xs = true → u = 0 := by
  intro n
  induction n with
  | zero => intro d c xs _ hi h; rw [paced_zero h] at hi; exact hi.nil
  | succ n ih =>
    intro d c xs hc hi h
    rcases paced_succ h with rfl | ⟨h1, h2⟩
    · exact hi.nil
    have h5 := hC (d + 1)
    by_cases hd : C d
    · rw [Nat.count_succ, if_pos hd, mul_add, mul_add] at h5
      obtain ⟨out, h3, h4⟩ := skip_sound hi (h2 (by omega))
      exact ih (d + 1) _ out (by rw [Nat.count_succ, if_pos hd, mul_add, mul_add]; omega) (by rwa [mul_add, mul_one]) h3
    · obtain ⟨out, h3, h4⟩ := scans_sound hN t _ xs hi (hu d hd) h1
      exact ih (d + 1) _ out (by rw [Nat.count_succ, if_neg hd, add_zero, mul_add]; omega) (by rwa [mul_add, mul_one]) h3
/-- The cycle lemma: some rotation of a set of at most `f` of `M` places has at most `f j / M` members among the first `j`. -/
theorem exists_rotation (C : ℕ → Prop) (hM : 0 < M) (hp : ∀ j, C (M + j) ↔ C j) (hC : Nat.count C M ≤ f) :
    ∃ a, ∀ j, M * Nat.count (fun i => C (a + i)) j ≤ f * j := by
  let S : ℕ → ℤ := fun j => M * Nat.count C j - f * j
  obtain ⟨a, -, ha⟩ := exists_max_image (range M) S ⟨0, mem_range.2 hM⟩
  have hper : ∀ j, S (M + j) ≤ S j := fun j => by
    have e : Nat.count C (M + j) = Nat.count C M + Nat.count C j := by rw [Nat.count_add]; simp only [hp]
    have : (M : ℤ) * Nat.count C M ≤ M * f := by exact_mod_cast Nat.mul_le_mul_left M hC
    simp only [S, e]; push_cast; linarith
  have hall : ∀ j, S j ≤ S a := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < M
      · exact ha j (mem_range.2 hj)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hj)
        exact (hper i).trans (ih i (by omega))
  refine ⟨a, fun j => ?_⟩
  have := hall (a + j)
  simp only [S, Nat.count_add] at this
  push_cast at this
  have h2 : (M : ℤ) * Nat.count (fun i => C (a + i)) j ≤ f * j := by linarith
  exact_mod_cast h2
theorem hides_of_paced {m : ℕ} [Fact m.Prime] (hm : ((N : ℕ) : ZMod m) = 0) (s : ZMod (M + 1)) (l : List (ZMod (M + 1) × ℤ))
    (r : Fin t → ZMod (M + 1)) (hw : N * (2 * N) ^ (M + 1) < 2 ^ w)
    (h : paced w (t + 1) (M + 1) f n 0 (rows w (circulant s l r)) = true) : (circulant s l r).Hides m f := by
  intro C hC
  suffices hli : LinearIndependent (ZMod m) (((circulant s l r).mod m).submatrix id
      (Subtype.val : {d // (circulant s l r).dealer d ∉ C} → _)).row by convert hli.rank_matrix
  refine Fintype.linearIndependent_iff.2 fun u hu => ?_
  obtain ⟨a, ha⟩ := exists_rotation (M := M + 1) (f := f) (fun j => (j : ZMod (M + 1)) ∈ C) (by omega) (fun j => by simp) (by
    rw [Nat.count_eq_card_filter_range]
    refine le_trans (card_le_card_of_injOn (fun j : ℕ => (j : ZMod (M + 1))) (fun j hj => by simp at hj ⊢; exact hj.2) ?_) hC
    intro i hi j hj e
    have := congrArg ZMod.val e
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi hj
    rwa [ZMod.val_cast_of_lt hi.1, ZMod.val_cast_of_lt hj.1] at this)
  have h0 : (fun i => u (a + i)) = 0 := by
    refine paced_sound (φ := form (circulant s l r) m) hm _ ha (fun e he k hk => ?_) n 0 0 _ (by simp)
      (inv_rows hm _ hw _) h
    rw [form]
    split_ifs
    · have hdiv : ((t + 1) * e + k) / (t + 1) = e := by rw [Nat.mul_add_div t.succ_pos, Nat.div_eq_of_lt hk, add_zero]
      have hcol : (col M t ((t + 1) * e + k)).2 = e := by simp only [col, hdiv]
      have := congrFun hu ⟨((col M t ((t + 1) * e + k)).1, ((a + e : ℕ) : ZMod (M + 1))), he⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row, submatrix_apply, id, smul_eq_mul, Pi.zero_apply] at this
      rw [← Equiv.sum_comp (Equiv.addLeft (a : ZMod (M + 1)))] at this
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [← this]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      congr 1
      refine congrArg (Int.cast : ℤ → ZMod m) ?_
      simp [Lines.circulant, hcol]
    · rfl
  intro i
  simpa using congrFun h0 (i - a)
theorem paced25 : paced 910 2 25 8 25 0 (rows (M := 24) 910 (circulant 23 [(5, 1), (18, -1), (6, -1)] ![0])) = true := by
  decide +kernel
theorem paced25' : paced 910 3 25 12 25 0 (rows (M := 24) 910 (circulant 15 [(23, 1), (16, 1), (22, 1)] ![0, 10])) = true := by
  decide +kernel
end ExactSeeds.Proof.Rank

namespace ExactSeeds.Proof
open Common Lines Rank
theorem rank25 : Rank25 :=
  haveI := primeQ
  ⟨⟨hides_of_paced (M := 24) zeroQ _ _ _ (by decide +kernel) paced25,
      hides_of_paced (M := 24) zeroP _ _ _ (by decide +kernel) paced25⟩,
    hides_of_paced (M := 24) zeroQ _ _ _ (by decide +kernel) paced25',
    hides_of_paced (M := 24) zeroP _ _ _ (by decide +kernel) paced25'⟩
end ExactSeeds.Proof
