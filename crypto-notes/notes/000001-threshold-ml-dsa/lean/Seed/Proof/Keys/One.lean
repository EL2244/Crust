import Seed.Proof.Keys.Norm
/-! # A second pair in range fits a key with chance 5^2048 3329^-504 at most -/
noncomputable section
namespace Seed.Keys
open Classical Finset Matrix Polynomial Module

/-- A ring in which the powers of x below n are a basis and x^n = -1. -/
theorem exists_ring (n : ℕ) (hn : n ≠ 0) : ∃ (f : Zp[X]) (x : AdjoinRoot f) (E : (Fin n → Zp) ≃ₗ[Zp] AdjoinRoot f),
    x ^ n = -1 ∧ ∀ v, E v = ∑ k, algebraMap Zp (AdjoinRoot f) (v k) * x ^ (k : ℕ) := by
  have hm : (X ^ n + C 1 : Zp[X]).Monic := monic_X_pow_add_C 1 hn
  refine ⟨X ^ n + C 1, AdjoinRoot.root _, ((AdjoinRoot.powerBasis' hm).basis.reindex
    (finCongr (show (X ^ n + C 1 : Zp[X]).natDegree = n from natDegree_X_pow_add_C))).equivFun.symm, ?_, fun v => ?_⟩
  · have := AdjoinRoot.eval₂_root (X ^ n + C 1 : Zp[X])
    rw [eval₂_add, eval₂_X_pow, eval₂_C, map_one] at this
    exact eq_neg_of_add_eq_zero_left this
  · simp [Basis.equivFun_symm_apply, Algebra.smul_def]
    rfl
def md : Zp[X] := (exists_ring 256 (by norm_num)).choose
abbrev Rq := AdjoinRoot md
def xq : Rq := (exists_ring 256 (by norm_num)).choose_spec.choose
/-- Coefficients as elements of the ring. -/
def toRing : (Fin 256 → Zp) ≃ₗ[Zp] Rq := (exists_ring 256 (by norm_num)).choose_spec.choose_spec.choose
theorem root_pow : xq ^ 256 = -1 := (exists_ring 256 (by norm_num)).choose_spec.choose_spec.choose_spec.1
theorem toRing_apply (v : Fin 256 → Zp) : toRing v = ∑ k, algebraMap Zp Rq (v k) * xq ^ (k : ℕ) :=
  (exists_ring 256 (by norm_num)).choose_spec.choose_spec.choose_spec.2 v
theorem toRing_times (a v : Fin 256 → Zp) : toRing (times a *ᵥ v) = toRing a * toRing v := by
  simp only [toRing_apply, mulVec, dotProduct, map_sum, map_mul, sum_mul]
  rw [sum_comm, ← sum_mul, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_left_comm, ← row_times (algebraMap Zp Rq) root_pow a e, mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem even_ker (a : Fin 256 → Zp) : Even (finrank Zp (LinearMap.ker (toLin' (times a)))) := by
  let T : End Zp (Fin 256 → Zp) := toRing.symm.conj (LinearMap.mulLeft Zp xq)
  have hT : ∀ v, toRing (T v) = xq * toRing v := fun v => by
    simp [T, LinearEquiv.conj_apply]
  have hn : ∀ n v, toRing ((T ^ n) v) = xq ^ n * toRing v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro v; rw [pow_succ', End.mul_apply, hT, ih, pow_succ', mul_assoc]
  have hk : ∀ v ∈ LinearMap.ker (toLin' (times a)), T v ∈ LinearMap.ker (toLin' (times a)) := fun v hv => by
    rw [LinearMap.mem_ker, toLin'_apply] at hv ⊢
    refine toRing.injective ?_
    rw [toRing_times, hT, mul_left_comm, ← toRing_times, hv, map_zero, mul_zero]
  refine even_finrank (T.restrict hk) ?_
  rw [End.pow_restrict]
  refine LinearMap.ext fun v => Subtype.ext (toRing.injective ?_)
  rw [LinearMap.coe_restrict_apply, hn, root_pow]
  simp

/-- The product with a short nonzero element has rank 126 or more. -/
theorem rank_ge {a : Fin 256 → ℤ} (ha : a ≠ 0) (hs : ∀ k, a k ^ 2 ≤ 16) :
    126 ≤ finrank Zp (LinearMap.range (toLin' (times fun k => (a k : Zp)))) := by
  have hm : (times a).map (Int.castRingHom Zp) = times fun k => (a k : Zp) := by
    ext k e
    simp only [map_apply, times]
    split_ifs <;> simp
  have h1 := coker_le (times a) (det_ne_zero ha)
  rw [hm, Module.natCard_eq_pow_finrank (K := Zp), Nat.card_zmod] at h1
  have h2 := (LinearMap.range (toLin' (times fun k => (a k : Zp)))).finrank_quotient_add_finrank
  have h3 := LinearMap.finrank_range_add_finrank_ker (toLin' (times fun k => (a k : Zp)))
  have h4 := even_ker fun k => (a k : Zp)
  rw [finrank_fin_fun] at h2 h3
  have h5 : (times a).det.natAbs ^ 2 ≤ (2 ^ 1536) ^ 2 := by
    have h6 : ∑ k, a k ^ 2 ≤ 4096 := (sum_le_sum fun k _ => hs k).trans (by simp)
    have h7 := (det_sq_le a).trans (pow_le_pow_left₀ (sum_nonneg fun k _ => sq_nonneg (a k)) h6 256)
    rw [← Int.natAbs_sq, show (4096 : ℤ) = ((2 ^ 12 : ℕ) : ℤ) from rfl, ← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_le,
      ← pow_mul] at h7
    rw [← pow_mul]
    exact h7
  have h8 := h1.trans ((Nat.pow_le_pow_iff_left (by norm_num)).1 h5)
  by_contra hlt
  obtain ⟨r, hr⟩ := h4
  have h9 : 3329 ^ 132 ≤ 2 ^ 1536 := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h8
  exact absurd h9 (by decide +kernel)

theorem app_eq (A : Mat) (s : Vec) (i : Fin 4) : app A s i = ∑ j, times (s j) *ᵥ A i j := by
  funext k
  simp [app, times, mulVec, dotProduct]
theorem app_sub (A : Mat) (s s' : Vec) : app A (s - s') = app A s - app A s' := by
  funext i k
  simp only [app, Pi.sub_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun e _ => ?_
  split_ifs <;> ring
/-- A ↦ A s as a map of groups. -/
def appHom (s : Vec) : Mat →+ Vec := AddMonoidHom.mk' (app · s) fun A B => by
  funext i k
  simp only [app, Pi.add_apply, mul_add, sum_add_distrib]

theorem appHom_apply (s : Vec) (A : Mat) : appHom s A = app A s := rfl

theorem fibre_card {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] (f : G →+ H) (c : H) :
    #{a | f a = c} ≤ Nat.card f.ker := by
  rcases eq_empty_or_nonempty ({a | f a = c} : Finset G) with h | ⟨B, hB⟩
  · simp [h]
  · rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun A => ⟨A.1 - B, ?_⟩) fun A A' h => Subtype.ext (by simpa using h)
    rw [AddMonoidHom.mem_ker, map_sub]
    exact sub_eq_zero.2 ((mem_filter.1 A.2).2.trans (mem_filter.1 hB).2.symm)

/-- If element j of s has rank r or more, A s meets each value with chance 3329^(-4r) at most. -/
theorem fibre_le (s c : Vec) (j : Fin 4) {r : ℕ} (hr : r ≤ finrank Zp (LinearMap.range (toLin' (times (s j))))) :
    #{A : Mat | app A s = c} * 3329 ^ (r * 4) ≤ Fintype.card Mat := by
  have h1 : #{A : Mat | app A s = c} ≤ Nat.card (appHom s).ker := by
    convert fibre_card (appHom s) c
    rfl
  have h2 : 3329 ^ (r * 4) ≤ Nat.card (appHom s).range := by
    have hW : 3329 ^ r ≤ Nat.card (LinearMap.range (toLin' (times (s j)))) := by
      rw [Module.natCard_eq_pow_finrank (K := Zp), Nat.card_zmod]
      exact Nat.pow_le_pow_right (by norm_num) hr
    have hi : Nat.card (Fin 4 → LinearMap.range (toLin' (times (s j)))) ≤ Nat.card (appHom s).range := by
      refine Nat.card_le_card_of_injective (fun w => ⟨fun i => w i, ?_⟩) fun w w' h =>
        funext fun i => Subtype.ext (congrFun (congrArg Subtype.val h) i)
      choose x hx using fun i => (w i).2
      refine AddMonoidHom.mem_range.2 ⟨fun i => Pi.single j (x i), funext fun i => ?_⟩
      rw [appHom_apply, app_eq, sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mulVec_zero]) (by simp),
        Pi.single_eq_same]
      exact hx i
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin] at hi
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hW 4).trans hi
  rw [← Nat.card_eq_fintype_card, ← (appHom s).ker.card_mul_index, AddSubgroup.index_ker]
  exact Nat.mul_le_mul h1 h2

theorem card_range : #{y : Fin 2 → Vec | ∀ t, InRange 2 (y t)} = 5 ^ 2048 := by
  have h5 : #{x : Zp | (x + (2 : ℕ)).val ≤ 2 * 2} = 5 := by decide +kernel
  have : ({y : Fin 2 → Vec | ∀ t, InRange 2 (y t)} : Finset _) = Fintype.piFinset fun _ => Fintype.piFinset fun _ =>
      Fintype.piFinset fun _ => ({x : Zp | (x + (2 : ℕ)).val ≤ 2 * 2} : Finset Zp) := by
    ext y
    simp [InRange]
  rw [this]
  simp only [Fintype.card_piFinset, h5, prod_const, card_univ, Fintype.card_fin, ← pow_mul]

theorem pair_le {y y' : Fin 2 → Vec} (hy : ∀ t, InRange 2 (y t)) (hy' : ∀ t, InRange 2 (y' t)) (hne : y' ≠ y)
    {r e : ℕ} (hr : r ≤ 126) (he : r * 4 = e) :
    #{A : Mat | app A (y' 0) + y' 1 = app A (y 0) + y 1} * 3329 ^ e ≤ Fintype.card Mat := by
  subst he
  rw [filter_congr (q := fun A => app A (y' 0 - y 0) = y 1 - y' 1) fun A _ => by
    rw [app_sub, sub_eq_sub_iff_add_eq_add, add_comm (y 1)]]
  by_cases h0 : y' 0 = y 0
  · have h1 : y 1 - y' 1 ≠ 0 := fun h => hne (funext fun t => by
      fin_cases t
      exacts [h0, (sub_eq_zero.1 h).symm])
    rw [filter_false_of_mem fun A _ h => h1 (by rw [← h, app_sub, h0, sub_self])]
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
    let a : Fin 256 → ℤ := fun k => ((y' 0 j k + (2 : ℕ)).val : ℤ) - ((y 0 j k + (2 : ℕ)).val : ℤ)
    have ha : (fun k => (a k : Zp)) = (y' 0 - y 0) j := funext fun k => by simp [a]
    refine fibre_le _ _ j (hr.trans (ha ▸ rank_ge (fun h => hj (sub_eq_zero.1 ?_)) fun k => ?_))
    · show (y' 0 - y 0) j = 0
      rw [← ha, h]
      funext k
      simp
    · have h1 := hy 0 j k
      have h2 := hy' 0 j k
      have h3 : -4 ≤ a k ∧ a k ≤ 4 := by simp only [a]; omega
      nlinarith [h3.1, h3.2]

theorem union_le {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] (y : Y) (I : Y → Prop) [DecidablePred I]
    (Q : Y → X → Prop) [∀ y, DecidablePred (Q y)] (c e : ℕ) (hc : #{y | I y} = 5 ^ c)
    (h : ∀ y' ≠ y, I y' → #{x | Q y' x} * 3329 ^ e ≤ Fintype.card X) :
    share (fun x => ∃ y' ≠ y, I y' ∧ Q y' x) ≤ 5 ^ c / 3329 ^ e := by
  have h1 : #{x | ∃ y' ≠ y, I y' ∧ Q y' x} ≤ ∑ y' ∈ ({y' | I y'} : Finset Y).erase y, #{x | Q y' x} :=
    (card_le_card fun A hA => by
      obtain ⟨y', h1, h2, h3⟩ := (mem_filter.1 hA).2
      exact mem_biUnion.2 ⟨y', mem_erase.2 ⟨h1, mem_filter.2 ⟨mem_univ _, h2⟩⟩, mem_filter.2 ⟨mem_univ _, h3⟩⟩).trans
      card_biUnion_le
  have h2 : #{x | ∃ y' ≠ y, I y' ∧ Q y' x} * 3329 ^ e ≤ 5 ^ c * Fintype.card X := by
    refine (Nat.mul_le_mul_right _ h1).trans ?_
    rw [sum_mul, ← hc]
    exact (sum_le_card_nsmul _ _ _ fun y' hy => h y' (ne_of_mem_erase hy)
      (mem_filter.1 (mem_of_mem_erase hy)).2).trans (Nat.mul_le_mul_right _ card_erase_le)
  rw [share_eq, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity)]
  exact_mod_cast h2

theorem figure_le {a b c d : ℕ} (h : (5 ^ a) ^ c * 2 ^ d ≤ 1 * (3329 ^ b) ^ c) :
    ((5 : ℝ) ^ a / 3329 ^ b) ^ c ≤ 1 / 2 ^ d := by
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem oneKey : OneKey := ⟨fun y hy => union_le y (fun y' => ∀ t, InRange 2 (y' t))
  (fun y' (A : Mat) => app A (y' 0) + y' 1 = app A (y 0) + y 1) 2048 504 card_range
  fun _ hne hy' => pair_le hy hy' hne le_rfl rfl, figure_le (by decide +kernel)⟩
end Seed.Keys
