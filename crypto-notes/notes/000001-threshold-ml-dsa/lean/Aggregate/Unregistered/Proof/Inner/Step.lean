import Aggregate.Inner.Proof.Verifier.Step
import Aggregate.Unregistered.Proof.Key.Side
import Aggregate.Unregistered.Statement.Inner.Step
open Aggregate.Iop.Decode

open Finset
open Aggregate.Circuit.Unregistered (sigWord lanePlane lanePlanes aCoef t1Coef)
open scoped Classical

namespace Aggregate.Iop.Inner.Any

namespace Step

open Aggregate.Iop.Inner.Step (cast_prime inF_congr inF_add inF_mul inF_zero inF_sum inF_ite inF_one inF_list list_swap factors_low seg_eq)

theorem factors_none {k0 m : ℕ} (h : 52 ≤ m) : factors k0 m = [] := by
  unfold factors
  split_ifs <;> first | rfl | omega

theorem factors_old {k0 m : ℕ} (h : m < 28) (h13 : m ≠ 13) : factors k0 m = Inner.factors k0 m := by
  rw [factors, if_neg h13, if_pos h]

variable {K : Type} [Field K] [Algebra (ZMod 2) K] {M : Rm K} {a b : Tab K} {π : Fin 2}

theorem row_field {ρ : ℕ} (h : M.RowTrue a b π ρ) :
    inF π (M.ltVec b π ρ) + inF π (M.linkVec a b π 0 ρ) + (if ρ = M.one then 1 else 0) =
      M.value b π ρ + inF π (M.linkVec a b π 1 ρ) := by
  have := inF_congr π h
  rw [inF_add, inF_add, inF_add, inF_add, inF_mul, cast_prime, zero_mul, add_zero, inF_one] at this
  exact this

theorem link_none {k0 ρ : ℕ} (h : 64 * 52 ≤ ρ) : inF π (M.linkVec a b π k0 ρ) = 0 := by
  unfold Rm.linkVec
  rw [factors_none (by omega)]
  exact inF_zero π

theorem runs {t : Items K} (h : M.Rows t a b) (π : Fin 2) : M.Runs t b π := by
  refine ⟨fun ρ hρ h52 => ?_, (h π).2.1, (h π).2.2⟩
  have := row_field ((h π).1 ρ hρ)
  rw [link_none h52, link_none h52, add_zero, add_zero] at this
  exact this.symm

theorem link_row (hM : M.Ok) {ρ : ℕ} (hρ : ρ < 64 * 52) (h : M.RowTrue a b π ρ) :
    M.value b π ρ + inF π (M.linkVec a b π 1 ρ) = inF π (M.linkVec a b π 0 ρ) := by
  have h0 : inF π (M.ltVec b π ρ) = 0 := by
    refine (inF_congr π fun t _ => ?_).trans (inF_zero π)
    exact sum_eq_zero fun i hi => by rw [hM.bare.2 ρ (Or.inl hρ) i (mem_range.1 hi)]
  have h1 : ρ ≠ M.one := by have := hM.bare.1; omega
  have := row_field h
  rw [h0, if_neg h1, zero_add, add_zero] at this
  exact this.symm

theorem plane_eq (j x u : ℕ) : plane (blk (sigOf (slots M.β M.n M.lr0 a) j)) x u =
    if planeBit M.β M.n M.lr0 a j x u then 1 else 0 := by
  have hi : 4 * (u % 16) + x % 4 < 64 := by omega
  simp only [plane, blk, sigOf, Function.comp, slots, planeBit, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, add_assoc]
  split_ifs with h
  · rw [h]; rfl
  · rw [Bool.eq_false_iff.2 h]; rfl

theorem root_low {e : ℕ → ℕ → F π}
    (he : ∀ j < 2 ^ M.n, ∀ h < 4, M.value b π (M.we + (4 * j + h)) = e j h) {x : ℕ} (hx : x < 256)
    (u : ℕ) : inF π (M.rootVec a b π x u) = ∑ i ∈ range (2 ^ M.n) ×ˢ range 4, e i.1 i.2 *
      (plane (blk (sigOf (slots M.β M.n M.lr0 a) i.1)) x (64 * i.2 + u) : F π) := by
  unfold Rm.rootVec
  simp only [if_pos hx]
  rw [inF_sum, sum_product]
  refine sum_congr rfl fun j hj => ?_
  rw [inF_sum]
  refine sum_congr rfl fun h hh => ?_
  rw [inF_ite, plane_eq, ← he j (mem_range.1 hj) h (mem_range.1 hh)]
  split_ifs
  · simp [Rm.value]
  · simp

theorem ls_eq (hM : M.Ok) {V : ValsA (F π)}
    (he : ∀ j < 2 ^ M.n, ∀ h < 4, M.value b π (M.we + (4 * j + h)) = V.e M.n j h) {m u : ℕ}
    (hm : m < 19) (h13 : m ≠ 13) (hu : u < 64) (h : M.RowTrue a b π (u + 64 * m)) :
    M.value b π (u + 64 * m) = V.ls M.n (sigOf (slots M.β M.n M.lr0 a)) m u := by
  have h1 := link_row hM (by omega) h
  have d : (u + 64 * m) / 64 = m := by omega
  have r : (u + 64 * m) % 64 = u := by omega
  have hk : ∀ k0 < 2, inF π (M.linkVec a b π k0 (u + 64 * m)) =
      ∑ i ∈ range (2 ^ M.n) ×ˢ range 4, V.e M.n i.1 i.2 * ((((Inner.factors k0 m).map fun f => 2 ^ f.2 *
        plane (blk (sigOf (slots M.β M.n M.lr0 a) i.1)) f.1 (64 * i.2 + u)).sum : ℤ) : F π) := by
    intro k0 hk0
    unfold Rm.linkVec
    rw [d, r, factors_old (by omega) h13, inF_list π fun x => M.rootVec a b π x u]
    exact list_swap _ _ (fun (i : ℕ × ℕ) x =>
      plane (blk (sigOf (slots M.β M.n M.lr0 a) i.1)) x (64 * i.2 + u))
      (fun x => inF π (M.rootVec a b π x u)) _
      fun f hf => root_low he (factors_low k0 hk0 m hm f hf) u
  rw [hk 0 two_pos, hk 1 one_lt_two] at h1
  rw [eq_sub_of_add_eq h1, ← sum_sub_distrib, ValsA.ls, sum_product]
  refine sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_
  rw [← seg_eq _ hm]
  push_cast
  ring

theorem c2Bit_only {key u pl : ℕ} (hp : pl < 216) :
    c2Bit M.β M.n M.hc (only M.ids₂ b) π key u pl ↔ c2Bit M.β M.n M.hc b π key u pl := by
  have hc : pl / 2 ^ (M.hc - M.n) ∈ M.ids₂ := by
    have h0 : 0 < 2 ^ (M.hc - M.n) := by positivity
    refine mem_range.2 (Nat.lt_of_succ_le ?_)
    rw [Nat.succ_eq_add_one, ← Nat.add_div_right _ h0]
    exact Nat.div_le_div_right (by omega)
  simp only [c2Bit, only, if_pos hc]

theorem lk_eq (hM : M.Ok) {B : ValsB (F π)}
    (hk : ∀ key < 2 ^ M.n, M.value b π (M.wk + key) = eqZ M.n B.y key) {v u : ℕ}
    (hv : v < 9) (hu : u < 64) (h : M.RowTrue a b π (u + 64 * (19 + v))) :
    M.value b π (u + 64 * (19 + v)) = B.lk M.n (fInt M.β M.n M.hc (only M.ids₂ b) π) u v := by
  have h0 := link_row hM (by omega) h
  have d : (u + 64 * (19 + v)) / 64 = 19 + v := by omega
  have r : (u + 64 * (19 + v)) % 64 = u := by omega
  have f1 : factors 1 (19 + v) = [] := by interval_cases v <;> rfl
  have f0 : factors 0 (19 + v) = (List.range 23).map fun i => (256 + 24 * v + i, 0 + i) := by
    interval_cases v <;> rfl
  unfold Rm.linkVec at h0
  rw [d, r, f1, f0, inF_list π fun x => M.rootVec a b π x u,
    inF_list π fun x => M.rootVec a b π x u, List.map_nil, List.sum_nil, add_zero, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at h0
  rw [h0, ValsB.lk]
  simp only [Function.comp, zero_add, fInt, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  unfold Rm.rootVec
  simp only [if_neg (show ¬ 256 + 24 * v + i < 256 by omega), if_pos (show 256 + 24 * v + i < 512 by omega)]
  rw [inF_sum, mul_sum]
  refine sum_congr rfl fun key hkey => ?_
  rw [inF_ite, show 256 + 24 * v + i - 256 = 24 * v + i by omega, ← hk key (mem_range.1 hkey)]
  by_cases hb : c2Bit M.β M.n M.hc b π key u (24 * v + i)
  · rw [if_pos hb, if_pos ((c2Bit_only (by omega)).2 hb)]
    simp [Rm.value, mul_comm]
  · rw [if_neg hb, if_neg fun h => hb ((c2Bit_only (by omega)).1 h)]
    simp

theorem lane_eq (j k pa : ℕ) {u : ℕ} (hu : u < 64) :
    (((Circuit.Unregistered.laneBit (slots M.β M.n M.lr0 a) j k pa u).toNat : ℕ) : F π) =
      if laneBit M.β M.n M.lr0 a j k pa u then 1 else 0 := by
  have e : Circuit.Unregistered.laneBit (slots M.β M.n M.lr0 a) j k pa u = true ↔ laneBit M.β M.n M.lr0 a j k pa u := by
    simp only [Circuit.Unregistered.laneBit, slots, laneBit, BitVec.getLsbD_ofNat, hu, decide_true, Bool.true_and]
  by_cases h : laneBit M.β M.n M.lr0 a j k pa u
  · rw [if_pos h, e.2 h]; simp
  · rw [if_neg h, Bool.eq_false_iff.2 fun q => h (e.1 q)]; simp

theorem root_lane {e : ℕ → F π} (he : ∀ x < 2 ^ (M.n + 3), M.value b π (M.wa + x) = e x) (pa : ℕ) {u : ℕ}
    (hu : u < 64) : inF π (M.rootVec a b π (512 + pa) u) = onF π * ∑ j ∈ range (2 ^ M.n), ∑ k ∈ range 8,
      e (8 * j + k) * ((Circuit.Unregistered.laneBit (slots M.β M.n M.lr0 a) j k pa u).toNat : ℕ) := by
  unfold Rm.rootVec
  simp only [if_neg (show ¬ 512 + pa < 256 by omega), if_neg (show ¬ 512 + pa < 512 by omega),
    Nat.add_sub_cancel_left]
  rw [inF_ite]
  by_cases hπ : π = 0
  · rw [if_pos hπ, show onF π = 1 by simp [onF, hπ], one_mul, inF_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [inF_sum]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hj
    have := mem_range.1 hk
    rw [inF_ite, lane_eq _ _ _ hu, ← he _ (by rw [pow_add]; omega)]
    split_ifs
    · simp [Rm.value]
    · simp
  · have h1 : (π : ℕ) = 1 := by have := π.2; have : (π : ℕ) ≠ 0 := fun e => hπ (Fin.ext e); omega
    rw [if_neg hπ, show onF π = 0 by simp [onF, h1], zero_mul]

theorem la_eq (hM : M.Ok) {V : ValsA (F π)}
    (he : ∀ x < 2 ^ (M.n + 3), M.value b π (M.wa + x) = ea V M.n x) {p u : ℕ}
    (hp : p < 6) (hu : u < 256) (h : M.RowTrue a b π (u + 64 * (28 + 4 * p))) :
    M.value b π (u + 64 * (28 + 4 * p)) = la V M.n (onF π) (slots M.β M.n M.lr0 a) p u := by
  have h0 := link_row hM (by omega) h
  have d : (u + 64 * (28 + 4 * p)) / 64 = 28 + 4 * p + u / 64 := by omega
  have r : (u + 64 * (28 + 4 * p)) % 64 = u % 64 := by omega
  have hl : u % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have f1 : factors 1 (28 + 4 * p + u / 64) = [] := by
    rw [factors, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have f0 : factors 0 (28 + 4 * p + u / 64) =
      (List.range (lanePlanes p)).map fun e => (512 + lanePlane p (u / 64) e, e) := by
    rw [factors, if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show (28 + 4 * p + u / 64 - 28) / 4 = p by omega, show (28 + 4 * p + u / 64 - 28) % 4 = u / 64 by omega]
  unfold Rm.linkVec at h0
  rw [d, r, f1, f0, inF_list π fun x => M.rootVec a b π x (u % 64),
    inF_list π fun x => M.rootVec a b π x (u % 64), List.map_nil, List.sum_nil, add_zero, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at h0
  rw [h0, la]
  simp only [Function.comp, root_lane he _ hl, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, ← sum_subset (range_subset_range.2 (show 6 ≤ 8 by norm_num)) fun k hk hk' => ?_]
  · refine sum_congr rfl fun k _ => ?_
    have := Circuit.Unregistered.Side.planes_coef (slots M.β M.n M.lr0 a) j k p (u / 64) (u % 64) hp (by omega) hl
    rw [Nat.div_add_mod] at this
    rw [← this, Nat.cast_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun e _ => by push_cast; ring
  · have := mem_range.1 hk
    have := mem_range.not.1 hk'
    exact sum_eq_zero fun e _ => by rw [ea, if_neg (by omega), zero_mul, mul_zero, mul_zero]

end Step

open Aggregate.Iop.Inner.Any.Step in
theorem step_checks : StepStmt := by
  intro K _ _ M nq t a b hM hT h π
  obtain ⟨hE, hK, hA, c1, c2, c3, c4⟩ := hT t b π (runs h π)
  have hlr : 2 ^ 12 ≤ 2 ^ M.lr := Nat.pow_le_pow_right two_pos hM.sizes.1
  exact ⟨c1 _ (fun m hm h13 u hu => ls_eq hM hE hm h13 hu ((h π).1 _ (by omega)))
      fun p hp u hu => la_eq hM hA hp hu ((h π).1 _ (by omega)), c2, c3,
    c4 _ fun v hv u hu => lk_eq hM hK hv hu ((h π).1 _ (by omega))⟩

end Aggregate.Iop.Inner.Any
