import Aggregate.Inner.Proof.Machine.Base
import Aggregate.Inner.Proof.Verifier.Sum

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

namespace Aggregate.Iop.Inner

section Halves
variable {E : Type} [Field E]

def flat (m : ℕ) (T : Fin 2 → ℕ → E) (x : ℕ) : E := if x < 2 ^ m then T 0 x else T 1 (x - 2 ^ m)

theorem extHalves_flat (m : ℕ) (p : ℕ → E) (T : Fin 2 → ℕ → E) :
    extHalves m p (p m) T = ∑ x ∈ range (2 ^ (m + 1)), eqv (m + 1) p x * flat m T x := by
  rw [sum_pow_succ, extHalves]
  refine sum_congr rfl fun x hx => ?_
  have hx := mem_range.1 hx
  rw [eqv_low hx, eqv_high hx, flat, flat, if_pos hx, if_neg (by omega), Nat.add_sub_cancel_left]
  ring

theorem aff_extHalves (m : ℕ) (T : Fin 2 → ℕ → E) :
    AffOn (Set.Iio (m + 1)) fun p => extHalves m p (p m) T := by
  simp only [extHalves_flat]
  exact aff_ext1 _ _

theorem extHalves_bits [CharP E 2] {m y : ℕ} (hy : y < 2 ^ (m + 1)) (T : Fin 2 → ℕ → E) :
    extHalves m (bitsOf y) (bitsOf y m) T = flat m T y := by
  rw [extHalves_flat, sum_eqv_bits hy]

theorem pow_point [CharP E 2] : ∀ (m : ℕ) (T : ℕ → E), ∃ P : E[X], P.degree < (2 ^ m : ℕ) ∧
    (∀ u, P.eval u = ∑ x ∈ range (2 ^ m), eqv m (fun k => u ^ 2 ^ k) x * T x) ∧
    (P = 0 → ∀ x < 2 ^ m, T x = 0)
  | 0, T => ⟨C (T 0), lt_of_le_of_lt degree_C_le (by simp), fun u => by simp [eqv],
      fun h x hx => by
        have : x = 0 := by simpa using hx
        rw [this]; exact C_eq_zero.1 h⟩
  | m + 1, T => by
    obtain ⟨A, hA, eA, zA⟩ := pow_point m T
    obtain ⟨B, hB, eB, zB⟩ := pow_point m fun x => T (2 ^ m + x)
    have hAB : (A + B).degree < (2 ^ m : ℕ) := lt_of_le_of_lt (degree_add_le _ _) (max_lt hA hB)
    refine ⟨A + X ^ 2 ^ m * (A + B), ?_, fun u => ?_, fun h => ?_⟩
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt (hA.trans_le ?_) ?_)
      · exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      · rw [degree_mul, degree_X_pow, pow_succ, mul_two, Nat.cast_add]
        exact WithBot.add_lt_add_left (WithBot.natCast_ne_bot _) hAB
    · rw [sum_pow_succ, eval_add, eval_mul, eval_add, eA, eB, eval_pow, eval_X, ← sum_add_distrib,
        mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      have hx := mem_range.1 hx
      rw [eqv_low hx, eqv_high hx]
      ring
    · have hA0 : A = 0 := by
        ext i
        by_cases hi : i < 2 ^ m
        · have := congrArg (fun P => coeff P i) h
          simpa [coeff_X_pow_mul', not_le.2 hi] using this
        · exact coeff_eq_zero_of_degree_lt (hA.trans_le (by exact_mod_cast not_lt.1 hi))
      have hB0 : B = 0 := by simpa [hA0] using h
      intro x hx
      by_cases hxm : x < 2 ^ m
      · exact zA hA0 x hxm
      · have := zB hB0 (x - 2 ^ m) (by rw [pow_succ] at hx; omega)
        rwa [show 2 ^ m + (x - 2 ^ m) = x by omega] at this

theorem chance_pow_point [CharP E 2] [Fintype E] {m : ℕ} {T : Fin 2 → ℕ → E}
    (h : ∃ π, ∃ x < 2 ^ m, T π x ≠ 0) :
    Compressed.chance {u : E | extHalves m (fun k => u ^ 2 ^ k) (u ^ 2 ^ m) T = 0} ≤
      ((2 ^ (m + 1) : ℕ) : ℚ) / Fintype.card E := by
  obtain ⟨P, hP, eP, zP⟩ := pow_point (m + 1) (flat m T)
  have hne : P ≠ 0 := fun h0 => by
    obtain ⟨π, x, hx, hT⟩ := h
    fin_cases π
    · have := zP h0 x (by rw [pow_succ]; omega)
      exact hT (by simpa [flat, hx] using this)
    · have := zP h0 (2 ^ m + x) (by rw [pow_succ]; omega)
      exact hT (by simpa [flat] using this)
  refine le_trans (le_of_eq ?_) (Front.chance_roots P hne (d := 2 ^ (m + 1)) ?_)
  · congr 1
    ext u
    simp only [Set.mem_setOf_eq, eP]
    rw [extHalves_flat m (fun k => u ^ 2 ^ k) T]
  · exact (natDegree_lt_iff_degree_lt hne).2 hP |>.le

end Halves

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]

theorem bitE_zero (β : Module.Basis (Fin 64) (ZMod 2) K) (l : Fin 64) : (bitE β 0 l : E) = 0 := by
  simp [bitE, bit]

theorem Rm.kept_nodup (M : Rm K) : M.kept.Nodup := by
  refine List.Nodup.filter _ (List.nodup_flatMap.2 ⟨fun g _ => List.nodup_flatMap.2
    ⟨fun w _ => List.nodup_range.map fun h h' e => by simpa using e, ?_⟩, ?_⟩)
  · refine List.nodup_range.imp fun {w w'} hw => ?_
    intro x hx hx'
    simp only [List.mem_map] at hx hx'
    obtain ⟨h, _, rfl⟩ := hx
    obtain ⟨h', _, e⟩ := hx'
    simp only [Prod.mk.injEq] at e
    exact hw e.2.1.symm
  · refine List.nodup_range.imp fun {g g'} hg => ?_
    intro x hx hx'
    simp only [List.mem_flatMap, List.mem_map] at hx hx'
    obtain ⟨w, _, h, _, rfl⟩ := hx
    obtain ⟨w', _, h', _, e⟩ := hx'
    simp only [Prod.mk.injEq] at e
    exact hg e.1.symm

theorem Rm.mem_kept (M : Rm K) {x : ℕ × ℕ × ℕ} (h : x ∈ M.kept) :
    x ∈ range 4 ×ˢ range 8 ×ˢ range (2 ^ (M.le - M.hc)) := by
  have := (List.mem_filter.1 h).1
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at this
  obtain ⟨g, hg, w, hw, i, hi, rfl⟩ := this
  simp only [mem_product, mem_range]
  refine ⟨hg, ?_, hi⟩
  split at hw <;> omega

theorem sum_getD {α V : Type} [DecidableEq α] [BEq α] [LawfulBEq α] [AddCommMonoid V] (d : α) {l : List α} (hl : l.Nodup)
    (F : α → ℕ → V) :
    ∑ i ∈ range l.length, F (l.getD i d) i = ∑ x ∈ l.toFinset, F x (l.idxOf x) := by
  refine sum_bij (fun i _ => l.getD i d) (fun i hi => ?_) (fun i hi j hj e => ?_)
    (fun x hx => ?_) fun i hi => ?_
  · rw [List.getD_eq_getElem _ _ (mem_range.1 hi)]
    exact List.mem_toFinset.2 (List.getElem_mem _)
  · simp only [List.getD_eq_getElem _ _ (mem_range.1 hi),
      List.getD_eq_getElem _ _ (mem_range.1 hj)] at e
    exact (hl.getElem_inj_iff).1 e
  · have hx := List.mem_toFinset.1 hx
    have h := List.idxOf_lt_length_iff.2 hx
    exact ⟨_, mem_range.2 h, by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_idxOf h⟩
  · simp only [List.getD_eq_getElem _ _ (mem_range.1 hi)]
    rw [hl.idxOf_getElem]

theorem onC3_owes : OnC3Owes K E := by
  intro M b wc wbit y prow val hM
  obtain ⟨-, -, hhc, -, -, -, -, -, -, hk1, hlen, -⟩ := hM.sizes
  set F : ℕ → E := fun col => ∑ k ∈ range (2 ^ M.hc), eqv M.hc prow k *
    ((1 + y) * ∑ l : Fin 64, wbit l * bitE M.β (b col (2 * k + 0)) l +
      y * ∑ l : Fin 64, wbit l * bitE M.β (b col (2 * k + 1)) l) with hF
  refine Eq.congr_left ?_
  have h1 : ∀ col, ∑ l : Fin 64, ∑ k ∈ range (2 ^ M.grp.logMsg),
      (M.onC3 wc wbit y prow val).wcol col * (M.onC3 wc wbit y prow val).wbit l *
        eqv M.grp.logMsg (M.onC3 wc wbit y prow val).prow k * bitE M.β (b col k) l =
      (M.onC3 wc wbit y prow val).wcol col * F col := by
    intro col
    have e : ∀ l : Fin 64, ∑ k ∈ range (2 ^ M.grp.logMsg),
        (M.onC3 wc wbit y prow val).wcol col * (M.onC3 wc wbit y prow val).wbit l *
          eqv M.grp.logMsg (M.onC3 wc wbit y prow val).prow k * bitE M.β (b col k) l =
        (M.onC3 wc wbit y prow val).wcol col * ∑ k ∈ range (2 ^ M.hc), eqv M.hc prow k *
          ((1 + y) * (wbit l * bitE M.β (b col (2 * k + 0)) l) +
            y * (wbit l * bitE M.β (b col (2 * k + 1)) l)) := by
      intro l
      have := sum_eqv_add 1 M.hc (M.onC3 wc wbit y prow val).prow fun k => bitE M.β (b col k) l
      rw [show M.grp.logMsg = 1 + M.hc from Nat.add_comm _ _]
      simp only [mul_assoc, ← mul_sum]
      rw [this, mul_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      have e2 : eqv M.hc (fun k => (M.onC3 wc wbit y prow val).prow (1 + k)) k = eqv M.hc prow k :=
        eqv_congr (fun i _ => by simp [Rm.onC3]) k
      rw [pow_one, sum_range_succ, sum_range_one, e2]
      simp only [eqv, Rm.onC3, range_one, prod_singleton]
      simp
      ring
    simp only [e]
    rw [← mul_sum, sum_comm, hF]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  simp only [h1]
  have h2 : 2 ^ M.grp.kappa = 2 ^ (M.kappa - 1) + 2 ^ (M.kappa - 1) := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hk1]; rfl
  rw [h2, sum_range_add, sum_eq_zero fun c hc => by
    have := mem_range.1 hc
    simp only [Rm.onC3]; rw [if_neg (by omega), zero_mul], zero_add,
    ← sum_subset (range_subset_range.2 hlen) fun c _ hc => by
      have := mt mem_range.2 hc
      simp only [Rm.onC3]; rw [if_neg (by omega), zero_mul]]
  have h3 : ∑ i ∈ range M.kept.length, (M.onC3 wc wbit y prow val).wcol (2 ^ (M.kappa - 1) + i) *
      F (2 ^ (M.kappa - 1) + i) = ∑ i ∈ range M.kept.length,
      wc (M.kept.getD i 0) * F (2 ^ (M.kappa - 1) + i) := sum_congr rfl fun i hi => by
    have := mem_range.1 hi
    simp only [Rm.onC3]
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  rw [h3, sum_getD 0 M.kept_nodup fun x i => wc x * F (2 ^ (M.kappa - 1) + i)]
  have h4 : ∑ x ∈ M.kept.toFinset, wc x * F (2 ^ (M.kappa - 1) + M.kept.idxOf x) =
      ∑ x ∈ range 4 ×ˢ range 8 ×ˢ range (2 ^ (M.le - M.hc)),
        if x ∈ M.kept then wc x * F (2 ^ (M.kappa - 1) + M.kept.idxOf x) else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [List.mem_toFinset, mem_filter]
    exact ⟨fun h => ⟨M.mem_kept h, h⟩, fun h => h.2⟩
  rw [h4, sum_product]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun w _ => ?_
  conv_rhs => rw [show M.le = M.hc + (M.le - M.hc) by omega, sum_pow_add]
  refine sum_congr rfl fun h _ => ?_
  have hd : ∀ l ∈ range (2 ^ M.hc), (2 ^ M.hc * h + l) / 2 ^ M.hc = h ∧
      (2 ^ M.hc * h + l) % 2 ^ M.hc = l := fun l hl => by
    have := mem_range.1 hl
    exact ⟨by rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt this, add_zero],
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt this]⟩
  split_ifs with hx
  · rw [hF, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    simp only [Rm.c3, (hd l hl).1, (hd l hl).2, if_pos hx]
    simp [mul_assoc]
  · refine (sum_eq_zero fun l hl => ?_).symm
    simp [Rm.c3, (hd l hl).1, hx, bitE_zero]

end Aggregate.Iop.Inner
