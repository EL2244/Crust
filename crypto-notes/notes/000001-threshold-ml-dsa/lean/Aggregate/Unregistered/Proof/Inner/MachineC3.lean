import Aggregate.Inner.Proof.Machine.C3
import Aggregate.Unregistered.Proof.Inner.MachineBase

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

namespace Aggregate.Iop.Inner.Any

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]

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

end Aggregate.Iop.Inner.Any
