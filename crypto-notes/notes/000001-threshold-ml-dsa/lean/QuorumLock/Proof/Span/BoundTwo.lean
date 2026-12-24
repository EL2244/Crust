import QuorumLock.Proof.Span.Reduced
import QuorumLock.Proof.Span.RankCount
/-! # The second bound on a relation -/
open Finset Matrix
open scoped BigOperators

namespace QuorumLock

theorem point_injOn {F ι : Type} [Field F] (x : ι → F) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (s : Set (Option ι)) : Set.InjOn (point x) s := by
  intro a _ b _ h
  cases a with
  | none => cases b with
    | none => rfl
    | some j => exact absurd h.symm (h0 j)
  | some i => cases b with
    | none => exact absurd h (h0 i)
    | some j => exact congrArg some (hx h)

theorem mult_eq_av {F : Type} [Field F] [Fintype F] {r K : ℕ} (Hm : Matrix (Fin r) (Fin K) F) (a : Fin r) :
    mult (Hm a) = LowRank.av Hm a := rfl

open Classical in
theorem small_relation_rank {F : Type} [Field F] [Fintype F] {ι G : Type} [Fintype ι] [Fintype G] [DecidableEq G]
    (x : ι → F) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) {K D : ℕ}
    (hD : Fintype.card ι + 1 ≤ 2 * D) (e : G ≃ Fin (Fintype.card G))
    (Hm : Matrix (Fin (Fintype.card G)) (Fin K) F) (h : SmallRelation K D x (fun g => Hm (e g))) :
    ∃ (D : ℕ) (s : Finset (Option ι)) (v : Option ι → F) (grp : Option ι → Fin (Fintype.card G))
      (lam : Option ι → F),
      Set.InjOn v s ∧ (∀ (k : Fin (K + 1)) (i : Fin D), ∑ j ∈ s, lam j * LowRank.av Hm (grp j) k * v j ^ (i : ℕ) = 0) ∧
      (∀ g, (s.filter (fun j => grp j = g)).card ≤ D) ∧ (∀ g, ∃ j ∈ s, grp j = g ∧ lam j ≠ 0) ∧
      (s.filter (fun j => lam j ≠ 0)).card ≤ 2 * D := by
  obtain ⟨S, grp, lam, _h0S, hlam, hmeet, hsz, hrel⟩ := h
  refine ⟨D, S, point x, fun a => e (grp a), lam, point_injOn x hx h0 _, ?_, ?_, ?_, ?_⟩
  · intro k i
    have := congrFun (congrFun hrel k) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mult_eq_av]; ring
  · intro g
    have := hsz (e.symm g)
    refine le_trans (le_of_eq ?_) this
    congr 1; ext a; simp [Equiv.eq_symm_apply]
  · intro g
    obtain ⟨a, ha, hg⟩ := hmeet (e.symm g)
    exact ⟨a, ha, by simp [hg], hlam a ha⟩
  · refine le_trans (Finset.card_filter_le _ _) (le_trans ?_ hD)
    refine le_trans (Finset.card_le_univ _) (le_of_eq ?_)
    simp

theorem boundTwo_exponent (r K ρ : ℕ) (h : ρ ≤ r) :
    (((r - 1) * ρ + (r - ρ) * K : ℕ) : ℤ) - ρ * ρ - r * K = -((ρ : ℤ) * ((K : ℤ) + 1 + ρ - r)) := by
  have h1 : ((r - ρ : ℕ) : ℤ) = r - ρ := by omega
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : ρ = 0 := by omega
    subst this; simp
  have h2 : ((r - 1 : ℕ) : ℤ) = r - 1 := by omega
  push_cast [h1, h2]; ring

theorem halfRank_le {r : ℕ} (hr : 1 ≤ r) : halfRank r ≤ r := by
  unfold halfRank; omega

theorem small_relation_boundTwo {F : Type} [Field F] [Fintype F] {ι G : Type} [Fintype ι] [DecidableEq ι]
    [Fintype G] [DecidableEq G] (x : ι → F) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (K D : ℕ)
    (hF : 3 ≤ Fintype.card F) (hD : Fintype.card ι + 1 ≤ 2 * D) (hr : 1 ≤ Fintype.card G) :
    tableProb K (SmallRelation (G := G) K D x) ≤ boundTwo (Fintype.card F) K (Fintype.card G) := by
  classical
  set r := Fintype.card G
  set Qf := Fintype.card F
  set e : G ≃ Fin r := Fintype.equivFin G
  have hcnt := LowRank.low_rank_count (F := F) (K := K) hr hF (Option ι)
  set ρ := max 1 (r / 2) with hρ
  have hinj : (univ.filter (fun H : G → Fin K → F => SmallRelation K D x H)).card ≤
      (univ.filter (fun Hm : Matrix (Fin r) (Fin K) F => ∃ (D : ℕ) (s : Finset (Option ι)) (v : Option ι → F)
        (grp : Option ι → Fin r) (lam : Option ι → F),
        Set.InjOn v s ∧ (∀ (k : Fin (K + 1)) (i : Fin D), ∑ j ∈ s, lam j * LowRank.av Hm (grp j) k * v j ^ (i : ℕ) = 0) ∧
        (∀ g, (s.filter (fun j => grp j = g)).card ≤ D) ∧ (∀ g, ∃ j ∈ s, grp j = g ∧ lam j ≠ 0) ∧
        (s.filter (fun j => lam j ≠ 0)).card ≤ 2 * D)).card := by
    refine Finset.card_le_card_of_injOn (fun H a => H (e.symm a)) (fun H hH => ?_) ?_
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hH ⊢
      exact small_relation_rank x hx h0 hD e _ (by simpa using hH)
    · intro H _ H' _ hh
      funext g k
      have := congrFun (congrFun hh (e g)) k
      simpa using this
  have hcard : (Nat.card (G → Fin K → F) : ℝ) = (Qf : ℝ) ^ (r * K) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := G), Nat.card_eq_fintype_card (α := Fin K), Fintype.card_fin]
    push_cast; rw [← pow_mul, mul_comm]
  have hQ : (0 : ℝ) < Qf := by have : 0 < Qf := by omega
                               exact_mod_cast this
  unfold tableProb boundTwo halfRank
  rw [Fintype.card_eq_nat_card, hcard]
  rw [div_le_iff₀ (by positivity)]
  have hc : ((univ.filter (fun H : G → Fin K → F => SmallRelation K D x H)).card : ℝ) * (Qf : ℝ) ^ (ρ * ρ) ≤
      2 * (Qf : ℝ) ^ ((r - 1) * ρ + (r - ρ) * K) := by
    have := le_trans (Nat.mul_le_mul_right _ hinj) hcnt
    exact_mod_cast this
  have hρr : ρ ≤ r := halfRank_le hr
  have key : (2 : ℝ) * (Qf : ℝ) ^ ((r - 1) * ρ + (r - ρ) * K) =
      2 * (Qf : ℝ) ^ (-((ρ : ℤ) * ((K : ℤ) + 1 + ρ - r))) * (Qf : ℝ) ^ (r * K) * (Qf : ℝ) ^ (ρ * ρ) := by
    rw [mul_assoc, mul_assoc, ← zpow_natCast, ← zpow_natCast (n := r * K), ← zpow_natCast (n := ρ * ρ),
      ← zpow_add₀ hQ.ne', ← zpow_add₀ hQ.ne', ← boundTwo_exponent r K ρ hρr]
    congr 2; push_cast; ring
  rw [key] at hc
  have hp : (0 : ℝ) < (Qf : ℝ) ^ (ρ * ρ) := by positivity
  have h2 := le_of_mul_le_mul_right hc hp
  refine le_trans (le_of_eq ?_) h2
  congr 2
  ext H; simp
end QuorumLock
