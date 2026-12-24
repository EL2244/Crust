import GyreHelped.Engine.Proof.Check.FoldSound
import GyreHelped.Engine.Proof.Hide.Fold
/-! # The lanes of the claims across the folds

Read the helpers as lanes: a vector over the `M` helpers is sixteen values of `Fin M → ℤ/q`, and the fold acts on each helper
apart, as it acts on each lane. For two runs of the check (before and after a change), the claims' difference in each helper
is a value of the field. The invariant `LanesInv` says that the lanes, through all helpers' points, of these differences are the
lanes of the move of the claims' right side. A fold keeps it when the moves of its kept values have the lanes of the changes of
their products, since in each helper the products at the nodes `1, …, K` add up to the claim, and the new claim is the product
polynomial at the coin. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
set_option linter.constructorNameAsVariable false

namespace Hide
variable {M : ℕ}

/-- The two claims' difference in helper `a`: `⟨u², v²⟩ - ⟨u¹, v¹⟩` over `len` entries, in the field. -/
def claimDiff (len : ℕ) (U₁ V₁ U₂ V₂ : ℕ → Ext (Fin M → Fq)) (a : Fin M) : F16 :=
  ∑ i ∈ range len, (((U₂ i).lane a).ev * ((V₂ i).lane a).ev - ((U₁ i).lane a).ev * ((V₁ i).lane a).ev)
/-- Lane `s` of sixteen polynomials, in the field. -/
def polyLane (κ : ℕ) (P : Ext Fq[X]) (s : Fin κ) : F16 := Ext.ev fun k => (P k).eval (lanePt s)
/-- The weight of helper `a` at lane `s`, through all helpers' points. -/
def laneW (κ : ℕ) (s : Fin κ) (a : Fin M) : F16 := algebraMap Fq F16 (helperWeight univ a (lanePt s))
/-- The invariant of the folds. -/
def LanesInv (κ len : ℕ) (U₁ V₁ U₂ V₂ : ℕ → Ext (Fin M → Fq)) (ΔZ : Ext Fq[X]) : Prop :=
  ∀ s : Fin κ, polyLane κ ΔZ s = ∑ a, laneW κ s a * claimDiff len U₁ V₁ U₂ V₂ a

theorem polyLane_sub (κ : ℕ) (P Q : Ext Fq[X]) (s : Fin κ) : polyLane κ (P - Q) s = polyLane κ P s - polyLane κ Q s := by
  simp only [polyLane, ← Ext.ev_sub]; congr 1; funext k; simp
theorem polyLane_sum (κ : ℕ) {ι : Type} (t : Finset ι) (P : ι → Ext Fq[X]) (s : Fin κ) :
    polyLane κ (∑ i ∈ t, P i) s = ∑ i ∈ t, polyLane κ (P i) s := by
  simp only [polyLane, ← Ext.ev_sum]; congr 1; funext k; simp [Finset.sum_apply, eval_finset_sum]
theorem polyLane_act (κ : ℕ) (r : Ext Fq) (P : Ext Fq[X]) (s : Fin κ) : polyLane κ (r.act P) s = r.ev * polyLane κ P s := by
  simp only [polyLane, ← Ext.ev_act]; congr 1; funext k
  simp only [Ext.act, eval_finset_sum, eval_smul, smul_eq_mul]
theorem polyLane_interp (κ lo n : ℕ) (P : ℕ → Ext Fq[X]) (r : Ext Fq) (s : Fin κ) :
    polyLane κ (interp lo n P r) s = ∑ c ∈ Ico lo (lo + n), (nodeWeight lo n c r).ev * polyLane κ (P c) s := by
  simp only [interp, polyLane_sum, polyLane_act]

/-- Interpolation at the nodes of a polynomial of small degree gives its value. -/
theorem eval_nodes {lo n : ℕ} (hn : lo + n ≤ q) (P : F16[X]) (hP : P.natDegree < n) (r : Ext Fq) :
    ∑ c ∈ Ico lo (lo + n), (nodeWeight lo n c r).ev * P.eval (c : F16) = P.eval r.ev := by
  have e := Lagrange.eq_interpolate_of_eval_eq (s := Ico lo (lo + n)) (v := (Nat.cast : ℕ → F16))
    (fun c : ℕ => P.eval (c : F16)) (nodes_injOn hn)
    ((degree_le_natDegree).trans_lt (by rw [Nat.card_Ico, Nat.add_sub_cancel_left]; exact_mod_cast hP)) fun _ _ => rfl
  conv_rhs => rw [e]
  simp only [Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C, ev_weight_basis]
  exact sum_congr rfl fun c _ => mul_comm _ _

/-- A fold keeps the invariant. -/
theorem lanesInv_step {κ : ℕ} (K lo len m : ℕ) (hK : 1 ≤ K) (hK16 : K ≤ 16) (hlo : lo ≤ 1) (hlen : len ≤ m * K)
    (U₁ V₁ U₂ V₂ : ℕ → Ext (Fin M → Fq)) (A₁ B₁ A₂ B₂ : Ext (Fin M → Fq)) (ΔZ : Ext Fq[X]) (ΔHs : ℕ → Ext Fq[X])
    (r : Ext Fq)
    (hHs : ∀ c, lo ≤ c → c < lo + (2 * K + 1 - 2 * lo) → c ≠ K → ∀ s : Fin κ, polyLane κ (ΔHs c) s =
      ∑ a, laneW κ s a * ((∑ p ∈ range m, chunkPoly K lo len U₂ A₂ a p * chunkPoly K lo len V₂ B₂ a p).eval (c : F16) -
        (∑ p ∈ range m, chunkPoly K lo len U₁ A₁ a p * chunkPoly K lo len V₁ B₁ a p).eval (c : F16)))
    (hinv : LanesInv κ len U₁ V₁ U₂ V₂ ΔZ) :
    LanesInv κ m (fun p => interp lo (K + 1 - lo) (fun c => chunk K len U₁ A₁ c p) r)
      (fun p => interp lo (K + 1 - lo) (fun c => chunk K len V₁ B₁ c p) r)
      (fun p => interp lo (K + 1 - lo) (fun c => chunk K len U₂ A₂ c p) r)
      (fun p => interp lo (K + 1 - lo) (fun c => chunk K len V₂ B₂ c p) r)
      (interp lo (2 * K + 1 - 2 * lo) (fun c => if c = K then ΔZ - ∑ c' ∈ Ico 1 K, ΔHs c' else ΔHs c) r) := by
  intro s
  set h₁ : Fin M → F16[X] := fun a => ∑ p ∈ range m, chunkPoly K lo len U₁ A₁ a p * chunkPoly K lo len V₁ B₁ a p with hh₁
  set h₂ : Fin M → F16[X] := fun a => ∑ p ∈ range m, chunkPoly K lo len U₂ A₂ a p * chunkPoly K lo len V₂ B₂ a p with hh₂
  have hdeg : ∀ a, (h₂ a - h₁ a).natDegree < 2 * K + 1 - 2 * lo := fun a => by
    have e1 : (h₁ a).natDegree ≤ 2 * (K - lo) := natDegree_sum_le_of_forall_le _ _ fun p _ => natDegree_mul_le.trans (by
      have := chunkPoly_natDegree (K := K) (lo := lo) (len := len) (by unfold q; omega) (by omega) U₁ A₁ a p
      have := chunkPoly_natDegree (K := K) (lo := lo) (len := len) (by unfold q; omega) (by omega) V₁ B₁ a p
      omega)
    have e2 : (h₂ a).natDegree ≤ 2 * (K - lo) := natDegree_sum_le_of_forall_le _ _ fun p _ => natDegree_mul_le.trans (by
      have := chunkPoly_natDegree (K := K) (lo := lo) (len := len) (by unfold q; omega) (by omega) U₂ A₂ a p
      have := chunkPoly_natDegree (K := K) (lo := lo) (len := len) (by unfold q; omega) (by omega) V₂ B₂ a p
      omega)
    exact (natDegree_sub_le _ _).trans_lt (by omega)
  -- the claim before the fold, in each helper, is the sum of the products at the nodes 1, …, K
  have hclaim : ∀ a, claimDiff len U₁ V₁ U₂ V₂ a = ∑ c ∈ Ico 1 (K + 1), ((h₂ a).eval (c : F16) - (h₁ a).eval (c : F16)) := by
    intro a
    have s1 := sum_chunks (m := m) (lo := lo) hK (by unfold q; omega) hlo hlen U₁ V₁ A₁ B₁ a
    have s2 := sum_chunks (m := m) (lo := lo) hK (by unfold q; omega) hlo hlen U₂ V₂ A₂ B₂ a
    simp only [← eval_mul, ← eval_finset_sum] at s1 s2
    rw [claimDiff, sum_sub_distrib, sum_sub_distrib, ← s1, ← s2]
  -- the new claim, in each helper, is the product polynomial at the coin
  have hnew : ∀ a, claimDiff m (fun p => interp lo (K + 1 - lo) (fun c => chunk K len U₁ A₁ c p) r)
      (fun p => interp lo (K + 1 - lo) (fun c => chunk K len V₁ B₁ c p) r)
      (fun p => interp lo (K + 1 - lo) (fun c => chunk K len U₂ A₂ c p) r)
      (fun p => interp lo (K + 1 - lo) (fun c => chunk K len V₂ B₂ c p) r) a = (h₂ a - h₁ a).eval r.ev := by
    intro a
    rw [claimDiff, eval_sub, hh₁, hh₂, eval_finset_sum, eval_finset_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [ev_chunk_at, ev_chunk_at, ev_chunk_at, ev_chunk_at, eval_mul, eval_mul]
  have hnodes : ∀ a, ∑ c ∈ Ico lo (lo + (2 * K + 1 - 2 * lo)), (nodeWeight lo (2 * K + 1 - 2 * lo) c r).ev *
      ((h₂ a).eval (c : F16) - (h₁ a).eval (c : F16)) = (h₂ a - h₁ a).eval r.ev := fun a => by
    rw [← eval_nodes (lo := lo) (n := 2 * K + 1 - 2 * lo) (by unfold q; omega) _ (hdeg a) r]
    exact sum_congr rfl fun c _ => by rw [eval_sub]
  have hK' : K ∈ Ico lo (lo + (2 * K + 1 - 2 * lo)) := by simp; omega
  have hv : ∀ c ∈ Ico lo (lo + (2 * K + 1 - 2 * lo)),
      polyLane κ (if c = K then ΔZ - ∑ c' ∈ Ico 1 K, ΔHs c' else ΔHs c) s =
        ∑ a, laneW κ s a * ((h₂ a).eval (c : F16) - (h₁ a).eval (c : F16)) := by
    intro c hc
    by_cases hcK : c = K
    · subst hcK
      rw [if_pos rfl, polyLane_sub, polyLane_sum, hinv s]
      rw [sum_congr rfl fun c' (hc' : c' ∈ Ico 1 c) => hHs c' (by simp at hc'; omega) (by simp at hc'; omega)
        (by simp at hc'; omega) s]
      rw [sum_comm, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [hclaim a, ← mul_sum, ← mul_sub, sum_Ico_succ_top (by omega), add_sub_cancel_left]
    · rw [if_neg hcK]
      simp only [mem_Ico] at hc
      exact hHs c hc.1 hc.2 hcK s
  rw [polyLane_interp, sum_congr rfl fun c hc => by rw [hv c hc]]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [hnew a, ← hnodes a, mul_sum]
  exact sum_congr rfl fun c _ => by ring
end Hide
end GyreHelped.Engine
