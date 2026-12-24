import NistP.SmallBase.Check.Rows
import NistP.SmallBase.Math.Table
import Mathlib.Data.List.GetD
/-! # The slope plane with η six times as large, and the way out of it -/
namespace NistP.SmallBase
variable {K : Type} [Field K] [DecidableEq K] {a b : K}

def Plane.sixth (p : Plane K) : Plane K := { p with η := p.η / 6 }

theorem double_sixth (p : Plane K) : ((ringOps K).double p).sixth = (ringOps K).double p.sixth := by
  simp only [Ops.double, Plane.sixth, ringOps, Plane.mk.injEq, true_and]; ring
theorem doubles_sixth : ∀ (k : ℕ) (p : Plane K), ((ringOps K).doubles k p).sixth = (ringOps K).doubles k p.sixth
  | 0, _ => rfl
  | k + 1, p => by rw [Ops.doubles, doubles_sixth k, double_sixth, Ops.doubles]
theorem chain_sixth (c : ℕ) : ∀ (t : ℕ) (p : Plane K), ((ringOps K).chain c t p).map Plane.sixth = (ringOps K).chain c t p.sixth
  | 0, _ => rfl
  | t + 1, p => by rw [Ops.chain, List.map_cons, chain_sixth c t, doubles_sixth, Ops.chain]

/-- What exit3 gives: (X, N·Z²) over Z/3. -/
def Left (P : Pt a b) (q : (K × K) × K) : Prop := q.2 ≠ 0 ∧ Over (q.2 / 3) P (q.1.1, q.1.2 * q.2 ^ 2)

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h3

theorem common3_spec {ps : List ((K × K) × K)} (hn : 2 ≤ ps.length) :
    let c := (ringOps K).common3 ps
    let F := (ps.map (·.2)).prod
    c.2 = (F ^ 2, F ^ 3) ∧ c.1.length = ps.length ∧ ∀ (P : Pt a b) i (h : i < ps.length), Left P ps[i] → Over F P ((ringOps K).nth c.1 i) := by
  obtain ⟨e, k⟩ := cofactors_spec (h := ps.map (·.2)) (by simpa)
  have l : ((ringOps K).common3 ps).1.length = ps.length := by simp [Ops.common3, ← k.length_eq]
  refine ⟨by simp only [Ops.common3, e, show (ringOps K).mul = (· * ·) from rfl, Prod.mk.injEq]; constructor <;> ring, l, fun P i hi ⟨_, x, y, o, e'⟩ => ⟨x, y, o, ?_⟩⟩
  have := List.Forall₂.get k (i := i) (by simpa) (k.length_eq ▸ by simpa)
  simp only [List.get_eq_getElem, List.getElem_map] at this
  rw [Ops.nth, List.getD_eq_getElem _ _ (l ▸ hi), ← e]
  simp only [Ops.common3, List.getElem_zipWith, ← this, Prod.mk.injEq] at e' ⊢
  field_simp at e'
  have key (u : K) : ps[i].1.1 * ((u + u + u) * (u + u + u)) = x * (u * ps[i].2) ^ 2 ∧
      ps[i].1.2 * (u + u + u) * (ringOps K).triple ((ringOps K).triple (u * ps[i].2 * (u * ps[i].2))) = 2 * y * (u * ps[i].2) ^ 3 := by
    simp only [Ops.triple, Ops.dbl, ringOps]
    exact ⟨by linear_combination u ^ 2 * e'.1, by linear_combination u ^ 3 * ps[i].2 ^ 2 * e'.2⟩
  exact key _

include h2

theorem exit3_spec {P : Pt (-3 : K) b} {p : Plane K} (h : InPlane P p.sixth) : Left P ((ringOps K).exit3 p) := by
  obtain ⟨z, x, y, i, e⟩ := h.leave h2 h3
  have w : p.w = p.e + p.t := h.1
  have h6 : (6 : K) ≠ 0 := by rw [show (6 : K) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have q : ((ringOps K).leave 3 216 p.sixth).2 = ((ringOps K).exit3 p).2 := by
    simp only [Ops.leave, Ops.exit3, Plane.sixth, ringOps]; field_simp; ring
  rw [q] at z e
  refine ⟨z, x, y, i, ?_⟩
  have q' := q
  generalize ((ringOps K).exit3 p).2 = Z at e q ⊢
  simp only [Ops.leave, show (ringOps K).mul = (· * ·) from rfl] at q
  simp only [Ops.leave, show (ringOps K).mul = (· * ·) from rfl, q, Prod.mk.injEq] at e
  simp only [Ops.exit3, Ops.triple, Ops.dbl, Plane.sixth, ringOps, w, Prod.mk.injEq] at e ⊢
  field_simp
  constructor
  · linear_combination e.1
  · linear_combination e.2

theorem states_spec {s : Shape} (hc : 1 ≤ s.columns) (ht : 1 ≤ s.teeth) {P : Pt (-3 : K) b} {p : Plane K} (h : InPlane P p.sixth) (H : Long P) :
    let st := (ringOps K).states s p
    Left (2 • P) ((ringOps K).exit3 st.1) ∧ st.2.length = s.teeth ∧ ∀ v (hv : v < st.2.length), Left (2 ^ s.tooth v • P) ((ringOps K).exit3 st.2[v]) := by
  have d := h.double h2 h3 H
  obtain ⟨l, k⟩ := InPlane.chain h2 h3 s.columns (s.teeth - 1) (d.doubles h2 h3 (s.columns - 1) (H.pow 1)) ((H.pow 1).pow _)
  simp only [← double_sixth, ← doubles_sixth, ← chain_sixth, List.length_map, List.getElem_map] at d l k
  obtain ⟨L, eL⟩ : ∃ L, L = p :: (ringOps K).chain s.columns (s.teeth - 1) ((ringOps K).doubles (s.columns - 1) ((ringOps K).double p)) := ⟨_, rfl⟩
  have len : L.length = s.teeth := by simp only [eL, List.length_cons, l]; omega
  have all (v) (hv : v < L.length) : InPlane (2 ^ (s.columns * v) • P) L[v].sixth := by
    subst eL
    match v, hv with
    | 0, _ => simpa using h
    | v + 1, hv =>
      have := k v (by simpa using hv)
      rw [smul_smul, smul_smul, ← pow_add, ← pow_add, show s.columns * v + (s.columns - 1) + 1 = s.columns * (v + 1) by rw [mul_add]; omega] at this
      exact this
  simp only [Ops.states, ← eL]
  refine ⟨exit3_spec h2 h3 d, by split <;> simp [len]; omega, fun v hv => exit3_spec h2 h3 ?_⟩
  by_cases z : s.shift = 0
  · simp only [z, if_true] at hv ⊢; rw [Shape.tooth, if_neg (by simp [z])]; exact all v hv
  simp only [z, if_false, List.getElem_append, List.length_dropLast, len] at hv ⊢
  split
  · rw [Shape.tooth, if_neg (by omega), List.getElem_dropLast]; exact all ..
  · rw [Shape.tooth, if_pos ⟨z, by simp [len] at hv; omega⟩, List.getElem_singleton, doubles_sixth]; exact h.doubles h2 h3 _ H

end NistP.SmallBase
