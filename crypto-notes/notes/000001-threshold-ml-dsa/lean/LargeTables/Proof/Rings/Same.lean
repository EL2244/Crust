import LargeTables.Proof.Rings.Rows

/-! # The rows of a place at same lie in the ideal of the other rows -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine

/-- Modulo N, what each multiplier that kills an ideal kills lies in this ideal. -/
theorem mem_of_killed {N : ℕ} [NeZero N] (I : Ideal (ZMod N)) {x : ZMod N} (h : ∀ c, (∀ y ∈ I, c * y = 0) → c * x = 0) : x ∈ I := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (I.comap (Int.castRingHom (ZMod N)))).principal
  have mem (a : ℤ) : (a : ZMod N) ∈ I ↔ d ∣ a := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hd]; rfl
  obtain ⟨e, he⟩ := (mem N).1 (by simp)
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  have z := h e fun y hy => by
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨k, rfl⟩ := (mem b).1 hy
    rw [← Int.cast_mul, ← mul_assoc, mul_comm e, ← he]; simp
  rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, he, mul_comm d] at z
  exact (mem a).2 (Int.dvd_of_mul_dvd_mul_left (fun c => NeZero.ne N (by simpa [c] using he)) z)

namespace Setting.Program
variable {G : Setting} {ρ : G.Rg} (P : G.Program)
theorem rowValue_further (m : G.Slotted) (e : G.Further ρ) : P.rowValue m (.further e) =
    ((P.further ρ e).map fun t => t.1 * (G.kind ρ).out ((t.2.2.factors (m t.2.1.1)).1 * (t.2.2.factors (m t.2.1.1)).2) t.2.1.2).sum := by
  simp only [rowValue_eq, row, List.map_map, Function.comp_def, Ring.tr_lane, smul_mul_assoc, map_smul, smul_eq_mul]
  induction P.further ρ e with
  | nil => simp
  | cons e L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih, sum_ite_eq, mem_univ, if_true]
/-- A sum with factors in the values, of wires with equal slots that have the rows of their domain. -/
def Even (x : G.Line ρ) : Prop := (∃ k : G.V ρ, x.const = algebraMap _ _ k) ∧
  ∀ t ∈ x.terms, (∃ k : G.V ρ, t.1 = algebraMap _ _ k) ∧ P.slice (.prog t.2) ≠ 0 ∧ (P.shape ρ t.2).Plain
variable {P} {w : G.Slotted} {c : G.V ρ}
theorem Even.near {x : G.Line ρ} (h : P.Even x) (hc : ∀ y i, c * P.rowValue w (.guard (ρ := ρ) y i) = 0) :
    ∃ a : G.V ρ, ∀ s, c • (x.at (w s ρ <| .prog ·) - algebraMap _ _ a) = 0 := by
  obtain ⟨l, k⟩ := x
  obtain ⟨⟨k, rfl⟩, h⟩ := h
  induction l with
  | nil => exact ⟨k, fun s => by simp [Line.at]⟩
  | cons t l ih =>
    obtain ⟨a, ha⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨⟨f, hf⟩, sl, pl⟩ := h t List.mem_cons_self
    obtain ⟨b, hb⟩ := (pl.2 fun s => c • w s ρ (.prog t.2)).1 ⟨fun s hs => absurd (pl.1 ▸ mem_univ s) hs, fun i => by
      have := hc (.prog t.2) i
      rw [P.rowValue_guard _ sl] at this
      simpa only [Ring.guarded, held, pl.1, mem_univ, if_true, mul_smul_comm, map_smul, smul_eq_mul, mul_sum] using this⟩
    by_cases L : Nonempty (G.kind ρ).Lane
    · let b₀ := (G.kind ρ).out (w G.base ρ (.prog t.2)) L.some
      have e : c * b₀ = b := by simpa only [map_smul, Pi.smul_apply, smul_eq_mul, Ring.out_algebraMap] using congrArg ((G.kind ρ).out · L.some) (hb G.base)
      refine ⟨f * b₀ + a, fun s => ?_⟩
      have u := ha s; have v := hb s
      simp only [Line.at, List.map_cons, List.sum_cons, hf, Algebra.smul_def, map_add, map_mul, ← e] at u v ⊢
      linear_combination u + algebraMap _ _ f * v
    · have e : (1 : G.P ρ) = 0 := by
        have := not_nonempty_iff.1 L
        rw [← (G.kind ρ).inn_one, Subsingleton.elim (1 : (G.kind ρ).Lane → G.V ρ) 0, map_zero]
      have := subsingleton_of_zero_eq_one e.symm
      exact ⟨0, fun _ => Subsingleton.elim ..⟩
/-- **The one case of layout 4.** -/
theorem same_mem {v : G.Value ρ} {u : G.Kept ρ} {l} (hv : P.value ρ v = some u) (how : u.how = .values l)
    (even : ∀ t ∈ l, ∃ x y, t.2.2 = .prod x y ∧ P.Even x ∧ P.Even y) {e : G.Further ρ} {a : G.Pos ρ}
    (he : P.further ρ e = (-1, u.pos, .prod ⟨[(1, u.wire)], 0⟩ ⟨[], 1⟩) :: l.map fun t => (t.1, a, t.2.2)) (w : G.Slotted) :
    P.rowValue w (.further e) ∈ Ideal.span {a | ∃ z : G.Row ρ, (∀ e', z ≠ .further e') ∧ a = P.rowValue w z} := by
  refine mem_of_killed _ fun c hc => ?_
  have row (z : G.Row ρ) (hz : ∀ e', z ≠ .further e') := hc _ (Ideal.subset_span ⟨z, hz, rfl⟩)
  have one := row (.value v) nofun
  rw [P.rowValue_value _ hv, how, reads] at one
  rw [rowValue_further, he, ← one]
  have same : c * (l.map fun t => t.1 * (G.kind ρ).out ((t.2.2.factors (w a.1)).1 * (t.2.2.factors (w a.1)).2) a.2).sum =
      c * (l.map fun t => t.1 * (G.kind ρ).out ((t.2.2.factors (w t.2.1.1)).1 * (t.2.2.factors (w t.2.1.1)).2) t.2.1.2).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    obtain ⟨x, y, e, hx, hy⟩ := even t ht
    obtain ⟨p, hp⟩ := hx.near fun y i => row _ nofun
    obtain ⟨q, hq⟩ := hy.near fun y i => row _ nofun
    have key (s b) : c * (G.kind ρ).out (x.at (w s ρ <| .prog ·) * y.at (w s ρ <| .prog ·)) b = c * (p * q) := by
      have : c • (x.at (w s ρ <| .prog ·) * y.at (w s ρ <| .prog ·)) = c • algebraMap _ (G.P ρ) (p * q) := by
        have u := hp s; have v := hq s
        simp only [Algebra.smul_def, map_mul] at u v ⊢
        linear_combination y.at (w s ρ <| .prog ·) * u + algebraMap _ _ p * v
      simpa only [map_smul, Pi.smul_apply, smul_eq_mul, Ring.out_algebraMap] using congrArg ((G.kind ρ).out · b) this
    simp only [e, Term.factors, mul_left_comm c, key]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  rw [mul_add, same, mul_sub]
  simp [Term.factors, Line.at]; ring
end Setting.Program
end LargeTables
