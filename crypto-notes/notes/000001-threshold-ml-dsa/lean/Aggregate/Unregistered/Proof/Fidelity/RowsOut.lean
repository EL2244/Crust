import Aggregate.Circuit.Proof.Fidelity.RowsOut
import Aggregate.Circuit.Statement.Fidelity.Value
import Aggregate.Unregistered.Statement.Fidelity.Rows
open Aggregate.Iop.Inner

open Finset hiding val toList

namespace Aggregate.Iop.Fidelity.Rows.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Top hiding GClaims LinkOut Parts
open Aggregate.Iop.Inner hiding Rm LinkOut Machine Parts
open Aggregate.Iop.Inner.Any (Rm LinkOut Machine)

variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} (φ : R →ₐ[K] E) {σ : ℕ → K} {M : Any.Rm K} {kw0 kw1 : List (ℕ × ℕ)}

def older (M : Any.Rm K) : Inner.Rm K :=
  { β := M.β, n := M.n, lr0 := M.lr0, hc := M.hc, kappa := M.kappa, KB := M.KB, grind := M.grind, lr := M.lr,
    le := M.le, lc := M.lc, we := M.we, wk := M.wk, ck := M.ck, lck := M.lck, mc := M.mc, lmc := M.lmc,
    mult := M.mult, lm := M.lm, one := M.one, wec := M.wec, wkc := M.wkc, nclear := M.nclear, gamma := M.gamma,
    beta := M.beta, alpha := M.alpha, nItems := M.nItems, len := M.len, clearAt := M.clearAt, kw := M.kw,
    bm := ∅, s := M.s }

theorem words_older (h : Words X M kw0 kw1) : Rows.Words X (older M) kw0 kw1 := h

theorem kept_older {x : ℕ × ℕ × ℕ} (h : x ∈ M.kept) : x ∈ (older M).kept := by
  rw [Any.Rm.kept, List.mem_filter] at h
  refine List.mem_filter.2 ⟨h.1, ?_⟩
  have h2 := h.2
  by_cases a : x.1 < 2
  · simp only [a, if_true] at h2 ⊢
    exact decide_eq_true (of_decide_eq_true h2)
  · simp only [a, if_false, decide_eq_true_eq] at h2
    simp only [h2.1, show ¬ (3 < 2) by omega, show ¬ (3 = 2) by omega, if_false]
    exact decide_eq_true h2.2

def Shows (σ : ℕ → K) (M : Any.Rm K) (x : C3Claim R) (c : Inner.Claim E) : Prop :=
  (∃ wc : ℕ × ℕ × ℕ → E, c.wcol = (M.onC3 wc 0 0 0 0).wcol ∧
    Lists φ σ x.wcol (shapeOf M [] []).cols.length fun i => wc ((shapeOf M [] []).cols.getD i 0)) ∧
  Lists φ σ x.wbit 64 c.wbit ∧ Lists φ σ x.prow (M.hc + 1) c.prow ∧ val φ σ x.value = c.val

theorem shows_of_older {x : C3Claim R} {wc wb pr} {y v : E}
    (h : Rows.Shows φ σ (older M) x ((older M).onC3 wc wb y pr v)) : Shows φ σ M x (M.onC3 wc wb y pr v) := by
  obtain ⟨⟨w, h1, h2⟩, h3⟩ := h
  refine ⟨⟨w, funext fun c => ?_, h2⟩, h3⟩
  simp only [Any.Rm.onC3]
  split_ifs with a
  · have hm : M.kept.getD (c - 2 ^ (M.kappa - 1)) 0 ∈ (older M).kept := by
      rw [List.getD_eq_getElem _ _ a.2]; exact kept_older (List.getElem_mem _)
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
    have := congrFun h1 (2 ^ ((older M).kappa - 1) + j)
    simp only [Inner.Rm.onC3, Nat.add_sub_cancel_left, Nat.le_add_right, hj, and_self, if_true] at this
    rwa [List.getD_eq_getElem _ _ hj, e] at this
  · rfl

end Aggregate.Iop.Fidelity.Rows.Any
