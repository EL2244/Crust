import Gyre.Async.Proof.Model.HidingShare
import Gyre.Async.Statement.Model.Arithmetic
import Gyre.Async.Statement.Model.Lagrange
namespace Gyre.Async.Game
open Gyre.Async.Hiding
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] (c : Ctx K A P)
variable {f m : ℕ} {js : List ℕ} {lg : ℕ → K} (vec : ℕ → List A) (γ : ℕ → A)

def movedVec (lg : ℕ → K) (h : ℕ) : List A := (vec h).mapIdx fun k y => y + lg h • γ k
omit [DecidableEq A] in
theorem movedVec_getD {h k : ℕ} (hk : k < (vec h).length) : (movedVec vec γ lg h).getD k 0 = (vec h).getD k 0 + lg h • γ k := by
  simp [movedVec, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hk]
omit [DecidableEq A] [DecidableEq P] in
theorem interp_moved (hn : js.Nodup) (hN : ∀ j ∈ js, j ≤ c.I.N) (hl : f < js.length)
    (hp : ∀ a : A, IsPoly K f fun j => lg j • a) (hm : ∀ j ∈ js, (vec j).length = m) {k : ℕ} (hk : k < m) (j : ℕ) :
    c.I.interp (js.take (f + 1)) (fun h => (movedVec vec γ lg h).getD k 0) j =
      c.I.interp (js.take (f + 1)) (fun h => (vec h).getD k 0) j + lg j • γ k := by
  rw [interp_congr c.I fun h hh => movedVec_getD vec γ (hm h (List.mem_of_mem_take hh) ▸ hk), interp_add,
    interp_of_isPoly c.I (hn.sublist (List.take_sublist _ _)) (fun l h => hN l (List.mem_of_mem_take h)) (hp _)
      (by rw [List.length_take]; omega)]
omit [DecidableEq P] in
theorem onDeg_moved (hn : js.Nodup) (hN : ∀ j ∈ js, j ≤ c.I.N) (hl : f < js.length)
    (hp : ∀ a : A, IsPoly K f fun j => lg j • a) : c.onDeg f m js (movedVec vec γ lg) = c.onDeg f m js vec := by
  by_cases hm : ∀ j ∈ js, (vec j).length = m
  · rw [Bool.eq_iff_iff]
    simp only [Ctx.onDeg, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
    refine forall₂_congr fun j hj => and_congr (by simp [movedVec]) (forall₂_congr fun k hk => ?_)
    rw [interp_moved c vec γ hn hN hl hp hm hk, movedVec_getD vec γ (hm j hj ▸ hk), add_left_inj]
  · push Not at hm
    obtain ⟨j, hj, e⟩ := hm
    have no (v : ℕ → List A) (h : (v j).length ≠ m) : c.onDeg f m js v = false :=
      List.all_eq_false.2 ⟨j, hj, by simp [h]⟩
    rw [no _ e, no _ (by simpa [movedVec] using e)]
omit [DecidableEq A] [DecidableEq P] in
theorem atZero_moved (hn : js.Nodup) (hN : ∀ j ∈ js, j ≤ c.I.N) (hl : f < js.length)
    (hp : ∀ a : A, IsPoly K f fun j => lg j • a) (h0 : lg 0 = 1) (hm : ∀ j ∈ js, (vec j).length = m) :
    c.atZero f m js (movedVec vec γ lg) = (c.atZero f m js vec).mapIdx fun k y => y + γ k := by
  refine List.ext_getElem (by simp [Ctx.atZero]) fun k h1 _ => ?_
  have hk : k < m := by simpa [Ctx.atZero] using h1
  simp only [Ctx.atZero, List.getElem_map, List.getElem_range, List.getElem_mapIdx,
    interp_moved c vec γ hn hN hl hp hm hk, h0, one_smul]
omit [DecidableEq A] in
theorem shares_lag (I : Nodes K) {d : ℕ} {Z : List ℕ} (hZ : Positions I.N Z) (hd : Z.length ≤ d) (M : Submodule K A) {Δ : A}
    (hΔ : Δ ∈ M) : ∃ e : ℕ → A, (∀ k, e k ∈ M) ∧
      ∀ j : ℕ, Δ + ((List.range' 1 d).map fun k => (j : A) ^ k * e k).sum = lag I Z j • Δ := by
  obtain ⟨a', ha'⟩ := lag_isPoly (V := M) I hZ hd ⟨Δ, hΔ⟩
  have ha (x : ℕ) : lag I Z x • Δ = ∑ k ∈ Finset.range (d + 1), ((x : K) ^ k) • (a' k : A) := by
    simpa using congrArg Subtype.val (ha' x)
  refine ⟨fun k => a' k, fun k => (a' k).2, fun j => ?_⟩
  have h0 : Δ = a' 0 := by simpa [lag_zero I hZ, Finset.sum_range_succ'] using ha 0
  rw [ha, Finset.sum_range_succ', sum_range', add_comm, pow_zero, one_smul, ← h0]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by simp [Algebra.smul_def, add_comm]
end Gyre.Async.Game
