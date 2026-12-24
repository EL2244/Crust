import Refine.GyreHelpedBatch.Proof.SoundJoin
import Refine.GyreHelped.Proof.Wire
/-! # Two helpers on streams of zeros

With two helpers, no corrupt one and one lane, nothing is dealt in messages. On streams of zeros a batch of no groups opens only zeros. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Classical Finset Function Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)
namespace Witness.Pair

abbrev pair : Geometry := ⟨2, 0, 1⟩
abbrev Res := Fin 0 → Circuit.Out 1 Fq
theorem pair_valid : Valid pair := ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide⟩
theorem pair_seeded (i j : Fin 2) (h : i ≠ j) : j ∈ Deal.seeded pair i ∧ j ∉ Deal.solved pair i := by
  revert i j; simp only [Deal.seeded, Deal.solved, Deal.within, mem_filter, mem_univ, true_and]; decide
theorem due_zero (c : Deal.Count) (j : Fin 2) : (fun i => sentCount (g := pair) c i j) = 0 := _root_.funext fun i => by
  unfold sentCount Deal.sent
  split_ifs with h h1 h2 h3 <;> first | rfl | exact absurd (pair_seeded i j h).1 ‹_› | exact absurd ‹_› (pair_seeded i j h).2
theorem tape_zero (got : Fin 2 → List Fq) (j : Fin 2) : Deal.tape pair 0 got j = 0 := _root_.funext fun x => by
  unfold Deal.tape Deal.extract
  refine sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
  simp only [Deal.takenRandom]
  split_ifs with h h1
  · rw [Deal.randomPoly, show (fun j => (0 : Deal.Streams 2) i j _) = 0 from rfl, map_zero, eval_zero]
  · rfl
  · exact absurd (pair_seeded i j h).1 h1

/-- A list of `n` zeros at degree 0, and the polynomials through zeros. -/
def zs (n : ℕ) : List (Fq × ℕ) := List.replicate n (0, 0)
def ps (n : ℕ) : List Fq[X] := polysOf 2 n fun _ => List.replicate n 0
theorem ps_get (n i : ℕ) : (ps n).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, ps, polysOf, List.getElem?_map]
  cases (List.range n)[i]? with
  | none => rfl
  | some k => simp [throughPts, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> simp
theorem interp_zero (lo n : ℕ) {v : ℕ → Ext Fq} (h : ∀ c, v c = 0) (r : Ext Fq) : interp lo n v r = 0 :=
  sum_eq_zero fun j _ => _root_.funext fun k => by simp [Ext.act, h]
/-- The plan from the last fold's coin on. -/
def tail (a : Res) : Plan 1 Fq Res := .echo <| .coin .degree fun _ => .list (zs 64) fun q =>
  if ∀ s : Fin 1, (laneExt q 0 s).mul (laneExt q 16 s) = laneExt q 32 s then .echo (.pass a) else .stop
theorem plan_zero (pub : (Fin 1 → Fq) →ₗ[Fq] Fq) (a : Res) : ∃ (c c' : ℕ) (v : Ext Fq → List (Show Fq)) (T : _ → _ → _ → Plan 1 Fq Res),
    batch pair pub 0 0 0 0 (.ret a) = .deal 0 0 (.take (.deal c c' (.echo (.take (.echo (.list (zs 16) fun _ => .coin (.coin 0) fun γ =>
      .show (v γ) fun o => .echo (.list (zs 16) fun _ => .coin (.coin 1) (T γ o)))))))) ∧ (∀ γ, (v γ).length = 32) ∧
    ∀ γ r, ¬ IsNode 0 3 r → T γ (List.replicate 32 0) r = tail a := by
  rw [show batch pair pub 0 0 0 0 (.ret a) = .deal 0 0 (.take (checkTo pair pub 0 0 0 [] (.pass a))) by rw [← check_to]; rfl]
  refine ⟨_, _, _, _, rfl, fun γ => by simp; rfl, fun γ r hr => ?_⟩
  show (if IsNode 0 3 r then _ else lastOpen pair 0 0 0 _ (interp 0 2 _ r) (interp 0 2 _ r) (interp 0 3 _ r) (.pass a)) = _
  have rd (i) : Ext.read (0 : ℕ → Fq) i = 0 := rfl
  rw [if_neg hr, interp_zero, interp_zero, interp_zero]
  · unfold lastOpen tail
    congr 2
  · intro c
    have e (k : ℕ) : (List.replicate 32 (0 : Fin 1 → Fq)).getD k 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
    split_ifs <;> funext k <;> simp only [kept, e, map_zero] <;> simp
  all_goals intro c; unfold chunk; split_ifs <;> simp [rd]
end Witness.Pair
end Refine.GyreHelpedBatch
