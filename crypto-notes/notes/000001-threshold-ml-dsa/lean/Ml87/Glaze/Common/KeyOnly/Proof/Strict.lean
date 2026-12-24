import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
import Ml87.Glaze.Common.KeyOnly.Proof.Player
-- A copy of `Common.KeyOnly.Proof.Strict`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # The signer's side under a fixed function -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal
variable {α τ : Type} {F : Signer} (C : Caps) (χ : PMF Pair)
  (A : Forger F) (g : Bytes → Out)

/-! ## The signer's side -/
/-- The chance that a layer with no private oracle wins under the function `g`. -/
def chanceAt {S σ : Type} (new : Bool) (first : Prog (Below S) (Below.Ans S) (Unit × σ))
    (host : (x : Bytes ⊕ F.Call) → σ → Prog (Below S) (Below.Ans S) (Two (fun _ => Out) F.Reply x × σ))
    (last : Bytes × Sig → σ → Prog (Below S) (Below.Ans S) Bool) : ℝ≥0∞ :=
  mean (lawWith (redraw C g new) (first >>= fun y => A.serve host y.2 >>= fun r => last r.1 r.2) (0, fun _ => none))
    fun r => ind (r.1 = true)
theorem run_false (k : Key) : lawWith (redraw C g false) (A.serve (relaying F C) (k, F.start, [])) (0, fun _ => none) =
    (fixed (V := fun _ => Out) g (A.serve (host F C k) (F.start, []))).map fun r => ((r.1, k, r.2), r.2.2.length, fun _ => none) := by
  refine serve_eq (g := g) (redraw C g false) (relaying F C) (host F C k) (fun s => (k, s))
    (fun s => (s.2.length, fun _ => none)) ?_ A (F.start, [])
  rintro (x | c) s
  · rw [host, relaying, Ladder.lawWith_map, law_look, fixed_map, fixed_call, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
  · rw [host, relaying, Ladder.lawWith_map, fixed_map, PMF.map_comp]
    exact (congrArg _ (serve_eq _ _ _ id _ (relay_false k.pub.pk) _ s.2)).trans (PMF.map_comp ..)
theorem run_true (k : Key) : lawWith (redraw C g true) (A.serve (relaying F C) (k, F.start, [])) (0, fun _ => none) =
    (fixed (V := fun _ => Out) g (A.serve (writing F C k) (F.start, [], fun _ => none))).map
      fun r => ((r.1, k, r.2.1, r.2.2.1), r.2.2.1.length, r.2.2.2) := by
  refine serve_eq (g := g) (redraw C g true) (relaying F C) (writing F C k)
    (fun s => (k, s.1, s.2.1)) (fun s => (s.2.1.length, s.2.2)) ?_ A (F.start, [], fun _ => none)
  rintro (x | c) s
  · rw [writing, relaying, Ladder.lawWith_map, law_look, fixed_map, fixed_read, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  · rw [writing, relaying, Ladder.lawWith_map, fixed_map, PMF.map_comp]
    exact (congrArg _ (serve_eq _ _ _ Prod.fst _ (relay_true k.pub.pk) _ s.2)).trans (PMF.map_comp ..)
end Common.KeyOnly
