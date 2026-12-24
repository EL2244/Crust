import RangeKeys.Proof.FewRank
import RangeKeys.Proof.Top
import RangeKeys.Proof.Counts
/-! # The guess of a rank as a layer: gains and output -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} (E : Fin G.f ↪ Party G)

/-- How `toRank` meets needs, with the order of first openings in its state. -/
def rankMeet (j : ℕ) (A : Mat) (y : Need G) (K : List (Fin G.U) × Shown G) :
    RangeKeys.Lower G (y.Ans × List (Fin G.U) × Shown G) :=
  (fun r => (r.1, ranked K.1 y, r.2)) <$> simulated E A (ranked K.1 y)[j]? y K.2
def rankLayer (j : ℕ) := around (R' := ShortLived.Move.Reply) Own.law pure
  (fun x => call (Sum.inl (ShortLived.Move.hash x : ToSigner G))) (([], fun _ => none) : List (Fin G.U) × Shown G)
  (rankMeet E j) fun _ _ f _ => pure (f.msg, f.sigs)
theorem toRank_eq (𝒜 : RangeKeys.Adversary G) (j : ℕ) : toRank E 𝒜 j = (rankLayer E j).run 𝒜 := by
  funext a
  rw [rankLayer, Reshare.around_flat, toRank]
  refine congrArg (aside _) (congrArg (Prog.bind _) (funext fun k => congrArg (fun h => Prog.serve h _ _ >>= _) ?_))
  funext x K
  rcases x with y | y <;> rfl
theorem toRank_leaves {𝒜 : RangeKeys.Adversary G} {m : ℕ} (h : ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) (j a) :
    Leaves (·.2.length ≤ m) (toRank E 𝒜 j a) :=
  RangeKeys.leaves_bind (leaves_serve (P := (·.2.length ≤ m)) (leaves_any _ fun _ => RangeKeys.leaves_bind
    (leaves_serve (leaves_serve (h _) _ _) _ _) fun _ h => by exact h) _ _) fun _ h => by exact h
theorem rank_profile (j : ℕ) : (rankLayer E j).Profile RangeKeys.Move.isHash ShortLived.Move.isHash (max · 2) := by
  refine Count.around_profile _ _ _ _ _ _
    (fun _ x _ => ⟨call (Sum.inl (ShortLived.Move.hash x : ToSigner G)), rfl, fun k => weigh_below rfl (le_max_left ..)⟩)
    fun _ e op K => ?_
  obtain ⟨f, e1, e2⟩ := Count.answerG_reads e op K.2
  refine ⟨f, ?_, e2⟩
  show (fun r => (r.1, ranked K.1 (.commit e op), r.2)) <$> answerG e op K.2 = _
  rw [e1, Functor.map_map]; rfl
theorem rankCounts : RankCounts := fun G E w hG 𝒜 n m v hA hv j => by
  refine ⟨?_, toRank_leaves E hA.2 j⟩
  have o := Count.around_own Own.law pure (fun x => call (Sum.inl (ShortLived.Move.hash x : ToSigner G)))
    (([], fun _ => none) : List (Fin G.U) × Shown G) (rankMeet E j) (fun _ _ f _ => pure (f.msg, f.sigs)) hG (fun _ => .pure _ 0) (fun _ => .call_one _)
    (fun A y (K : List (Fin G.U) × Shown G) => .map (Count.simulated_calls (E := E) A _ y K.2)) (fun _ _ _ _ => .pure _ 0) (𝒜 := 𝒜) m hA.1
  rw [toRank_eq]
  exact rulesPass _ _ _ _ _ _ _ _ _ _ _ _ (rank_profile E j) (frame_nonempty G (([], fun _ => none) : List (Fin G.U) × Shown G)) 𝒜 v _ o hv
end RangeKeys.Lists
