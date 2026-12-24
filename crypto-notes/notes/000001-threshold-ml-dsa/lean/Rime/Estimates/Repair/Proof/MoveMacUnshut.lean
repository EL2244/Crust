import Rime.Estimates.Repair.Proof.MoveMacStep
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps]

omit M in
theorem settled_guess {g : Tab3 T} {x : Call T} {o : Over G} {gh : Ghost} {b : x.Reply × Over G} {u : Guess}
    (hu : guessOf x b.2 = some u) (d : Doomed g b.2.made u) : SettledAfter g x o gh b :=
  .inr ⟨u, by simp [Ghost.next, hu], d⟩
omit M in
theorem listed_of_input {g : Tab3 T} {m : List Made} (hr : Rec g m) {i : Input} {d : Dig} (hi : i ∈ m.map Made.input)
    (hm : macAt g i = d) : (i.1, i.2.1, i.2.2.1, i.2.2.2, d) ∈ m := by
  obtain ⟨e, he, hei⟩ := List.mem_map.1 hi
  have : e = (i.1, i.2.1, i.2.2.1, i.2.2.2, d) := by
    have hm' : e.mac = d := (hr e he).symm.trans (hei ▸ hm)
    obtain ⟨a1, a2, a3, a4, a5⟩ := e
    simp only [Made.input, Made.mac] at hei hm' ⊢
    rw [← hei, hm']
  exact this ▸ he
omit M in
theorem twinG_unshut (g : Tab3 T) {s : Over G} (hr : Rec g s.made) (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes)
    {W : Option Bytes → Prop} {Rl : Option Bytes → Option Bytes → Prop} (same : ∀ u, Rl u u)
    (doom : (k, gid, j, xorBytes b.1 (boxAt g k b.2).bytes ++ tail) ∉ s.made.map Made.input →
      macAt g (k, gid, j, xorBytes b.1 (boxAt g k b.2).bytes ++ tail) = b.2 → W none) :
    TwinG (gs g) W Rl (unshut (T := T) 5 s k gid j b tail) (unshut 6 s k gid j b tail) := by
  have l5 : unshut (T := T) 5 s k gid j b tail = side (.fresh k (.box b.2)) >>= fun y =>
      (fun mac => if mac = b.2 then some (xorBytes b.1 y.bytes ++ tail) else none) <$>
        side (.fresh k (.mac gid j (xorBytes b.1 y.bytes ++ tail))) := by
    simp only [unshut, Nat.reduceLeDiff, false_and, ↓reduceIte]
  rw [l5]
  refine .left _ (.left _ ?_)
  show TwinG _ _ _ (pure (if macAt g (k, gid, j, xorBytes b.1 (boxAt g k b.2).bytes ++ tail) = b.2 then
    some (xorBytes b.1 (boxAt g k b.2).bytes ++ tail) else none)) _
  by_cases hl : ∀ x, (k, gid, j, x, b.2) ∉ s.made
  · have l6 : unshut (T := T) 6 s k gid j b tail = pure none := by simp only [unshut, hl]; simp
    rw [l6]
    split_ifs with hm
    · refine .won (doom (fun hi => hl _ (listed_of_input hr hi hm)) hm)
    · exact .ret (same none)
  · have l6 : unshut (T := T) 6 s k gid j b tail = side (.fresh k (.box b.2)) >>= fun y =>
        pure (if (k, gid, j, xorBytes b.1 y.bytes ++ tail, b.2) ∈ s.made then some (xorBytes b.1 y.bytes ++ tail)
          else none) := by
      simp only [unshut, hl]; simp
    rw [l6]
    refine .right _ ?_
    show TwinG _ _ _ _ (pure (if (k, gid, j, xorBytes b.1 (boxAt g k b.2).bytes ++ tail, b.2) ∈ s.made then
      some (xorBytes b.1 (boxAt g k b.2).bytes ++ tail) else none))
    by_cases ht : (k, gid, j, xorBytes b.1 (boxAt g k b.2).bytes ++ tail, b.2) ∈ s.made
    · have hm : macAt g (k, gid, j, xorBytes b.1 (boxAt g k b.2).bytes ++ tail) = b.2 := hr _ ht
      rw [if_pos hm, if_pos ht]; exact .ret (same _)
    · rw [if_neg ht]
      split_ifs with hm
      · exact .won (doom (fun hi => ht (listed_of_input hr hi hm)) hm)
      · exact .ret (same none)
omit M in
theorem text_pure {α : Type} (h : Home G) (x : α) : text (T := T) h (pure x) = pure (some x) := rfl
omit M in
theorem twinG_unshut' (g : Tab3 T) {s : Over G} (hr : Rec g s.made) (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes) :
    TwinG (gs g) (fun u => u = none ∧ (k, gid, j, xorBytes b.1 (boxAt g k b.2).bytes ++ tail) ∉ s.made.map Made.input ∧
      macAt g (k, gid, j, xorBytes b.1 (boxAt g k b.2).bytes ++ tail) = b.2) Eq
      (unshut (T := T) 5 s k gid j b tail) (unshut 6 s k gid j b tail) :=
  twinG_unshut g hr k gid j b tail (fun _ => rfl) fun h1 h2 => ⟨rfl, h1, h2⟩
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem twin_reload (g : Tab3 T) (k r q b) (o : Over G) (gh : Ghost) (hg : Good g o) :
    TwinG (gs g) (SettledAfter g (.reload k r q b) o gh) (InStep g (.reload k r q b) o gh) (act 5 (.reload k r q b) o)
      (act 6 (.reload k r q b) o) := by
  unfold act; dsimp only
  simp only [checked, labour, shut, Abroad.gid, text_pure, Bool.false_eq_true, Over.join, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, false_and,
    decide_false, Bool.or_false, ↓reduceIte]
  repeat' first
    | (with_reducible apply twinG_side)
    | (with_reducible apply twinG_pure_bind; try dsimp only)
    | (with_reducible apply twinG_bind_bind)
    | (with_reducible apply twinG_ite <;> intro)
    | (with_reducible apply twinG_elim)
    | (with_reducible apply twinG_map)
    | (with_reducible apply twinG_then; intro)
    | (refine TwinG.bind (twinG_unshut' g hg.1 _ _ _ _ _) ?_ ?_)
    | (exact twinG_unshut g hg.1 _ _ _ _ _ (fun u => inStep_same hg rfl) (fun h1 h2 => settled_guess rfl ⟨h1, h2⟩))
    | (rintro _ ⟨rfl, d⟩; exact ⟨_, rfl, settled_guess rfl d⟩)
    | (rintro a b rfl)
    | (refine TwinG.both _ fun _ => .ret ?_)
    | (refine TwinG.left _ (TwinG.right _ (.ret ?_)))
    | (split)
    | (with_reducible apply twinG_pure)
    | (exact inStep_same hg rfl)
    | (exact inStep_same hg (by split <;> rfl))
    | (exact inStep_shut hg rfl rfl rfl (by simp))
    | (intro)
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem twin_other (g : Tab3 T) (h w x) (o : Over G) (gh : Ghost) (hg : Good g o) :
    TwinG (gs g) (SettledAfter g (.other h w x) o gh) (InStep g (.other h w x) o gh) (act 5 (.other h w x) o)
      (act 6 (.other h w x) o) := by
  cases w <;> cases x <;>
  (unfold act; dsimp only
   simp only [checked, labour, shut, Abroad.gid, text_pure, Bool.false_eq_true, Over.join, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, false_and,
    decide_false, Bool.or_false, ↓reduceIte])
  all_goals
    repeat' first
    | (with_reducible apply twinG_side)
    | (with_reducible apply twinG_pure_bind; try dsimp only)
    | (with_reducible apply twinG_bind_bind)
    | (with_reducible apply twinG_ite <;> intro)
    | (with_reducible apply twinG_elim)
    | (with_reducible apply twinG_map)
    | (with_reducible apply twinG_then; intro)
    | (refine TwinG.bind (twinG_unshut' g hg.1 _ _ _ _ _) ?_ ?_)
    | (exact twinG_unshut g hg.1 _ _ _ _ _ (fun u => inStep_same hg rfl) (fun h1 h2 => settled_guess rfl ⟨h1, h2⟩))
    | (rintro _ ⟨rfl, d⟩; exact ⟨_, rfl, settled_guess rfl d⟩)
    | (rintro a b rfl)
    | (refine TwinG.both _ fun _ => .ret ?_)
    | (refine TwinG.left _ (TwinG.right _ (.ret ?_)))
    | (split)
    | (with_reducible apply twinG_pure)
    | (exact inStep_same hg rfl)
    | (exact inStep_same hg (by split <;> rfl))
    | (exact inStep_shut hg rfl rfl rfl (by simp))
    | (intro)
end Rime.Estimates.Repair.Moves.MacHop
