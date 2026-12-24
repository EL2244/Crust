import MoulinMajority.Sealed.Witness
import Common.Hops.Proof.Eval
/-! # The controls on a false sum and on a message that stays shut -/
noncomputable section
namespace MoulinMajority.Sealed
open Classical Finset Function Common Common.Threshold Common.Hop
variable {G : Setup} {α β : Type} {o : (z : Oracle G) → Oracle.Ans G z}

theorem fixed_mapM {Z : Type} {W : Z → Type} (g : (z : Z) → W z) (f : α → Prog Z W β) (v : α → β) (h : ∀ a, fixed g (f a) = .pure (v a)) :
    ∀ l : List α, fixed g (l.mapM f) = .pure (l.map v)
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, fixed_bind, h, PMF.pure_bind, fixed_bind, fixed_mapM g f v h l, PMF.pure_bind]; rfl
theorem fixed_at (x : Point G) : fixed o (at' x) = .pure (o (.inr x)) := rfl
theorem fixed_marks (f : α → Dig) (l : Label) (a b : α → Party G) (v : Dig) (x : List α) :
    fixed o (x.mapM fun j => at' (.keyed (f j) (.mark l (a j) (b j) v))) = .pure (x.map fun j => o (.inr (.keyed (f j) (.mark l (a j) (b j) v)))) :=
  fixed_mapM o _ _ (fun j => fixed_at (.keyed (f j) (.mark l (a j) (b j) v))) x
theorem fixed_close (i keys hedge l v s) (last : Bool) (m : Bytes) : fixed o ((Want.close l v s last m).real i keys hedge) =
    let due := (others s i).map fun j => o (.inr (.keyed (keys j) (.mark l j i v)))
    .pure ((others s i).map fun j => o (.inr (.keyed (keys j) (.mark l i j v))),
      if last then ((others s i).zip due).map fun x => o (.inr (.markHash v x.1 i x.2)) else [],
      under (o (.inr (.cover l (total due) v i))) (List.replicate 48 0 ++ m)) := by
  rw [Want.real, fixed_bind, fixed_marks keys l (fun _ => i) (fun j => j), PMF.pure_bind, fixed_bind, fixed_marks keys l (fun j => j) (fun _ => i),
    PMF.pure_bind]
  cases last
  · rfl
  · simp only [if_true]
    rw [fixed_bind, fixed_mapM o _ (fun x : Party G × Mark => o (.inr (.markHash v x.1 i x.2))) (fun x => fixed_at (.markHash v x.1 i x.2)), PMF.pure_bind]; rfl
theorem xor_twice (a b : Fin 256) : a ^^^ (a ^^^ b) = b := by
  revert a b; decide +kernel
theorem staysShut : StaysShut := by
  intro G o i keys hedge l v s last m m' len fits z
  let p := List.replicate 48 0 ++ m; let p' := List.replicate 48 0 ++ m'
  refine ⟨fun k => p'.getD k 0 ^^^ (p.getD k 0 ^^^ o z k), ?_⟩
  rw [fixed_close, fixed_close]
  generalize hy : (fun k : Fin (2 ^ 25) => p'.getD k 0 ^^^ (p.getD k 0 ^^^ o z k) : Oracle.Ans G z) = y
  have off (k u) : update o z y (.inr (.keyed k u)) = o (.inr (.keyed k u)) := update_of_ne (fun e => by cases Sum.inr.inj e) ..
  have off' (a b c d) : update o z y (.inr (.markHash a b c d)) = o (.inr (.markHash a b c d)) := update_of_ne (fun e => by cases Sum.inr.inj e) ..
  have due : ((others s i).map fun j => update o z y (.inr (.keyed (keys j) (.mark l j i v)))) =
      (others s i).map fun j => o (.inr (.keyed (keys j) (.mark l j i v))) := List.map_congr_left fun j _ => off ..
  have give : ((others s i).map fun j => update o z y (.inr (.keyed (keys j) (.mark l i j v)))) =
      (others s i).map fun j => o (.inr (.keyed (keys j) (.mark l i j v))) := List.map_congr_left fun j _ => off ..
  have hash (x : List (Party G × Mark)) : (x.map fun x => update o z y (.inr (.markHash v x.1 i x.2))) =
      x.map fun x => o (.inr (.markHash v x.1 i x.2)) := List.map_congr_left fun j _ => off' ..
  dsimp only
  rw [due, give, hash]
  refine congrArg (fun b => PMF.pure (_, _, b)) ?_
  refine Eq.trans ?_ (congrArg (under · _) (update_self z y o).symm)
  subst hy
  show under (o z) p = under _ p'
  have e : p.length = p'.length := by simp only [p, p', List.length_append, len]
  have le : p.length ≤ 2 ^ 25 := by rw [List.length_append, List.length_replicate]; exact fits
  refine List.ext_getElem (by simp only [under, List.length_mapIdx]; exact e) fun k h h' => ?_
  simp only [under, List.length_mapIdx] at h h'
  have lt : k < 2 ^ 25 := lt_of_lt_of_le h le
  simp only [under, List.getElem_mapIdx, Moulin.Engine.nth, dif_pos lt]
  rw [List.getD_eq_getElem _ _ h', List.getD_eq_getElem _ _ h, xor_twice]
theorem needsSum : NeedsSum := by
  intro G V D o a i keys hedge l r handed tags sum list deep ne
  have h (x) : fixed o ((want (.hash x)).via (Want.real i keys hedge)) = .pure (o (.inr (.hash x))) := rfl
  have d (w) : fixed o ((a.drop w).via (Want.real i keys hedge)) = .pure (some (w, { a with live := false })) := rfl
  have u : fixed o ((sum.elim (pure false) fun y => want (.due a.th (taggers a.t a.depth) y) : Steps G Bool).via (Want.real i keys hedge)) = .pure false := by
    cases sum with
    | none => rfl
    | some y =>
      show fixed o ((Want.due a.th _ y).real i keys hedge >>= _) = _
      rw [fixed_bind, Want.real, fixed_map, fixed_marks keys .view (fun j => j) (fun _ => i), PMF.pure_map, PMF.pure_bind, decide_eq_false fun e => ne (congrArg some e)]
      rfl
  rw [Proc.reply, Common.via_bind, fixed_bind, h, PMF.pure_bind]
  split_ifs
  · exact d _
  · rw [Common.via_bind, fixed_bind, u, PMF.pure_bind]
    beta_reduce
    rw [if_pos (Or.inl Bool.false_ne_true)]; exact d _
end MoulinMajority.Sealed
