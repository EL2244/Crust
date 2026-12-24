import MoulinMajority.Sealed.OnBytes.Witness
import Common.Hops.Proof.Eval
/-! # A false sum stops a process -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type}

theorem fixed_through {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} (r : (z : Z) → Prog Z' W' (W z)) (g : (z : Z') → W' z) (h : ∀ z, NoDraw (r z))
    (p : Prog Z W α) : fixed g (p.via r) = fixed (fun z => Hop.eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [fixed_eval g (h z), PMF.pure_bind]; exact ih _)
theorem calm_mapM {Z : Type} {W : Z → Type} {f : α → Prog Z W β} (h : ∀ a, NoDraw (f a)) (l : List α) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact noDraw_bind (h a) fun _ => noDraw_bind ih fun _ => trivial
theorem still_oracle (N : Setting G V) (z : Oracle G) : NoDraw (N.oracle z) := by
  have one (x : Point G) : NoDraw ((N.input x).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f) := by
    cases N.input x <;> exact fun _ => trivial
  rcases z with z | x
  · exact fun _ => trivial
  cases x
  case streams rk a b =>
    have s (u h) : NoDraw ((streamIn rk a b u h).elim (pure none) fun f =>
        (fun y => some fun n => Stream.draw (fun k => bytesOf f y k) (modulus h) n) <$> fn f : Octets G (Option Drawn)) := by
      cases streamIn rk a b u h
      exacts [trivial, fun _ => trivial]
    show NoDraw (if _ then _ else _)
    split
    · exact noDraw_bind (p := spare _) (fun _ => trivial) fun _ =>
        noDraw_bind (calm_mapM (fun u => noDraw_bind (noDraw_map _ (s u false)) fun _ => noDraw_map _ (s u true)) _) fun _ => trivial
    · exact fun _ => trivial
  case dither =>
    show NoDraw (if _ then _ else _)
    split
    · exact noDraw_each fun _ _ => trivial
    · exact fun _ => trivial
  all_goals exact one _
theorem fixed_mapM' {Z : Type} {W : Z → Type} (g : (z : Z) → W z) (f : α → Prog Z W β) (v : α → β) (h : ∀ a, fixed g (f a) = .pure (v a)) :
    ∀ l : List α, fixed g (l.mapM f) = .pure (l.map v)
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, fixed_bind, h, PMF.pure_bind, fixed_bind, fixed_mapM' g f v h l, PMF.pure_bind]; rfl
theorem reply_drops (D : Form G V) (o : (z : Oracle G) → Oracle.Ans G z) (a : Proc G) (i keys hedge l r handed tags y list own) (deep : a.depth ≠ 1)
    (ne : y ≠ total ((others (taggers a.t a.depth) i).map fun j => o (.inr (.keyed (keys j) (.mark .view j i a.th))))) :
    fixed o ((a.reply i D l r handed tags (some y) list own).via (Want.real i keys hedge)) = .pure (some (.nothing, { a with live := false })) := by
  have h (x) : fixed o ((want (.hash x)).via (Want.real i keys hedge)) = .pure (o (.inr (.hash x.raw))) := rfl
  have d (w) : fixed o ((a.drop w).via (Want.real i keys hedge)) = .pure (some (w, { a with live := false })) := rfl
  have u : fixed o (((some y).elim (pure false) fun y => want (.due a.th (taggers a.t a.depth) y) : Steps G Bool).via (Want.real i keys hedge)) = .pure false := by
    show fixed o ((Want.due a.th _ y).real i keys hedge >>= _) = _
    rw [fixed_bind, Want.real, fixed_map, fixed_mapM' o _ (fun j => o (.inr (.keyed (keys j) (.mark .view j i a.th)))) fun _ => rfl, PMF.pure_map, PMF.pure_bind,
      decide_eq_false ne]
    rfl
  rw [Proc.reply, Hop.via_bind, fixed_bind, h, PMF.pure_bind]
  split_ifs
  · exact d _
  · rw [Hop.via_bind, fixed_bind, u, PMF.pure_bind]
    beta_reduce
    rw [if_pos (Or.inl Bool.false_ne_true)]; exact d _
theorem needsSum : NeedsSum := by
  intro G V N o a i keys hedge l armed y s lv wt rd dp hi hs ne
  rw [fixed_through _ _ (still_oracle N)]
  generalize e : (fun z => Hop.eval o (N.oracle z)) = o'
  have tag (j) (m : j ∈ others s i) : o' (.inr (.keyed (keys j) (.mark .view j i a.th))) =
      fun k : Fin 48 => (o (.inr (.inl (prfIn (keys j) "view tag" [num j, num i, List.ofFn a.th]))) : Stream) ⟨k, k.2.trans (by norm_num)⟩ := by
    have mj : j ∈ G.members N.home := hs (mem_of_mem_erase ((mem_sort _).1 m))
    have : N.input (.keyed (keys j) (.mark .view j i a.th)) = some (prfIn (keys j) "view tag" [num j, num i, List.ofFn a.th]) :=
      if_pos ⟨by simp [mj, hi], by simp, by simp⟩
    subst e
    show Hop.eval o ((N.input _).elim _ _) = _
    rw [this]
    funext k
    exact dif_pos (k.2.trans (by norm_num))
  rw [← List.map_congr_left tag] at ne
  have drop : fixed o' ((a.take i N.form l armed .drop).via (Want.real i keys hedge)) = .pure (some (.nothing, { a with live := false })) := by
    rw [Proc.take, if_neg (not_not.2 lv), if_pos (.inr wt)]; rfl
  have m48 : (if a.depth ≤ 1 then 0 else 48) = 48 := if_neg (by omega)
  have go (u : Stream) (c : Bytes × Bytes) (list own) : fixed o' ((a.take i N.form l armed
      (match N.form.wire.common a.t a.depth a.rid u c.1, N.form.wire.own a.t a.depth i (lastEntry i a.memory) c.2 with
        | some r, some x => .reply r x.1 x.2 (some (block 48 ((y.drop (y.length - 64 * #s - 48)).take 48) 0)) list own
        | _, _ => .drop)).via (Want.real i keys hedge)) = .pure (some (.nothing, { a with live := false })) := by
    split
    · rw [Proc.take, if_neg (not_not.2 lv), if_pos wt]
      refine reply_drops _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) fun c => ne (Eq.trans (funext fun k => ?_) c)
      simp only [block, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 48 * 0 + k.val < 48 by omega)]
    · exact drop
  simp only [Proc.reads, if_neg rd, m48, length_sort]
  split
  · exact drop
  rw [if_neg (by omega)]
  split
  · exact go _ _ _ _
  · exact go _ _ _ _
end MoulinMajority.Sealed.OnBytes
