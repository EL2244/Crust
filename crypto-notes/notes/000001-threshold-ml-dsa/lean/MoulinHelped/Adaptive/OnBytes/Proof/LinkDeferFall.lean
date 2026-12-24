import MoulinHelped.Adaptive.OnBytes.Proof.LinkDeferStep
/-! # The fall at level 6 and in the shut game: the same draws, and new starts of streams alone -/
open Common Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Defer
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss MoulinMajority.Linking.Guess
open scoped ENNReal
variable {G : Setup} {α β ι : Type} {t : HiddenStore G}

/-- Two programs with the same draws and no call, whose results are related. -/
inductive Twins (R : α → β → Prop) : Sh α → Sh β → Prop
  | ret {a b} : R a b → Twins R (.ret a) (.ret b)
  | draw {γ : Type} (q : PMF γ) {k k'} : (∀ c, Twins R (k c) (k' c)) → Twins R (.draw q k) (.draw q k')
theorem Twins.bind {γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop} {p p'} (h : Twins R p p') {f : α → Sh γ} {f' : β → Sh δ}
    (k : ∀ a b, R a b → Twins R' (f a) (f' b)) : Twins R' (p >>= f) (p' >>= f') := by
  induction h with
  | ret r => exact k _ _ r
  | draw q _ ih => exact .draw q ih
theorem Twins.fresh {R : α → β → Prop} {f : Bytes → α} {f' : Bytes → β} (n : ℕ) (h : ∀ x, R (f x) (f' x)) :
    Twins R (f <$> fresh n) (f' <$> fresh n) := .draw _ fun _ => .ret (h _)
theorem Twins.fold {R : α → β → Prop} {f : α → ι → Sh α} {f' : β → ι → Sh β} (h : ∀ a b i, R a b → Twins R (f a i) (f' b i)) :
    ∀ (l : List ι) a b, R a b → Twins R (l.foldlM f a) (l.foldlM f' b)
  | [], _, _, r => .ret r
  | i :: l, a, b, r => by rw [List.foldlM_cons, List.foldlM_cons]; exact (h a b i r).bind (fold h l)
theorem step_twins (hd : Heads t) {ε} {p p' : Sh (α × HiddenStore G)} (h : Twins (fun a b => a = (b.1, clear b.2) ∧ Follows t b.2) p p') :
    Step t ε (cells p) p' := fun T T' W W' d a ih => by
  induction h with
  | ret r => obtain ⟨rfl, r⟩ := r; exact (ih _ _ T T' (r.tied hd a)).trans (add_le_add le_rfl le_self_add)
  | draw q _ go =>
    refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
    rw [← avg_plus]; exact avg_le_avg fun b _ => go b
theorem add_top {s : HiddenStore G} {l : List (Place × Stated × ℕ)} (n : ∀ y ∈ l, Top y.1 ∧ ∃ b j, y.2 = (.head b, j)) :
    (s.fixed ++ l).filter (fun y => decide (Top y.1)) = (clear s).fixed ++ l ∧ Follows s { s with fixed := s.fixed ++ l } := by
  have a : l.filter (fun y => decide (Top y.1)) = l := List.filter_eq_self.2 fun y m => by simpa using (n y m).1
  have b : l.filter (fun y => decide (Bottom y.1)) = [] := List.filter_eq_nil_iff.2 fun y m c => of_decide_eq_true c (n y m).1
  refine ⟨by simp only [clear, List.filter_append, a], by simp only [low, List.filter_append, b, List.append_nil], fun _ => id, fun h x e p c => ?_⟩
  rw [show ({ s with fixed := s.fixed ++ l } : HiddenStore G).fixed = s.fixed ++ l from rfl, List.lookup_append] at c
  cases u : s.fixed.lookup x with
  | some e' => rw [u] at c; cases c; exact h x _ p u
  | none =>
    rw [u] at c
    obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 c
    exact (n (x, e) (by simp)).2
abbrev Near' (t : HiddenStore G) (a b : HiddenStore G) : Prop := a = clear b ∧ Follows t b
theorem near_top {a s : HiddenStore G} (r : Follows t s) {l : List (Place × Stated × ℕ)} (n : ∀ y ∈ l, Top y.1 ∧ ∃ b j, y.2 = (.head b, j))
    (e : a = { clear s with fixed := (clear s).fixed ++ l }) : Near' t a { s with fixed := s.fixed ++ l } :=
  ⟨by rw [e, ← (add_top n).1]; rfl, r.trans (add_top n).2⟩
theorem fall_twins (h : Party G) : Twins (fun a b => a = (b.1, clear b.2) ∧ Follows t b.2) ((clear t).fall h [] []) (t.fall h [] []) := by
  unfold HiddenStore.fall
  refine Twins.bind (R := Near' t) (Twins.fold (fun a b e r => ?_) _ _ _ ?_) fun a b r => Twins.bind (R := Near' t)
    (Twins.fold (fun a b c r => ?_) _ _ _ r) fun a b r => Twins.bind (R := Near' t) (Twins.fold (fun a b x r => ?_) _ _ _ ?_) fun a b r => ?_
  · obtain ⟨rfl, r⟩ := r
    by_cases c : e.1.1 ∈ b.shownPairs.map (·.1)
    · rw [if_pos c, if_pos (show e.1.1 ∈ (clear b).shownPairs.map (·.1) from c)]; exact .ret ⟨rfl, r⟩
    · rw [if_neg c, if_neg (show e.1.1 ∉ (clear b).shownPairs.map (·.1) from c)]
      refine .fresh _ fun x => near_top (s := { b with shownPairs := b.shownPairs ++ [(e.1.1, x)] })
        (r.trans (.same rfl (fun _ m => m) (List.subset_append_left _ _))) (fun y m => ?_) rfl
      rw [List.mem_singleton.1 m]; exact ⟨.inl rfl, _, _, rfl⟩
  · exact near_top (s := { t with down := t.down ++ [h], shownKems := t.shownKems ++ t.falling h, pos := 2 ^ 25 }) (l := [])
      (.same rfl (fun _ m => m) fun _ m => m) nofun rfl
  · obtain ⟨rfl, r⟩ := r
    unfold HiddenStore.name
    by_cases u : c ∈ b.disclosed.map (·.1)
    · rw [if_pos u, if_pos (show c ∈ (clear b).disclosed.map (·.1) from u)]; exact .ret ⟨rfl, r⟩
    · rw [if_neg u, if_neg (show c ∉ (clear b).disclosed.map (·.1) from u)]
      exact .fresh _ fun x => ⟨rfl, r.trans (.same rfl (List.subset_append_left _ _) fun _ m => m)⟩
  · obtain ⟨rfl, r⟩ := r
    refine .fresh _ fun c => near_top (s := { b.showSource x.2 x.1 c [] with fixed := b.fixed })
      (r.trans (.same rfl (fun _ m => m) fun _ m => m)) (fun y m => ?_) rfl
    rw [List.mem_singleton.1 m]; exact ⟨.inr (.inl rfl), _, _, rfl⟩
  · obtain ⟨rfl, r⟩ := r
    refine near_top r (fun y m => ?_) rfl
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; exact ⟨.inr (.inr ⟨rfl, rfl⟩), _, _, rfl⟩
  · obtain ⟨rfl, r⟩ := r; exact .ret ⟨rfl, r⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Defer
