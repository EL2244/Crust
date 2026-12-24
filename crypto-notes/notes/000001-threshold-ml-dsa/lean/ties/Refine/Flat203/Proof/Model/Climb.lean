import Refine.Flat203.Proof.Model.Walk
/-! # The climb to a root, and the count of siblings -/
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Flat3 Refine.Flat
open Refine.Flat.Soft (Tracks)

/-! ## Parents -/

theorem parents_pair {a b : ℕ} (l : List ℕ) (h : a % 2 = 0 ∧ b = a + 1) :
    parents (a :: b :: l) = (a / 2 :: (parents l).1, (parents l).2) := by rw [parents, if_pos h]
theorem parents_alone {a b : ℕ} (l : List ℕ) (h : ¬ (a % 2 = 0 ∧ b = a + 1)) :
    parents (a :: b :: l) = (a / 2 :: (parents (b :: l)).1, (parents (b :: l)).2 + 1) := by rw [parents, if_neg h]
theorem mem_parents : ∀ (l : List ℕ), ∀ y ∈ (parents l).1, ∃ x ∈ l, y = x / 2
  | [], _, h => nomatch h
  | [a], y, h => ⟨a, by simp, by simpa [parents] using h⟩
  | a :: b :: l, y, h => by
    by_cases e : a % 2 = 0 ∧ b = a + 1
    · rw [parents_pair l e] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨a, by simp, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := mem_parents l y h
        exact ⟨x, by simp [hx], rfl⟩
    · rw [parents_alone l e] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨a, by simp, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := mem_parents (b :: l) y h
        exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩
theorem parents_count : ∀ l : List ℕ, (parents l).2 + l.length = 2 * (parents l).1.length
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    by_cases e : a % 2 = 0 ∧ b = a + 1
    · have := parents_count l
      rw [parents_pair l e]; simp only [List.length_cons]; omega
    · have := parents_count (b :: l)
      rw [parents_alone l e]; simp only [List.length_cons] at this ⊢; omega
theorem parents_le : ∀ l : List ℕ, (parents l).1.length ≤ l.length
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: l => by
    by_cases e : a % 2 = 0 ∧ b = a + 1
    · have := parents_le l
      rw [parents_pair l e]; simp only [List.length_cons]; omega
    · have := parents_le (b :: l)
      rw [parents_alone l e]; simp only [List.length_cons] at this ⊢; omega
theorem parents_rising : ∀ l : List ℕ, l.Pairwise (· < ·) → (parents l).1.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    have h1 := List.pairwise_cons.1 h
    have h2 := List.pairwise_cons.1 h1.2
    have hab := h1.1 b (by simp)
    by_cases e : a % 2 = 0 ∧ b = a + 1
    · rw [parents_pair l e]
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, parents_rising l h2.2⟩
      obtain ⟨x, hx, rfl⟩ := mem_parents l y hy
      have := h2.1 x hx
      omega
    · rw [parents_alone l e]
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, parents_rising (b :: l) h1.2⟩
      obtain ⟨x, hx, rfl⟩ := mem_parents (b :: l) y hy
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := h2.1 x hx
        omega
theorem parents_lt {l : List ℕ} {d : ℕ} (h : ∀ x ∈ l, x < 2 ^ (d + 1)) : ∀ y ∈ (parents l).1, y < 2 ^ d := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := mem_parents l y hy
  have := h x hx
  rw [pow_succ] at this
  omega
theorem rising_length {l : List ℕ} {n : ℕ} (hs : l.Pairwise (· < ·)) (h : ∀ x ∈ l, x < n) : l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup (hs.imp ne_of_lt), ← card_range n]
  exact card_le_card fun x hx => mem_range.2 (h x (List.mem_toFinset.1 hx))

/-! ## The climb as a function of the words -/

variable [F : Frame] (g : Cell Srt → Val)
theorem besideOf_append (a : ℕ × Dig) {u : List Word} (hu : u.length = F.hw) :
    ∃ x : ℕ × Dig × Dig, x.1 = a.1 / 2 ∧ ∀ w, besideOf a (u ++ w) = some (x, w) :=
  ⟨(a.1 / 2, if a.1 % 2 = 0 then (a.2, digOf u) else (digOf u, a.2)), rfl, fun w => by
    rw [besideOf, if_pos (by simp [hu]), List.take_left' hu, List.drop_left' hu]⟩
theorem pairedOf_append : ∀ (known : List (ℕ × Dig)) (u : List Word), u.length = (parents (known.map Prod.fst)).2 * F.hw →
    ∃ out : List (ℕ × Dig × Dig), out.map Prod.fst = (parents (known.map Prod.fst)).1 ∧
      ∀ w, pairedOf known (u ++ w) = some (out, w)
  | [], u, h => by
    obtain rfl : u = [] := List.length_eq_zero_iff.1 (by simpa [parents] using h)
    exact ⟨[], rfl, fun _ => rfl⟩
  | [a], u, h => by
    obtain ⟨x, hx, e⟩ := besideOf_append a (u := u) (by simpa [parents] using h)
    exact ⟨[x], by simp [parents, hx], fun w => by rw [pairedOf, e]; rfl⟩
  | a :: b :: l, u, h => by
    simp only [List.map_cons] at h ⊢
    by_cases e : a.1 % 2 = 0 ∧ b.1 = a.1 + 1
    · rw [parents_pair _ e] at h ⊢
      obtain ⟨out, h1, h2⟩ := pairedOf_append l u h
      exact ⟨(a.1 / 2, a.2, b.2) :: out, by simp [h1], fun w => by rw [pairedOf, if_pos e, h2]; rfl⟩
    · rw [parents_alone _ e] at h ⊢
      rw [Nat.succ_mul] at h
      obtain ⟨x, hx, e1⟩ := besideOf_append a (u := u.take F.hw) (by rw [List.length_take]; omega)
      obtain ⟨out, h1, h2⟩ := pairedOf_append (b :: l) (u.drop F.hw) (by rw [List.length_drop, List.map_cons]; omega)
      refine ⟨x :: out, by simpa [hx] using h1, fun w => ?_⟩
      rw [pairedOf, if_neg e, ← List.take_append_drop F.hw u, List.append_assoc, e1, Option.bind_some, h2]
      rfl
theorem pairedOf_short : ∀ (known : List (ℕ × Dig)) (w : List Word), w.length < (parents (known.map Prod.fst)).2 * F.hw →
    pairedOf known w = none
  | [], w, h => by simp [parents] at h
  | [a], w, h => by rw [pairedOf, besideOf, if_neg (by simpa [parents] using h)]; rfl
  | a :: b :: l, w, h => by
    simp only [List.map_cons] at h
    by_cases e : a.1 % 2 = 0 ∧ b.1 = a.1 + 1
    · rw [parents_pair _ e] at h
      rw [pairedOf, if_pos e, pairedOf_short l w h]; rfl
    · rw [parents_alone _ e, Nat.succ_mul] at h
      rw [pairedOf, if_neg e, besideOf]
      split
      · rw [Option.bind_some, pairedOf_short (b :: l) _ (by rw [List.length_drop, List.map_cons]; omega)]; rfl
      · rfl
theorem map_nodeOf (tree h : ℕ) (l : List (ℕ × Dig × Dig)) : (l.map (nodeOf g tree h)).map Prod.fst = l.map Prod.fst := by
  rw [List.map_map]; rfl
theorem climbOf_append (tree : ℕ) : ∀ (n h : ℕ) (known : List (ℕ × Dig)) (u : List Word),
    (∀ x ∈ known.map Prod.fst, x < 2 ^ n) → u.length = siblings n (known.map Prod.fst) * F.hw →
    ∃ top : List (ℕ × Dig), (∀ x ∈ top, x.1 = 0) ∧ ∀ w, climbOf g tree n h known (u ++ w) = some (top, w)
  | 0, _, known, u, hx, hu => by
    obtain rfl : u = [] := List.length_eq_zero_iff.1 (by simpa [siblings] using hu)
    exact ⟨known, fun x h => by simpa using hx x.1 (List.mem_map_of_mem h), fun _ => rfl⟩
  | n + 1, h, known, u, hx, hu => by
    rw [siblings, Nat.add_mul] at hu
    obtain ⟨out, h1, h2⟩ := pairedOf_append known (u.take ((parents (known.map Prod.fst)).2 * F.hw))
      (by rw [List.length_take]; omega)
    obtain ⟨top, h3, h4⟩ := climbOf_append tree n (h + 1) (out.map (nodeOf g tree h))
      (u.drop ((parents (known.map Prod.fst)).2 * F.hw)) (by rw [map_nodeOf, h1]; exact parents_lt hx)
      (by rw [map_nodeOf, h1, List.length_drop]; omega)
    refine ⟨top, h3, fun w => ?_⟩
    rw [climbOf, ← List.take_append_drop ((parents (known.map Prod.fst)).2 * F.hw) u, List.append_assoc, h2,
      Option.bind_some, h4]
theorem climbOf_short (tree : ℕ) : ∀ (n h : ℕ) (known : List (ℕ × Dig)) (w : List Word),
    w.length < siblings n (known.map Prod.fst) * F.hw → climbOf g tree n h known w = none
  | 0, _, _, _, hw => by simp [siblings] at hw
  | n + 1, h, known, w, hw => by
    rw [siblings, Nat.add_mul] at hw
    rw [climbOf]
    by_cases e : w.length < (parents (known.map Prod.fst)).2 * F.hw
    · rw [pairedOf_short known w e]; rfl
    · obtain ⟨out, h1, h2⟩ := pairedOf_append known (w.take ((parents (known.map Prod.fst)).2 * F.hw))
        (by rw [List.length_take]; omega)
      rw [← List.take_append_drop ((parents (known.map Prod.fst)).2 * F.hw) w, h2, Option.bind_some]
      exact climbOf_short tree n _ _ _ (by rw [map_nodeOf, h1, List.length_drop]; omega)

/-! ## The model's climb -/

variable {A B : Type}
/-- The outcome o leaves the transcript l, with the value and the rest of the words that o' gives. -/
def Shows (l : Link) (o : Option (A × Tx)) (o' : Option (A × List Word)) : Prop :=
  o.map (fun x => (x.1, x.2.link, x.2.rest)) = o'.map fun y => (y.1, l, y.2)
variable {g} in
theorem Shows.bind {l : Link} {a : Act A} {t : Tx} {o' : Option (A × List Word)} {k : A → Act B}
    {k' : A × List Word → Option (B × List Word)} (h : Shows l (on g a t) o')
    (hk : ∀ x t', t'.link = l → Shows l (on g (k x) t') (k' (x, t'.rest))) : Shows l (on g (a >>= k) t) (o'.bind k') := by
  rw [on_bind]
  unfold Shows at h
  rcases e : on g a t with _ | ⟨x, t'⟩ <;> rw [e] at h <;> rcases o' with _ | ⟨y, w⟩
  · rfl
  · cases h
  · cases h
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h1, rfl⟩ := h
    exact hk x t' h1
theorem shows_pure (x : A) (t : Tx) : Shows t.link (on g (pure x) t) (some (x, t.rest)) := rfl
theorem shows_hint (n : ℕ) (t : Tx) : Shows t.link (on g (Aggregate.Flat3.hint n) t)
    (if n ≤ t.rest.length then some (t.rest.take n, t.rest.drop n) else none) := by
  show Shows _ (if n ≤ t.rest.length then _ else _) _
  split <;> rfl
theorem shows_beside (a : ℕ × Dig) (t : Tx) : Shows t.link (on g (beside a) t) (besideOf a t.rest) := by
  have := (shows_hint g F.hw t).bind (B := ℕ × Dig × Dig) (k := fun w => pure (a.1 / 2,
      if a.1 % 2 = 0 then (a.2, digOf w) else (digOf w, a.2)))
    (k' := fun y => some ((a.1 / 2, if a.1 % 2 = 0 then (a.2, digOf y.1) else (digOf y.1, a.2)), y.2))
    fun x t' e => e ▸ shows_pure g _ t'
  rw [besideOf]
  split <;> rename_i h
  · rw [if_pos h] at this; exact this
  · rw [if_neg h] at this; exact this
theorem shows_paired : ∀ (l : List (ℕ × Dig)) (t : Tx), Shows t.link (on g (paired l) t) (pairedOf l t.rest)
  | [], t => shows_pure g _ t
  | [a], t => by
    rw [pairedOf, Option.map_eq_bind]
    exact (shows_beside g a t).bind fun x t' e => e ▸ shows_pure g _ t'
  | a :: b :: l, t => by
    rw [paired, pairedOf]
    split
    · rw [Option.map_eq_bind]
      exact (shows_paired l t).bind fun x t' e => e ▸ shows_pure g _ t'
    · refine (shows_beside g a t).bind fun x t' e => ?_
      rw [Option.map_eq_bind]
      exact (e ▸ shows_paired (b :: l) t').bind fun y t'' e' => e' ▸ shows_pure g _ t''
theorem shows_loop {f : A → Act B} {f' : A → List Word → Option (B × List Word)}
    {all : List A → List Word → Option (List B × List Word)} (h : ∀ x t, Shows t.link (on g (f x) t) (f' x t.rest))
    (h0 : ∀ w, all [] w = some ([], w))
    (h1 : ∀ a l w, all (a :: l) w = (f' a w).bind fun x => (all l x.2).map fun y => (x.1 :: y.1, y.2)) :
    ∀ (l : List A) (acc : List B) (t : Tx), Shows t.link (on g (List.mapM.loop f l acc) t)
      ((all l t.rest).map fun y => (acc.reverse ++ y.1, y.2))
  | [], acc, t => by rw [h0]; simpa [List.mapM.loop] using shows_pure g acc.reverse t
  | a :: l, acc, t => by
    have := (h a t).bind (k := fun b => List.mapM.loop f l (b :: acc))
      (k' := fun x => (all l x.2).map fun y => ((x.1 :: acc).reverse ++ y.1, y.2))
      fun x t' e => e ▸ shows_loop h h0 h1 l (x :: acc) t'
    rw [h1, Option.map_bind]
    simpa [List.mapM.loop, Function.comp_def, Option.map_map] using this
theorem shows_map {f : A → Act B} {f' : A → B} (h : ∀ x t, Shows t.link (on g (f x) t) (some (f' x, t.rest)))
    (l : List A) (t : Tx) : Shows t.link (on g (l.mapM f) t) (some (l.map f', t.rest)) :=
  shows_loop g (f' := fun x w => some (f' x, w)) (all := fun l w => some (l.map f', w)) h (fun _ => rfl) (fun _ _ _ => rfl) l [] t
omit F in
theorem tree_val (tree : Compile.Tree) : (Fin.ofNat _ tree.val : Compile.Tree) = tree := Fin.ofNat_val_eq_self tree
theorem shows_leaf (tree : Compile.Tree) (x) (t : Tx) :
    Shows t.link (on g (hashLeaf tree x) t) (some (leafOf g tree.val x, t.rest)) := by
  rw [leafOf, tree_val]; rfl
theorem shows_node (tree : Compile.Tree) (h x) (t : Tx) :
    Shows t.link (on g (hashNode tree h x) t) (some (nodeOf g tree.val h x, t.rest)) := by
  rw [nodeOf, tree_val]; rfl
theorem shows_heights (tree : Compile.Tree) : ∀ (n h : ℕ) (known : List (ℕ × Dig)) (t : Tx), Shows t.link
    (on g ((List.range' h n).foldlM (fun known h => paired known >>= fun p => p.mapM (hashNode tree h)) known) t)
    (climbOf g tree.val n h known t.rest)
  | 0, _, known, t => shows_pure g known t
  | n + 1, h, known, t => by
    have := ((shows_paired g known t).bind (k := fun p => p.mapM (hashNode tree h))
      (k' := fun x => some (x.1.map (nodeOf g tree.val h), x.2))
      fun x t' e => e ▸ shows_map g (shows_node g tree h) x t').bind (k' := fun x => climbOf g tree.val n (h + 1) x.1 x.2)
      fun x t' e => e ▸ shows_heights tree n (h + 1) x t'
    rw [Option.bind_assoc] at this
    exact this
omit F in
theorem rowsAt_cons (a : ℕ) (l : List ℕ) (width : ℕ) (w : List Word) :
    rowsAt (a :: l) width w = (a, w.take width) :: rowsAt l width (w.drop width) := by
  simp [rowsAt, List.range_succ_eq_map, Nat.mul_succ, Nat.add_comm]
omit F in
theorem rowsAt_fst (width : ℕ) : ∀ (l : List ℕ) (w : List Word), (rowsAt l width w).map Prod.fst = l
  | [], _ => rfl
  | a :: l, w => by rw [rowsAt_cons, List.map_cons, rowsAt_fst width l]
theorem shows_rows (width : ℕ) (xs : List ℕ) (t : Tx) :
    Shows t.link (on g (xs.mapM fun x => Aggregate.Flat3.hint width >>= fun w => pure (x, w)) t)
      (if xs.length * width ≤ t.rest.length then
        some (rowsAt xs width (t.rest.take (xs.length * width)), t.rest.drop (xs.length * width)) else none) := by
  have := shows_loop g (f := fun x : ℕ => Aggregate.Flat3.hint width >>= fun w => pure (x, w))
    (f' := fun x w => if width ≤ w.length then some ((x, w.take width), w.drop width) else none)
    (all := fun l w => if l.length * width ≤ w.length then
      some (rowsAt l width (w.take (l.length * width)), w.drop (l.length * width)) else none)
    (fun x t => by
      have := (shows_hint g width t).bind (k := fun w => pure (x, w)) (k' := fun y => some ((x, y.1), y.2))
        fun y t' e => e ▸ shows_pure g _ t'
      split <;> rename_i h
      · rw [if_pos h] at this; exact this
      · rw [if_neg h] at this; exact this)
    (fun w => by simp [rowsAt])
    (fun a l w => by
      rw [List.length_cons, Nat.succ_mul]
      by_cases h1 : width ≤ w.length
      · rw [if_pos h1, Option.bind_some]
        by_cases h2 : l.length * width + width ≤ w.length
        · rw [if_pos h2, if_pos (by rw [List.length_drop]; omega), rowsAt_cons]
          simp [List.take_take, List.drop_take, Nat.add_comm]
        · rw [if_neg h2, if_neg (by rw [List.length_drop]; omega)]; rfl
      · rw [if_neg h1, if_neg (by omega)]; rfl) xs [] t
  simpa [List.mapM] using this
theorem shows_climb (tree : Compile.Tree) (depth : ℕ) (rows) (root : Dig) (t : Tx) :
    Shows t.link (on g (climb tree depth rows root) t) ((climbOf g tree.val depth 1 (rows.map (leafOf g tree.val)) t.rest).bind
      fun y => if y.1.map Prod.snd = [root] then some ((), y.2) else none) := by
  have := (shows_map g (shows_leaf g tree) rows t).bind (k' := fun x => (climbOf g tree.val depth 1 x.1 x.2).bind
      fun y => if y.1.map Prod.snd = [root] then some ((), y.2) else none) fun x t' e =>
    (e ▸ shows_heights g tree depth 1 x t').bind (k := fun top : List (ℕ × Dig) => need (top.map Prod.snd = [root]))
      (k' := fun y => if y.1.map Prod.snd = [root] then some ((), y.2) else none) fun y t'' e' => by
      rw [on_need]
      split
      · exact e' ▸ shows_pure g () t''
      · rfl
  exact this

theorem opened_apply (tree depth width : ℕ) (xs : List ℕ) (root : Dig) (s : St) : opened g tree depth width xs root s =
    if xs.length * width + siblings depth xs * F.hw ≤ s.rest.length ∧ Opens g tree depth width xs
      (s.rest.take (xs.length * width)) ((s.rest.drop (xs.length * width)).take (siblings depth xs * F.hw)) root then
      some (rowsAt xs width (s.rest.take (xs.length * width)),
        { s with rest := (s.rest.drop (xs.length * width)).drop (siblings depth xs * F.hw) }, False) else none := by
  rw [opened, hint_bind]
  split
  · rw [hint_bind]
    split <;> rename_i h
    · rw [Flat.Soft.need_bind]
      simp only [List.length_drop] at h
      split
      · rw [if_pos ⟨by omega, ‹_›⟩]; rfl
      · rw [if_neg fun x => ‹¬ _› x.2]
    · simp only [List.length_drop] at h
      rw [if_neg fun x => by omega]
  · rw [if_neg fun x => by omega]

theorem climbs : Climbs g := by
  intro tree depth width xs root s t hx hl
  have key := (shows_rows g width xs t).bind (k := fun rows => climb tree depth rows root >>= fun _ => pure rows)
    (k' := fun x => ((climbOf g tree.val depth 1 (x.1.map (leafOf g tree.val)) x.2).bind
      fun y => if y.1.map Prod.snd = [root] then some ((), y.2) else none).bind fun z => some (x.1, z.2))
    fun x t' e => (e ▸ shows_climb g tree depth x root t').bind fun y t'' e' => e' ▸ shows_pure g x t''
  have done : ∀ {o : Option (List (ℕ × List Word) × Tx)} {o'}, Shows t.link o o' → ∀ {r}, r = o'.map (fun y =>
      (y.1, ({ s with rest := y.2 } : St), False)) → Tracks (fun s' t' => Like s' t' ∧ s'.link = s.link) Eq r o := by
    rintro (_ | ⟨x, t'⟩) (_ | ⟨y, w⟩) h _ rfl
    · exact Tracks.none
    · cases h
    · cases h
    · simp only [Shows, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨_, _, _, rfl, id, h.1.symm, ⟨hl.1.trans h.2.1.symm, h.2.2.symm⟩, rfl⟩
  refine done key ?_
  rw [opened_apply, hl.2]
  by_cases h1 : xs.length * width ≤ t.rest.length
  swap
  · rw [if_neg h1, if_neg fun x => by omega]; rfl
  rw [if_pos h1, Option.bind_some]
  have hf : ((rowsAt xs width (t.rest.take (xs.length * width))).map (leafOf g tree.val)).map Prod.fst = xs := by
    rw [List.map_map]; exact rowsAt_fst ..
  by_cases h2 : xs.length * width + siblings depth xs * F.hw ≤ t.rest.length
  swap
  · rw [if_neg fun x => h2 x.1, climbOf_short g _ _ _ _ _ (by rw [hf, List.length_drop]; omega)]; rfl
  obtain ⟨top, h3, h4⟩ := climbOf_append g tree.val depth 1 _
    ((t.rest.drop (xs.length * width)).take (siblings depth xs * F.hw)) (hf.symm ▸ hx)
    (by rw [hf, List.length_take, List.length_drop]; omega)
  have h5 := h4 []
  have h6 := h4 ((t.rest.drop (xs.length * width)).drop (siblings depth xs * F.hw))
  rw [List.append_nil] at h5
  rw [List.take_append_drop] at h6
  rw [h6, Option.bind_some, Opens, h5]
  by_cases h7 : top.map Prod.snd = [root]
  · obtain ⟨⟨i, d⟩, rfl, rfl⟩ : ∃ x, top = [x] ∧ x.2 = root := List.map_eq_singleton_iff.1 h7
    obtain rfl : i = 0 := h3 (i, d) (by simp)
    rw [if_pos ⟨h2, rfl⟩, if_pos h7]; rfl
  · rw [if_neg h7, if_neg fun x => h7 (by cases x.2; rfl)]; rfl

/-! ## The count of siblings -/

omit F in
/-- The code's bound on the siblings of up to q rows. -/
def mostSiblings (depth q : ℕ) : ℕ := 2 + ∑ h ∈ Ico 1 depth, min (2 ^ (depth - h)) q - q
omit F in
theorem siblings_nil : ∀ depth, siblings depth [] = 0
  | 0 => rfl
  | d + 1 => by rw [siblings]; exact (Nat.zero_add _).trans (siblings_nil d)
omit F in
theorem siblings_sum : ∀ (d : ℕ) (xs : List ℕ), xs.Pairwise (· < ·) → (∀ x ∈ xs, x < 2 ^ (d + 1)) →
    siblings (d + 1) xs + xs.length ≤ 2 + ∑ j ∈ Ico 1 (d + 1), min (2 ^ j) xs.length
  | 0, xs, hs, hx => by
    have := parents_count xs
    have := rising_length (parents_rising xs hs) (parents_lt hx)
    simp only [siblings]
    omega
  | d + 1, xs, hs, hx => by
    have := parents_count xs
    have := parents_le xs
    have := rising_length (parents_rising xs hs) (parents_lt hx)
    have := siblings_sum d _ (parents_rising xs hs) (parents_lt hx)
    have : ∑ j ∈ Ico 1 (d + 1), min (2 ^ j) (parents xs).1.length ≤ ∑ j ∈ Ico 1 (d + 1), min (2 ^ j) xs.length :=
      sum_le_sum fun _ _ => by omega
    rw [siblings, sum_Ico_succ_top (by omega)]
    omega
omit F in
theorem siblings_le {depth q : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· < ·)) (hx : ∀ x ∈ xs, x < 2 ^ depth)
    (hl : xs.length ≤ q) (hq : 2 * q ≤ 2 ^ depth) : siblings depth xs ≤ mostSiblings depth q := by
  rcases xs with _ | ⟨a, xs⟩
  · rw [siblings_nil]; exact Nat.zero_le _
  rcases depth with _ | d
  · exact Nat.zero_le _
  have h := siblings_sum d _ hs hx
  have e : ∑ h ∈ Ico 1 (d + 1), min (2 ^ (d + 1 - h)) q = ∑ j ∈ Ico 1 (d + 1), min (2 ^ j) q := by
    have := sum_Ico_reflect (fun j => min (2 ^ j) q) 1 (m := d + 1) (n := d + 1) (by omega)
    simpa using this
  rw [mostSiblings, e]
  generalize (a :: xs).length = k at h hl
  rcases d with _ | d
  · have : 1 ≤ (a :: xs).length := by simp
    have := parents_count (a :: xs)
    have := rising_length (parents_rising _ hs) (parents_lt hx)
    simp only [siblings] at h ⊢
    omega
  · have : ∑ j ∈ Ico 1 (d + 1), min (2 ^ j) k ≤ ∑ j ∈ Ico 1 (d + 1), min (2 ^ j) q := sum_le_sum fun _ _ => by omega
    rw [sum_Ico_succ_top (by omega)] at h ⊢
    rw [pow_succ] at hq
    omega

end Refine.Flat203
