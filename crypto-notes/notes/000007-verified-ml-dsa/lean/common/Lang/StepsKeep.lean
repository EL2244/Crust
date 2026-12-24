import Lang.StepsTop
import Lang.CostSound
/-! Statements keep to the bounds. -/
namespace MlDsa.Lang
variable {A : Caps} {Γ : List Nat} {s : St}

theorem getD_append_if {α : Type} (l k : List α) (d : α) (a : Nat) :
    (l ++ k).getD a d = if a < l.length then l.getD a d else k.getD (a - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
theorem frame_words_le : ∀ (l : List (Array Nat)) (k : List Nat), l.length = k.length → (∀ a, (l.getD a #[]).size ≤ k.getD a 0) →
    (l.map (1 + ·.size)).sum ≤ (k.map (1 + ·)).sum
  | [], _, _, _ => Nat.zero_le _
  | _ :: _, [], h, _ => by simp at h
  | x :: l, y :: k, h, h' => by
    have := frame_words_le l k (by simpa using h) fun a => h' (a + 1)
    have : x.size ≤ y := h' 0
    simp only [List.map_cons, List.sum_cons]; omega

theorem Capped.frame (h : Head) {vs us lens ents : List Nat} {as : List (Array Nat)} (hv : vs.length = us.length)
    (hv' : ∀ x, vs.getD x 0 ≤ us.getD x 0) (hl : lens.length = as.length) (he : ents.length = as.length)
    (ha : ∀ a, (as.getD a #[]).size ≤ lens.getD a 0) (hb : ∀ a i, rd (as.getD a #[]) i ≤ ents.getD a 0) :
    Capped (h.lim lens ents) (h.start us) (h.frame vs as) ∧ (h.frame vs as).words ≤ frameWords (h.lim lens ents) (h.start us) := by
  have e : ∀ a, (h.frame vs as).arr a = (as ++ h.locals.map fun l => zeros (l.size.getD 0)).getD a #[] := fun a => by
    simp [Head.frame, St.arr, List.getD_eq_getElem?_getD]
  have k : ∀ a, ((as ++ h.locals.map fun l => zeros (l.size.getD 0)).getD a #[]).size ≤ (h.lim lens ents).lens.getD a 0 := fun a => by
    simp only [Head.lim, getD_append_if, hl]
    split
    · exact ha a
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases h.locals[a - as.length]? <;> simp
  refine ⟨⟨fun x => ?_, fun a => e a ▸ k a, fun a i => ?_⟩, ?_⟩
  · simp only [Head.frame, St.var, rd_toArray, Head.start, getD_append_if, hv]
    split
    · exact hv' x
    · exact Nat.le_refl _
  · rw [e]
    simp only [Head.lim, getD_append_if, he]
    split
    · exact hb a i
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases h.locals[a - as.length]? <;> simp [rd_of_le]
  · have := frame_words_le _ _ (by simp [Head.lim, hl]) k
    simp only [St.words, frameWords, Head.frame, Head.start, List.size_toArray, List.length_append, hv]
    omega

theorem getD_map_le {α β : Type} {f : α → β} {g : α → Nat} {m : β → Nat} {d : β} (hd : m d = 0) (h : ∀ a, m (f a) ≤ g a) (l : List α)
    (j : Nat) : m ((l.map f).getD j d) ≤ (l.map g).getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? with
  | none => exact Nat.le_of_eq hd
  | some a => exact h a

theorem Capped.callee (hs : Capped A Γ s) (h : Head) (args : List Expr) (arrs : List Slice) :
    Capped (h.lim (arrs.map (·.top A Γ)) (arrs.map fun y => A.ents.getD y.a 0)) (h.start (args.map (·.top A Γ)))
      (h.frame (args.map (·.val s)) (arrs.map (·.words s))) ∧
    (h.frame (args.map (·.val s)) (arrs.map (·.words s))).words ≤
      frameWords (h.lim (arrs.map (·.top A Γ)) (arrs.map fun y => A.ents.getD y.a 0)) (h.start (args.map (·.top A Γ))) :=
  Capped.frame h (by simp) (getD_map_le (m := id) rfl (Expr.val_le hs) args) (by simp) (by simp)
    (getD_map_le (m := Array.size) rfl (Slice.size_le hs) arrs)
    fun a i => getD_map_le (m := (rd · i)) rfl (Slice.ent_le hs · i) arrs a

/-- A property of the result, whatever the earlier events. -/
def keeping : Graded (StateM Events) where
  G _ x P := ∀ tr, P (x.run tr).1
  pure h _ := h
  bind hx hf tr := hf _ (hx tr) _
  mono h _ hP tr := hP _ (h tr)
theorem keeping_emit (e : Ev) : keeping.G 0 (keepAll e) fun _ => True := fun _ => trivial
theorem keeping_region (s : St) (x : Slice) : keeping.opt.G 0 (region keepAll s x) (· = ⟨x.a, x.off.val s, x.len.val s⟩) :=
  keeping.opt.bind0 (keeping.shown keeping_emit _ _) fun _ ho => keeping.opt.bind0 (keeping.shown keeping_emit _ _) fun _ hl =>
    keeping.opt.bind0 (keeping.check keeping_emit _) fun _ _ => keeping.opt.pure (by rw [Expr.val_eq ho, Expr.val_eq hl])
theorem keeping_mapM {α β : Type} {f : α → OptionT (StateM Events) β} {g : α → β} (h : ∀ a, keeping.opt.G 0 (f a) (· = g a)) (l : List α) :
    keeping.opt.G 0 (l.mapM f) (· = l.map g) :=
  keeping.opt.mapM h (fun l k => k = l.map g) rfl (fun l k a b e1 e2 => by simp [e1, e2]) l
theorem keeping_loop {I : St → Prop} {f : Nat → St → OptionT (StateM Events) St} {u : Nat}
    (h : ∀ k s, k ≤ u → I s → keeping.opt.G 0 (f k s) I) (n k : Nat) (s : St) (hk : ∀ j, j < k + n → k ≤ j → j ≤ u) (hs : I s) :
    keeping.opt.G 0 (loop f n k s) I := by
  induction n generalizing k s with
  | zero => exact keeping.opt.pure hs
  | succ n ih => exact keeping.opt.bind0 (h k s (hk k (by omega) (Nat.le_refl _)) hs) fun t ht => ih _ t (fun j _ _ => hk j (by omega) (by omega)) ht

theorem exec_capped (O : Oracle) (c : Stmt) : ∀ {A : Caps} {Γ : List Nat} {s : St} {z : Nat × List Nat}, steps c A Γ = some z → Capped A Γ s →
    keeping.opt.G 0 (exec (askO O) keepAll c s) (Capped A z.2) := by
  have he := keeping_emit
  induction c with
  | skip => intro _ _ _ _ hn hs; cases hn; exact keeping.opt.pure hs
  | stop => intro _ _ _ _ _ _; exact keeping.fail
  | seq a b iha ihb =>
    intro _ _ _ _ hn hs
    simp only [steps, atOnce_eq, Option.bind_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, hn⟩ := hn
    cases hn
    exact keeping.opt.bind0 (iha hx hs) fun t ht => ihb (z := y) hy ht
  | set x e =>
    intro _ _ _ _ hn hs
    exact keeping.opt.bind0 (keeping.value he _ _) fun _ hv => keeping.opt.pure (hs.bindVar hn (Expr.le_top hs hv)).2
  | reveal x e =>
    intro _ _ _ _ hn hs
    exact keeping.opt.bind0 (keeping.value he _ _) fun _ hv => keeping.opt.bind0 (keeping.lift (he _)) fun _ _ =>
      keeping.opt.pure (hs.bindVar hn (Nat.le_trans (Expr.le_top hs hv) (Nat.le_max_left ..))).2
  | put a i e =>
    intro _ _ _ _ hn hs
    simp only [steps] at hn
    split at hn <;> cases hn
    next c =>
    exact keeping.opt.bind0 (keeping.shown he _ _) fun _ _ => keeping.opt.bind0 (keeping.value he _ _) fun _ hv =>
      keeping.opt.bind0 (keeping.check he _) fun _ _ => keeping.opt.pure (hs.change (fun _ => size_wr) fun j => by
        rw [rd_wr]; split
        · exact Nat.le_trans (Expr.le_top hs hv) c
        · exact hs.ent ..)
  | ite c a b iha ihb =>
    intro _ _ _ _ hn hs
    simp only [steps, allAtOnce_eq, Option.bind_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, hn⟩ := hn
    cases hn
    refine keeping.opt.bind0 (keeping.shown he _ _) fun v hv => ?_
    split
    · exact keeping.opt.mono (ihb hy hs) (Nat.le_refl _) fun _ h => h.mono fun j => (le_joinTop _ _ j).2
    · next d => exact keeping.opt.mono (iha hx (hs.granted c (Expr.val_eq hv ▸ d))) (Nat.le_refl _) fun _ h => h.mono fun j => (le_joinTop _ _ j).1
  | «for» i lo hi b ih =>
    intro A Γ _ _ hn hs
    simp only [steps, atOnce_eq, allAtOnce_eq, Option.bind_eq_some_iff] at hn
    obtain ⟨y, hy, x, hx, hn⟩ := hn
    split at hn <;> cases hn
    next c =>
    rw [Bool.and_eq_true] at c
    exact keeping.opt.bind0 (keeping.shown he _ _) fun l _ => keeping.opt.bind0 (keeping.shown he _ _) fun h hh =>
      keeping_loop (u := hi.top A Γ) (fun k t hk ht => keeping.opt.mono (ih hx (ht.bindVar hy hk).2) (Nat.le_refl _)
        fun _ e => e.mono (underTop_le c.2)) _ _ _ (fun j _ _ => by have := Expr.le_top hs hh; omega) (hs.mono (underTop_le c.1))
  | call h body res x args arrs ih =>
    intro A Γ s _ hn hs
    simp only [steps, allAtOnce_eq, Option.bind_eq_some_iff] at hn
    obtain ⟨y, hy, hn⟩ := hn
    refine keeping.opt.bind0 (keeping_mapM (g := (·.val s)) (fun e => keeping.opt.mono (keeping.value he s e) (Nat.le_refl _)
      fun _ h => (Expr.val_eq h).symm) _) fun vs hv => keeping.opt.bind0 (keeping_mapM (keeping_region s) _) fun rs hr =>
      keeping.opt.bind0 (keeping.check he _) fun _ _ => ?_
    subst hv hr
    rw [List.map_map]
    refine keeping.opt.bind0 (ih hy (hs.callee h args arrs).1) fun t ht => keeping.opt.bind0 (keeping.value he _ _) fun v hv => keeping.opt.pure ?_
    have hb := Capped.back (t := t) 0 h.params (arrs.map fun x => ⟨x.a, x.off.val s, x.len.val s⟩) hs fun k r hr i => by
      have := ht.ent k i
      rw [List.getElem?_map, Option.map_eq_some_iff] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      have hk := (List.getElem?_eq_some_iff.1 hq).1
      simpa [Head.lim, getD_append_if, hk, List.getD_eq_getElem?_getD, List.getElem?_append_left, ← (List.getElem?_eq_some_iff.1 hq).2] using this
    cases x with
    | none => cases hn; exact hb
    | some x => exact (hb.bindVar hn (Expr.le_top ht hv)).2
  | xof d y ys =>
    intro _ _ s _ hn hs
    simp only [steps] at hn
    split at hn <;> cases hn
    next c =>
    refine keeping.opt.bind0 (keeping_mapM (keeping_region s) _) fun _ _ => keeping.opt.bind0 (keeping_region s _) fun r hr =>
      keeping.opt.bind0 (keeping.lift (he _)) fun _ _ => keeping.opt.bind0 (keeping.lift (P := fun b => ∀ i, rd b.toArray i ≤ 255) fun tr i => ?_)
        fun _ hb => keeping.opt.pure (hs.write fun i => Nat.le_trans (hb i) (hr ▸ c))
    rw [xof_askO]
    exact Nat.le_of_lt_succ (Bnd.toArray (by decide) (stream_lt O _ _ _) i)
  | reveals y z =>
    intro _ _ s _ hn hs
    simp only [steps] at hn
    split at hn <;> cases hn
    next c =>
    exact keeping.opt.bind0 (keeping_region s _) fun _ hr => keeping.opt.bind0 (keeping_region s _) fun _ hr' =>
      keeping.opt.bind0 (keeping.check he _) fun _ _ => keeping.opt.bind0 (keeping.lift (he _)) fun _ _ =>
        keeping.opt.pure (hs.write fun i => by subst hr hr'; exact Nat.le_trans (z.ent_le hs i) (Nat.le_trans (Nat.le_max_left ..) c))
  | reply y z =>
    intro _ _ s _ hn hs
    cases hn
    exact keeping.opt.bind0 (keeping_region s _) fun _ _ => keeping.opt.bind0 (keeping_region s _) fun _ _ =>
      keeping.opt.bind0 (keeping.lift (he _)) fun _ _ => keeping.opt.pure hs

end MlDsa.Lang
