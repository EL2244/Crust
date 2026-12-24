import Lang.StepsSound
import Lang.StepsErasedDef
/-! The erased run keeps to the static bound on work as well. -/
namespace MlDsa.Lang
universe u

theorem rd_words {l : List Nat} {n : Nat} (h : ∀ x ∈ l, x ≤ n) (i : Nat) : rd l.toArray i ≤ n :=
  Nat.le_of_lt_succ (Bnd.toArray (Nat.succ_pos _) (fun x hx => Nat.lt_succ_of_le (h x hx)) i)

section
variable {m : Type → Type u} [Monad m] (M : Graded m) {ask : XQ → m Chunk} {leak : Leak → m Unit} {mark : Nat → m (List Nat)}
  {tick : Nat → m Unit} {halt : m St}

theorem Graded.mapT {α β : Type} {f : α → m β} {g : α → β} (h : ∀ a, M.G 0 (f a) (· = g a)) (l : List α) :
    M.G 0 (l.mapM f) (· = l.map g) := M.mapM h (fun l k => k = l.map g) rfl (fun l k a b e1 e2 => by simp [e1, e2]) l
theorem Graded.xofT (ha : ∀ q, M.G 0 (ask q) fun _ => True) (d : Dom) (x : Bytes) (n : Nat) :
    M.G 0 (MlDsa.xof ask d x n) fun b => ∀ i, rd b.toArray i ≤ 255 :=
  M.bind0 (M.mapM0 (P := fun _ _ => True) (fun _ => ha _) _) fun _ _ => M.pure (rd_words fun b hb => by
    obtain ⟨y, _, hj⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hb)
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hj
    exact Nat.le_of_lt_succ (y i).isLt)
theorem Graded.valueT (hl : ∀ e, M.G 0 (leak e) fun _ => True) (s : St) (e : Expr) : M.G 0 (valueT leak s e) (· = e.val s) :=
  M.bind0 (hl _) fun _ _ => M.pure rfl
theorem Graded.shownT (hl : ∀ e, M.G 0 (leak e) fun _ => True) (s : St) (e : Expr) : M.G 0 (shownT leak s e) (· = e.val s) :=
  M.bind0 (M.valueT hl s e) fun _ h => M.bind0 (hl _) fun _ _ => M.pure h
theorem Graded.regionT (hl : ∀ e, M.G 0 (leak e) fun _ => True) (s : St) (x : Slice) :
    M.G 0 (regionT leak s x) (· = ⟨x.a, x.off.val s, x.len.val s⟩) :=
  M.bind0 (M.shownT hl _ _) fun _ ho => M.bind0 (M.shownT hl _ _) fun _ hn => M.pure (by rw [ho, hn])
theorem Graded.tickT (ht : ∀ n, M.G n (tick n) fun _ => True) {α : Type} {n k j : Nat} {x : Unit → m α} {P : α → Prop}
    (h : M.G k (x ()) P) (hj : n + k ≤ j) : M.G j (tick n >>= x) P := M.mono (M.bind (ht n) fun _ _ => h) hj fun _ h => h
theorem Graded.loopT (ht : ∀ n, M.G n (tick n) fun _ => True) {I : St → Prop} {f : Nat → St → m St} {u c : Nat}
    (h : ∀ k s, k ≤ u → I s → M.G c (f k s) I) (n k : Nat) (s : St) (hk : ∀ j, j < k + n → k ≤ j → j ≤ u) (hs : I s) :
    M.G (n * (1 + c)) (loopT tick f n k s) I := by
  induction n generalizing k s with
  | zero => exact M.mono (M.pure hs) (Nat.zero_le _) fun _ h => h
  | succ n ih =>
    exact M.tickT ht (M.bind (h k s (hk k (by omega) (Nat.le_refl _)) hs) fun t h' => ih _ t (fun j _ _ => hk j (by omega) (by omega)) h')
      (by rw [Nat.succ_mul]; omega)

theorem Graded.timed (ha : ∀ q, M.G 0 (ask q) fun _ => True) (hl : ∀ e, M.G 0 (leak e) fun _ => True)
    (hm : ∀ n, M.G 0 (mark n) fun l => ∀ x ∈ l, x ≤ n) (ht : ∀ n, M.G n (tick n) fun _ => True) (hh : ∀ P, M.G 0 halt P) (c : Stmt) :
    ∀ {g : Head} {A : Caps} {Γ : List Nat} {s : St} {z : Nat × List Nat}, steps c A Γ = some z → Capped A Γ s →
      A.caps = g.vars.map (·.w.lim - 1) → A.decl = (g.params ++ g.locals).map (·.w.lim - 1) →
      M.G z.1 (timed ask leak mark tick halt g c s) (Capped A z.2) := by
  induction c with
  | skip => intro _ _ _ _ _ hn hs _ _; cases hn; exact M.tickT ht (M.pure hs) (Nat.le_refl _)
  | stop => intro _ _ _ _ _ hn _ _ _; cases hn; exact M.tickT ht (hh _) (Nat.le_refl _)
  | seq a b iha ihb =>
    intro _ _ _ _ _ hn hs h1 h2
    simp only [steps, atOnce_eq, Option.bind_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, hn⟩ := hn
    cases hn
    exact M.bind (iha hx hs h1 h2) fun t h' => ihb (z := y) hy h' h1 h2
  | set x e =>
    intro _ _ _ _ _ hn hs _ _
    have := hs.bindVar hn (e.val_le hs)
    exact M.tickT ht (M.bind0 (M.valueT hl _ _) fun _ hv => M.pure (hv ▸ this.2)) (Nat.le_of_eq this.1.symm)
  | reveal x e =>
    intro _ _ _ _ _ hn hs h1 _
    refine M.tickT ht (M.bind0 (M.valueT hl _ _) fun _ _ => M.bind0 (hm _) fun l h' => M.pure (hs.bindVar hn ?_).2)
      (Nat.le_of_eq (hs.bindVar hn (Nat.le_refl _)).1.symm)
    refine Nat.le_trans ?_ (Nat.le_max_right ..)
    cases l with
    | nil => exact Nat.zero_le _
    | cons a l => exact h1 ▸ h' a (List.mem_cons_self ..)
  | put a i e =>
    intro _ _ _ _ _ hn hs _ _
    simp only [steps] at hn
    split at hn <;> cases hn
    next c =>
    exact M.tickT ht (M.bind0 (M.shownT hl _ _) fun _ _ => M.bind0 (M.valueT hl _ _) fun _ hv =>
      M.pure (hs.change (fun _ => size_wr) fun j => by
        rw [rd_wr]; split
        · exact hv ▸ Nat.le_trans (e.val_le hs) c
        · exact hs.ent ..)) (Nat.le_refl _)
  | ite c a b iha ihb =>
    intro _ _ _ _ _ hn hs h1 h2
    simp only [steps, allAtOnce_eq, Option.bind_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, hn⟩ := hn
    cases hn
    refine M.tickT ht (M.bind0 (b := max x.1 y.1) (M.shownT hl _ _) fun v hv => ?_) (Nat.le_refl _)
    split
    · exact M.mono (ihb hy hs h1 h2) (Nat.le_max_right ..) fun _ h => h.mono fun j => (le_joinTop _ _ j).2
    · next d => exact M.mono (iha hx (hs.granted c (hv ▸ d)) h1 h2) (Nat.le_max_left ..) fun _ h => h.mono fun j => (le_joinTop _ _ j).1
  | «for» i lo hi b ih =>
    intro _ A Γ _ _ hn hs h1 h2
    simp only [steps, atOnce_eq, allAtOnce_eq, Option.bind_eq_some_iff] at hn
    obtain ⟨y, hy, x, hx, hn⟩ := hn
    split at hn <;> cases hn
    next c =>
    rw [Bool.and_eq_true] at c
    refine M.tickT ht (M.bind0 (M.shownT hl _ _) fun l e1 => M.bind0 (M.shownT hl _ _) fun h e2 => M.mono
      (M.loopT ht (u := hi.top A Γ) (fun k t hk h' => M.mono (ih hx (h'.bindVar hy hk).2 h1 h2) (Nat.le_refl _)
        fun _ e => e.mono (underTop_le c.2)) _ _ _ (fun j _ _ => by have := hi.val_le hs; omega) (hs.mono (underTop_le c.1)))
      (Nat.mul_le_mul_right _ ?_) fun _ h => h) (Nat.le_refl _)
    exact e1 ▸ e2 ▸ le_gap hs lo hi
  | call h body res x args arrs ih =>
    intro _ A Γ s z hn hs _ _
    simp only [steps, allAtOnce_eq, Option.bind_eq_some_iff] at hn
    obtain ⟨y, hy, hn⟩ := hn
    refine M.bind0 (M.mapT (M.valueT hl s) _) fun vs hv => M.bind0 (M.mapT (M.regionT hl s) _) fun rs hr => ?_
    subst hv hr
    rw [List.map_map]
    have h1 := hs.callee h args arrs
    have h3 : (arrs.map (·.work s)).sum ≤ (arrs.map (·.steps A Γ)).sum := sum_map_mono (Slice.work_le hs) arrs
    refine M.tickT ht (M.bind (b := 0) (ih hy h1.1 rfl rfl) fun t h' => M.bind0 (M.valueT hl _ _) fun v hv => M.pure ?_) ?_
    · have hb := Capped.back (t := t) 0 h.params (arrs.map fun x => ⟨x.a, x.off.val s, x.len.val s⟩) hs fun k r hr i => by
        have := h'.ent k i
        rw [List.getElem?_map, Option.map_eq_some_iff] at hr
        obtain ⟨q, hq, rfl⟩ := hr
        have hk := (List.getElem?_eq_some_iff.1 hq).1
        simpa [Head.lim, getD_append_if, hk, List.getD_eq_getElem?_getD, List.getElem?_append_left,
          ← (List.getElem?_eq_some_iff.1 hq).2] using this
      cases x with
      | none => cases hn; exact hb
      | some x => exact (hb.bindVar hn (hv ▸ res.val_le h')).2
    · refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h3 _) h1.2) _) ?_
      cases x with
      | none => cases hn; exact Nat.le_refl _
      | some x => exact Nat.le_of_eq (hs.bindVar hn (Nat.le_refl _)).1.symm
  | xof d y ys =>
    intro _ A Γ s _ hn hs _ _
    simp only [steps] at hn
    split at hn <;> cases hn
    next c =>
    refine M.bind0 (M.mapT (M.regionT hl s) _) fun _ _ => M.bind0 (M.regionT hl s _) fun r hr => ?_
    subst hr
    refine M.tickT ht (M.bind0 (hl _) fun _ _ => M.bind0 (M.xofT ha _ _ _) fun _ hb => M.pure (hs.write fun i => Nat.le_trans (hb i) c))
      (Nat.mul_le_mul (Nat.add_le_add_left (Nat.div_le_div_right ?_) _) (Nat.add_le_add_left (sum_map_mono (Slice.work_le hs) ys) _))
    have := y.len.val_le hs
    have := hs.len y.a
    simp only [Slice.steps, Slice.top]; omega
  | reveals y z =>
    intro _ _ _ s _ hn hs _ h2
    simp only [steps] at hn
    split at hn <;> cases hn
    next c =>
    have := y.work_le hs; have := z.work_le hs
    exact M.tickT ht (M.bind0 (M.regionT hl s _) fun _ hr => M.bind0 (M.regionT hl s _) fun _ _ => M.bind0 (hm _) fun _ h' =>
      M.pure (hs.write fun i => by subst hr; exact Nat.le_trans (rd_words h' i) (Nat.le_trans (h2 ▸ Nat.le_max_right ..) c))) (by omega)
  | reply y z =>
    intro _ _ _ s _ hn hs _ _
    cases hn
    have := y.work_le hs; have := z.work_le hs
    exact M.tickT ht (M.bind0 (M.regionT hl s _) fun _ _ => M.bind0 (M.regionT hl s _) fun _ _ => M.bind0 (hm _) fun _ _ => M.pure hs) (by omega)
end

def clocked : Graded (StateM (List (List Nat) × Nat)) where
  G n x P := ∀ w, (x.run w).2.2 ≤ w.2 + n ∧ P (x.run w).1
  pure h _ := ⟨Nat.le_refl _, h⟩
  bind := fun {_ _ _ _ x _ _ _} hx hf w =>
    ⟨Nat.le_trans (hf _ (hx w).2 (x.run w).2).1 (by have := (hx w).1; omega), (hf _ (hx w).2 (x.run w).2).2⟩
  mono h hn hP w := ⟨Nat.le_trans (h w).1 (Nat.add_le_add_left hn _), hP _ (h w).2⟩

theorem clocked_mark (n : Nat) : clocked.opt.G 0 (Clock.mark n) fun l => ∀ x ∈ l, x ≤ n
  | ([], _) => ⟨Nat.le_refl _, nofun⟩
  | (l :: r, t) => by
    show (Clock.mark n (l :: r, t)).2.2 ≤ t ∧ ∀ v, (Clock.mark n (l :: r, t)).1 = some v → _
    simp only [Clock.mark]
    split
    · next c => exact ⟨Nat.le_refl _, fun v e => by cases e; simpa using c⟩
    · exact ⟨Nat.le_refl _, nofun⟩

/-- **Steps of the erased run**, as long as the words from outside fit their places. -/
theorem Proc.erasedWork_le {p : Proc} {L n : Nat} (hn : (p.stepsAt L).any (· ≤ n) = true) (O : Oracle) (ins : List Bytes) (h4 : ins.length = 4)
    (hi : ∀ b ∈ ins, b.length ≤ L ∧ ∀ x ∈ b, x < 256) (words : List (List Nat)) : p.erasedWork O ins words ≤ n := by
  have hf := p.capped h4 hi
  simp only [Proc.stepsAt, Option.any_eq_true, Option.map_eq_some_iff, decide_eq_true_eq] at hn
  obtain ⟨_, ⟨z, hz, rfl⟩, hn⟩ := hn
  exact Nat.le_trans (Nat.le_trans (clocked.opt.timed (fun _ => clocked.opt.pure trivial) (fun _ => clocked.opt.pure trivial) clocked_mark
    (fun _ _ => ⟨Nat.le_refl _, fun _ _ => trivial⟩) (fun _ => clocked.fail) p.body hz hf.1 rfl rfl (words, _)).1
    (Nat.add_le_add_right hf.2 _)) hn

end MlDsa.Lang
