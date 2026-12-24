import Proof.ManyKeys.QKey
/-! Steps 1 and 2 and the drawn digests, for quantum queries. -/
open Sylvanite Classical ENNReal Function
noncomputable section
namespace Upgrade.ManyKeys.Key.Cells
open Scheme
variable {V : Type} {K : Key V} {ω x y : K.Cells} {s : K.Past} {c : K.Call}

theorem diff₁ [Nonempty K.Draw] (h : ¬ ω.Bad₁ s c) : answer ω.world s c = ω.ans₁ s c := by
  cases c with
  | signL => rfl
  | query i =>
    have := same₁ ω [] _ h (by simp [Abandoned])
    rw [ansN, ite_eq_right (by simp [Demanded])] at this
    simp only [ans₁, ansN]; split_ifs
    · rfl
    · cases i <;> exact this
  | _ => simp only [ans₁, ansN]; split_ifs <;> rfl
theorem until₁ [Nonempty K.Draw] (h : ¬ Abandoned (⟨c, ω.ans₁ s c⟩ :: s)) : ω.ans₁ s c = ω.ansN s c := by
  cases c with
  | signL m => exact same₁ ω s _ (fun ⟨_, e, _⟩ => by cases e) h
  | _ => rfl
theorem diff₂ (h : ¬ ω.Guess s c) : ω.ansN s c = ω.ans₂ s c := by
  unfold ansN ans₂
  split_ifs with d
  · rfl
  cases c with
  | query i =>
    have n : ¬ ω.GuessAt s i := fun k => h ⟨d, i, rfl, k⟩
    cases i with
    | prf => exact table_prf_ne n
    | prfL => exact table_prfL_ne n
    | prfF => exact table_prfF_ne n
    | hashL r b =>
      rw [hide]; split_ifs with k
      · obtain ⟨e, r, -⟩ := k.choose_spec
        generalize k.choose = m at e r
        subst e r; exact (hashL_eq ..).trans (ite_eq_left rfl)
      by_cases k' : ∃ m, b = K.bind .hashL ω.roots m
      · obtain ⟨m, rfl⟩ := k'
        exact (hashL_eq ..).trans ((ite_eq_right fun e => k ⟨m, rfl, e, fun z => n ⟨m, rfl, z, e⟩⟩).trans (look_hashL r m).symm)
      · exact (dite_eq_right k').trans (Eq.symm (a := ω.look (.hashL r b)) (dite_eq_right k'))
    | hashF r p b =>
      rw [hide]; split_ifs with k
      · obtain ⟨e, r, -⟩ := k.choose_spec
        generalize k.choose = m at e r
        subst e r; exact table_hashF ..
      · exact table_hashF_ne _ fun m e r => k ⟨m, e, r, by_contra fun z => n ⟨m, e, z, r⟩⟩
    | _ => rfl
  | _ => rfl
theorem rel₂_eqv (s : K.Past) : Equivalence (Rel₂ s) :=
  ⟨fun _ => ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩,
    fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨fun k => (a k).symm, b.symm, c.symm, d.symm, e.symm, f.symm, fun m k => (g m k).symm,
      fun p m k => (h p m k).symm⟩,
    fun ⟨a, b, c, d, e, f, g, h⟩ ⟨a', b', c', d', e', f', g', h'⟩ => ⟨fun k => (a k).trans (a' k), b.trans b', c.trans c',
      d.trans d', e.trans e', f.trans f', fun m k => (g m k).trans (g' m k), fun p m k => (h p m k).trans (h' p m k)⟩⟩
theorem Rel₂.anti {e} (h : Rel₂ (e :: s) x y) : Rel₂ s x y :=
  let ⟨a, b, c, d, e, f, g, h⟩ := h
  ⟨fun k => a (dem_cons.2 (.inr k)), b, c, d, e, f, fun m k => g m fun z => k (slotL_none z), fun p m k => h p m (.inl k)⟩

/-- The answers to queries after step 2 read only these cells. -/
theorem hide_congr (b : x.bg = y.bg) (v : x.v = y.v) (w : x.row = y.row)
    (l : ∀ m, slotL s m ≠ none → x.rl m = y.rl m ∧ x.dl m = y.dl m) (f : ∀ p m, SlotF s p m → x.rf p m = y.rf p m ∧ x.df p m = y.df p m)
    (i) : x.hide s (.query i) = y.hide s (.query i) := by
  have val : x.val = y.val := by funext p; simp only [Cells.val, v]
  have r : x.roots = y.roots := by simp only [roots, val]
  cases i with
  | hash t a => simp only [hide, table, Honest, val, v, b]; congr
  | hashL z u =>
    have : (fun m => u = K.bind .hashL x.roots m ∧ z = x.rl m ∧ slotL s m ≠ none) =
        fun m => u = K.bind .hashL y.roots m ∧ z = y.rl m ∧ slotL s m ≠ none := by
      rw [r]; funext m
      exact propext (and_congr_right fun _ => and_congr_left fun e => by rw [(l m e).1])
    simp only [hide]
    by_cases k : ∃ m, u = K.bind .hashL x.roots m ∧ z = x.rl m ∧ slotL s m ≠ none
    · rw [dite_eq_left k, dite_eq_left (this ▸ k :), (l _ k.choose_spec.2.2).2]; congr 3
    · rw [dite_eq_right k, dite_eq_right (this ▸ k :)]; exact look_congr r w (by rw [b])
  | hashF z p u =>
    have : (fun m => u = K.bind .hashF x.roots m ∧ z = x.rf p m ∧ SlotF s p m) =
        fun m => u = K.bind .hashF y.roots m ∧ z = y.rf p m ∧ SlotF s p m := by
      rw [r]; funext m
      exact propext (and_congr_right fun _ => and_congr_left fun e => by rw [(f p m e).1])
    simp only [hide]
    by_cases k : ∃ m, u = K.bind .hashF x.roots m ∧ z = x.rf p m ∧ SlotF s p m
    · rw [dite_eq_left k, dite_eq_left (this ▸ k :), (f _ _ k.choose_spec.2.2).2]; congr 2
    · rw [dite_eq_right k, dite_eq_right (this ▸ k :), b]
  | _ => simp only [hide, b]

theorem Rel₂.query (h : Rel₂ s x y) (i) : x.ans₂ s (.query i) = y.ans₂ s (.query i) := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := h
  unfold ans₂; split_ifs with k
  · rw [a k]
  · exact hide_congr b c e (fun m k => ⟨g m k, by rw [d]⟩) (fun p m k => ⟨h p m k, by rw [f]⟩) i
theorem Rel₂.same {a} (h : Rel₂ (⟨c, a⟩ :: s) x y) : x.ans₂ s c = y.ans₂ s c := by
  by_cases k : Demanded (⟨c, a⟩ :: s)
  · rw [h.1 k]
  have q := h.anti.query
  obtain ⟨-, b, v, d, e, f, g, h⟩ := h
  have val : x.val = y.val := by funext p; simp only [Cells.val, v]
  have gr : x.gr = y.gr := funext₂ fun k z => grind_congr fun n => by simp only [b]
  have lay : x.lay = y.lay := by funext k z; simp only [Cells.lay, val]
  have k' : ¬ Demanded s := fun z => k (dem_cons.2 (.inr z))
  cases c with
  | query i => exact q i
  | demand => exact (k (dem_cons.2 (.inl rfl))).elim
  | pub => simp only [ans₂, ite_eq_right k', hide, hidden_pub, roots, val]
  | signL m =>
    simp only [ans₂, ite_eq_right k', hide, hidden_signL]; split_ifs with z
    swap; · rfl
    obtain ⟨j, e⟩ := slotL_new (m := m) (a := a) z
    simp only [sigL, val, gr, lay, d, g m (by simp [e])]
  | signF p m =>
    simp only [ans₂, ite_eq_right k', hide, hidden_signF]; split_ifs with z
    swap; · rfl
    simp only [sigF, gr, lay, f, h p m (.inr ⟨rfl, z⟩)]

theorem rare_guess [Fintype V] [Inhabited V] (hl : Fintype.card V ≤ Fintype.card K.RL) (hr : Fintype.card V ≤ Fintype.card K.RF)
    (s : K.Past) (c : K.Call) (g : K.Cells → ℝ≥0∞) (hg : ∀ x y, Rel₂ s x y → g x = g y) :
    Ex (uniform K.Cells) (fun ω => if ω.Guess s c then g ω else 0) ≤
      weight c * Ex (uniform K.Cells) fun ω => g ω * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  by_cases h : ¬ Demanded s ∧ ∃ i, c = .query i
  swap
  · exact (ex_le_of_le _ fun ω _ => (ite_eq_right fun k => h ⟨k.1, k.2.imp fun _ => And.left⟩).le).trans zero_le
  obtain ⟨d, i, rfl⟩ := h
  rw [weight, Nat.cast_one, one_mul]
  have key : ∀ {C : Type} [Fintype C] [Nonempty C] {P} (l : Lens K.Cells C P) (t : C), Fintype.card V ≤ Fintype.card C →
      (∀ ω c, P ω → Rel₂ s ω (l.set ω c)) → (∀ ω, ω.GuessAt s i → P ω ∧ l.get ω = t) →
      Ex (uniform K.Cells) (fun ω => if ω.Guess s (.query i) then g ω else 0) ≤
        Ex (uniform K.Cells) fun ω => g ω * (Fintype.card V : ℝ≥0∞)⁻¹ := fun l t le r e =>
    le_trans (ex_le _ fun ω => by
        split_ifs with a b
        exacts [le_rfl, (by obtain ⟨-, _, ⟨⟩, k⟩ := a; exact (b (e ω k)).elim), zero_le, le_rfl])
      (l.hit (fun _ c => c = t) g _ (fun ω c p => (hg _ _ (r ω c p)).symm) (fun _ _ _ => rfl) fun _ _ =>
        (pr_one t).trans (by rw [Nat.card_eq_fintype_card]; exact ENNReal.inv_le_inv.2 (Nat.cast_le.2 le)))
  have seed : ∀ a z, (∀ ω : K.Cells, ω.GuessAt s i → z = ω.seed a) → _ := fun a z e =>
    key (P := fun _ => True) ⟨(·.seed a), fun ω c => { ω with seed := update ω.seed a c }, by simp, by simp, by simp⟩ z le_rfl
      (fun _ _ _ => ⟨fun k => (d k).elim, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩)
      fun ω k => ⟨trivial, (e ω k).symm⟩
  have none' : (∀ ω : K.Cells, ¬ ω.GuessAt s i) → _ := fun n => seed K.seedL default fun ω k => (n ω k).elim
  cases i with
  | prf z a => exact seed _ z fun _ => id
  | prfL z => exact seed _ z fun _ => id
  | prfF z => exact seed _ z fun _ => id
  | hashL r b =>
    by_cases n : Nonempty K.Msg
    swap; · exact none' fun _ ⟨m, _⟩ => n ⟨m⟩
    refine key (P := fun ω => slotL s (ω.unbind .hashL b) = none) ⟨fun ω => ω.rl (ω.unbind .hashL b),
      fun ω => ω.setRl (ω.unbind .hashL b), fun _ _ p => p,
      fun ω c _ => by change (ω.setRl _ c).rl (ω.unbind .hashL b) = _; simp [setRl],
      fun ω c _ => by change (ω.setRl _ c).setRl (ω.unbind .hashL b) _ = _; simp [setRl]⟩ r hl
      (fun ω c p => ⟨fun k => (d k).elim, rfl, rfl, rfl, rfl, rfl,
        fun m k => (update_of_ne (by rintro rfl; exact k p) ..).symm, fun _ _ _ => rfl⟩) fun ω ⟨m, e, k⟩ => ?_
    dsimp only; rw [unbind_eq e]; exact ⟨k.1, k.2.symm⟩
  | hashF r p b =>
    by_cases n : Nonempty K.Msg
    swap; · exact none' fun _ ⟨m, _⟩ => n ⟨m⟩
    refine key (P := fun ω => ¬ SlotF s p (ω.unbind .hashF b)) ⟨fun ω => ω.rf p (ω.unbind .hashF b),
      fun ω => ω.setRf p (ω.unbind .hashF b), fun _ _ p => p,
      fun ω c _ => by change (ω.setRf p _ c).rf p (ω.unbind .hashF b) = _; simp [setRf],
      fun ω c _ => by change (ω.setRf p _ c).setRf p (ω.unbind .hashF b) _ = _; simp [setRf]⟩ r hr
      (fun ω c z => ⟨fun k => (d k).elim, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun p' m' k => ?_⟩) fun ω ⟨m, e, k⟩ => ?_
    · by_cases e : p' = p
      · subst e; simp only [setRf, update_self]; exact (update_of_ne (by rintro rfl; exact z k) ..).symm
      · simp only [setRf, update_of_ne e]
    · dsimp only; rw [unbind_eq e]; exact ⟨k.1, k.2.symm⟩
  | _ => exact none' fun _ => id

theorem RelA.query (h : RelA s x y) (i) : x.ans₂ s (.query i) = y.ans₂ s (.query i) := by
  obtain ⟨⟨dl, df, tl, tf, rfl⟩, hl, hf⟩ := h
  unfold ans₂; split_ifs with d
  · obtain rfl : x.dl = dl := funext fun m => hl m (.inl d)
    obtain rfl : x.df = df := funext₂ fun p m => hf p m (.inl d)
    rfl
  · exact hide_congr (x := x) (y := x.redo dl df tl tf) rfl rfl rfl (fun m k => ⟨rfl, hl m (.inr (.inl k))⟩) (fun p m k => ⟨rfl, hf p m (.inr (.inl k))⟩) i
theorem RelA.same₂ {a} (h : RelA (⟨c, a⟩ :: s) x y) : x.ans₂ s c = y.ans₂ s c := by
  cases c with
  | query i => exact h.anti.query i
  | _ => exact h.same
end Upgrade.ManyKeys.Key.Cells
