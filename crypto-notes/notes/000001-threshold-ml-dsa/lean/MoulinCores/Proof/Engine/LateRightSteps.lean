import MoulinCores.Proof.Engine.LateRightKeeps

/-! # The translator's copy: one move with early draws is the move with late draws -/
noncomputable section
namespace MoulinCores.Run.LateRight
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Unread
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {β : Type}

abbrev Hid (F : Frame p) := F.Dg → F.Sources × F.Values
def setH (t : Hid F) (c : F.Copy C C') : F.Copy C C' := { c with func := withHid t c.func }
/-- The name has a record, and its stream is not born. -/
def Open (f : (F.setting C C').Func) (rid : F.Dg) : Prop := (f.records rid).map (·.x) ≠ none ∧ ¬ Unread.Born f rid
def mix (f : (F.setting C C').Func) (m : Hid F) : Hid F := fun rid => if Open f rid then m rid else f.hid rid
def fill (c : F.Copy C C') : PMF (F.Copy C C') := (unif (Hid F)).map fun m => setH (mix c.func m) c
def after (r : β × F.Copy C C') : F.Relay C C' (β × F.Copy C C') := (r.1, ·) <$> sample (fill r.2)
theorem mix_born {f : (F.setting C C').Func} (m rid) (h : Unread.Born f rid) : mix f m rid = f.hid rid := if_neg fun c => c.2 h
theorem mix_congr {f f' : (F.setting C C').Func} (h : f'.hid = f.hid) (o : ∀ rid, Open f' rid ↔ Open f rid) (m) : mix f' m = mix f m :=
  funext fun rid => by simp only [mix, h, o]
theorem open_kept {f f' : (F.setting C C').Func} (k : Kept X f f') (m : Moves f f') (rid) : Open f' rid ↔ Open f rid := by
  unfold Open; rw [m.records, k.2.2]

theorem settle (K : F.Relay C C' (β × F.Copy C C')) (g : Hid F → F.Copy C C' → F.Copy C C')
    (hK : Leaves (fun r => ∀ m, g m r.2 = setH (mix r.2.func m) r.2) K) :
    (sample (unif (Hid F)) >>= fun m => (fun r => (r.1, g m r.2)) <$> K).Same (K >>= after) := by
  simp only [map_eq_pure_bind]
  refine (Prog.Same.sample_comm _ K fun m r => pure (r.1, g m r.2)).trans (same_right hK fun r hr => ?_)
  simp only [hr, after, fill, map_eq_pure_bind]
  exact (Prog.Same.sample_map _ _ fun c => pure (r.1, c)).symm
/-- A move that reads born streams alone. -/
theorem plain {c : F.Copy C C'} {E : F.Copy C C' → F.Relay C C' (β × F.Copy C C')} (K : F.Relay C C' (β × F.Copy C C'))
    (hE : ∀ t, (∀ rid, Unread.Born c.func rid → t rid = c.func.hid rid) → E (setH t c) = (fun r => (r.1, setH t r.2)) <$> K)
    (hK : Leaves (fun r => r.2.func.hid = c.func.hid ∧ ∀ rid, Open r.2.func rid ↔ Open c.func rid) K) :
    (sample (fill c) >>= E).Same (K >>= after) := by
  refine (Prog.Same.sample_map _ _ E).trans ?_
  simp only [hE _ (mix_born _)]
  exact settle K (fun m => setH (mix c.func m)) (leaves_mono hK fun r hr m => by rw [mix_congr hr.1 hr.2])

theorem inner_map {α γ : Type} (g : α → γ) (x : Prog (F.setting C C').Hash (Hash.Ans _) α) : inner (g <$> x) = g <$> inner x := via_map ..
theorem leaves_inner {α : Type} {P : α → Prop} {x : Prog (F.setting C C').Hash (Hash.Ans _) α} (h : Leaves P x) : Leaves P (inner x) :=
  leaves_via h _

/-! ## The terms -/
theorem enter_hid {c : F.Copy C C'} {t : Hid F} {rid} (ht : t rid = c.func.hid rid) (j m B o e offset) :
    Copy.enter (setH t c) j m rid B o e offset = (fun r => (r.1, setH t r.2)) <$> Copy.enter c j m rid B o e offset := by
  have a : (setH t c).func.streams B.req.prog rid = c.func.streams B.req.prog rid := streams_born ht
  unfold Copy.enter
  rw [a]
  generalize c.func.streams B.req.prog rid = s
  simp only [_root_.map_bind, map_pure]
  exact congrArg _ (funext fun d => rfl)
theorem enter_leaves {c : F.Copy C C'} (h : Inv X c.func) {j m y} (n : Next c.func j m y) (e offset) :
    Leaves (fun r => Inv X r.2.func ∧ Moves c.func r.2.func ∧ r.2.func.hid = c.func.hid ∧ Unread.Born r.2.func y.1 ∧
        (∀ rid, rid ≠ y.1 → (Unread.Born r.2.func rid ↔ Unread.Born c.func rid)) ∧ r.2.toFront = c.toFront ∧ r.2.name = c.name)
      (Copy.enter c j m y.1 y.2.1 y.2.2 e offset) := by
  obtain ⟨rid, B, o⟩ := y
  obtain ⟨hs, hB, hx, a, hj, -⟩ := n
  dsimp only at hs hB hx a hj ⊢
  obtain ⟨B', hB', J⟩ := h.going j m rid _ hs
  obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
  refine leaves_bind (leaves_true _) fun d _ => ?_
  have now (t x u v) : Unread.Born { c.func.note rid (B'.enter t x j o.sends (B'.extend j o.sends e) () u v).2 with
      stand := put c.func.stand j m (.going rid (o.sends + 1)), entry := put c.func.entry j m none } rid := by
    refine (born_iff (o := o) (B := (B'.enter t x j o.sends (B'.extend j o.sends e) () u v).2) (update_self rid _ c.func.records) hx).2 ?_
    rw [if_pos a]
    intro u
    have := u j hj
    simp [Record.enter, put_at] at this
  refine ⟨h.note hB rfl rfl rfl id rfl (fun _ => id) fun j' m' y e =>
    (put_cases e).elim (fun a => .inr (.inr (.inr (.inr ⟨J, _, a.symm⟩)))) .inl,
    ⟨map_update hB rfl, rfl, rfl, fun rid' b => ?_, put_stand (.inr ⟨rid, .inr ⟨_, hs⟩, .inl ⟨_, rfl⟩⟩)⟩, rfl, now .., fun rid' b => born_off rfl b, rfl, rfl⟩
  by_cases e : rid' = rid
  · subst e; exact now ..
  · exact (born_off rfl e).2 b
theorem step_enter {c : F.Copy C C'} (h : Inv X c.func) {j m y} (n : Next c.func j m y) (e offset) :
    (sample (fill c) >>= fun c => Copy.enter c j m y.1 y.2.1 y.2.2 e offset).Same
      ((sample (atTerms c.func y) >>= fun f => Copy.enter { c with func := f } j m y.1 y.2.1 y.2.2 e offset) >>= after) := by
  have born := born_iff n.2.1 n.2.2.1
  rw [if_pos n.2.2.2.1] at born
  unfold atTerms
  split_ifs with u
  · have op : Open c.func y.1 := ⟨by rw [n.2.1]; nofun, fun b => born.1 b u⟩
    refine (Prog.Same.sample_map _ _ _).trans ((same_update y.1 _).trans ?_)
    rw [bind_assoc]
    refine .trans (Prog.Same.right _ fun a => ?_) (Prog.Same.sample_map _ _ _).symm
    let c' := setH (update c.func.hid y.1 a) c
    have e₁ (t : Hid F) : Copy.enter (setH (mix c.func (update t y.1 a)) c) j m y.1 y.2.1 y.2.2 e offset =
        (fun r => (r.1, setH (mix c.func (update t y.1 a)) r.2)) <$> Copy.enter c' j m y.1 y.2.1 y.2.2 e offset :=
      enter_hid (c := c') (by simp [mix, op, c', setH]) ..
    simp only [e₁]
    refine settle _ (fun t => setH (mix c.func (update t y.1 a))) (leaves_mono (enter_leaves (c := c') (h.hid _) n e offset) fun r hr t => ?_)
    obtain ⟨-, mv, hid, b, off, -⟩ := hr
    congr 1
    funext rid
    by_cases e : rid = y.1
    · subst e; rw [mix_born _ _ b, hid]; simp [mix, op, c', setH]
    · have : Open r.2.func rid ↔ Open c.func rid := by unfold Open; rw [mv.records, off rid e]; rfl
      simp [mix, this, hid, c', setH, update_of_ne e]
  · refine .trans ?_ ((Prog.Same.sample_pure c.func _).symm.left after)
    refine plain _ (fun t ht => enter_hid (ht _ (born.2 u)) ..) (leaves_mono (enter_leaves h n e offset) fun r hr => ⟨hr.2.2.1, fun rid => ?_⟩)
    obtain ⟨-, mv, -, b, off, -⟩ := hr
    unfold Open
    rw [mv.records]
    by_cases e : rid = y.1
    · subst e; simp [b, born.2 u]
    · rw [off rid e]

/-! ## Nonces and kits -/
theorem under_born {c : F.Copy C C'} {t : Hid F} {rid} (ht : t rid = c.func.hid rid) : (setH t c).under rid = c.under rid :=
  congrArg (Option.getD · _) (congrArg (Option.map · (c.func.records rid)) (funext fun _ => streams_born ht))
theorem under_off {c : F.Copy C C'} (h : c.func.known.isSome) (t : Hid F) (rid U) (hU : U ≠ C') : (setH t c).under rid U = c.under rid U := by
  unfold Copy.under
  rw [show (setH t c).func.records = c.func.records from rfl]
  cases c.func.records rid
  exacts [rfl, streams_off h t rid U hU]
theorem make_hid {c : F.Copy C C'} {t : Hid F} {rid} (ht : t rid = c.func.hid rid) (o) :
    Copy.make (setH t c) o rid = (fun c' => setH (update t rid (c'.func.hid rid)) c') <$> Copy.make c o rid := by
  have a := under_born ht
  have b : update t rid (c.func.hid rid) = t := by rw [← ht, update_eq_self]
  have e : (∃ B, (setH t c).func.records rid = some B ∧ B.Joined) = ∃ B, c.func.records rid = some B ∧ B.Joined := rfl
  unfold Copy.make
  rw [a]
  generalize c.under rid = s
  simp only [e]
  split_ifs
  · split
    · simp only [_root_.map_bind, map_pure, update_self]; rfl
    · simp only [Functor.map_map, b]; rfl
    · simp only [map_pure, b]
  · simp only [map_pure, b]
theorem make_leaves (c : F.Copy C C') (o rid) : Leaves (fun c' => c' = setH (update c.func.hid rid (c'.func.hid rid)) c) (Copy.make c o rid) := by
  have same : c = setH (update c.func.hid rid (c.func.hid rid)) c := by rw [update_eq_self]; rfl
  simp only [Copy.make]
  split_ifs
  · split
    · exact leaves_bind (leaves_true _) fun _ _ => by
        show _ = setH _ c
        simp only [update_self]; rfl
    · exact leaves_map (leaves_all _ fun _ => same)
    · exact same
  · exact same
theorem make_idle {c : F.Copy C C'} {o rid} (h : ¬ ((∃ B, c.func.records rid = some B ∧ B.Joined) ∧ o.program ≠ .attempts)) :
    Copy.make c o rid = pure c := by
  simp only [Copy.make]
  split_ifs with a
  · have : o.program = .attempts := by_contra fun b => h ⟨a, b⟩
    rw [this]
  · rfl

/-- After an accepted start. -/
theorem step_make {f : (F.setting C C').Func} {o : F.Order} {b : F.Dg × ℕ} {f' : (F.setting C C').Func} (st : Started X f o (some b, f'))
    (before : F.Relay C C' Unit) (s' : F.Front) (name) :
    (sample (unif (Hid F)) >>= fun m => sample (unif (F.Sources × F.Values)) >>= fun a => before >>= fun _ =>
      (some b, ·) <$> Copy.make ⟨s', if f.records b.1 = none then withHid (update (mix f m) b.1 a) f' else withHid (mix f m) f', name⟩ o b.1).Same
    ((before >>= fun _ => sample (atJoin f' o b.1) >>= fun f => (some b, ·) <$> Copy.make ⟨s', f, name⟩ o b.1) >>= after) := by
  obtain ⟨-, hid, B, recs, hx, no, att⟩ := st
  dsimp only at hid recs no att
  have now : f'.records b.1 = some B := by rw [recs, update_self]
  have off (rid) (e : rid ≠ b.1) : Open f' rid ↔ Open f rid := by unfold Open; rw [born_off recs e, recs, update_of_ne e]
  let mix' (m : Hid F) : Hid F := update (mix f m) b.1 (if Unread.Born f b.1 then f.hid b.1 else m b.1)
  let Φ (t : Hid F) : F.Relay C C' (Option (F.Dg × ℕ) × F.Copy C C') :=
    before >>= fun _ => (some b, ·) <$> Copy.make ⟨s', withHid t f', name⟩ o b.1
  have again (hb : ¬ Unread.Born f b.1) (m a) : mix' (update m b.1 a) = update (mix f m) b.1 a := funext fun rid => by
    by_cases e : rid = b.1
    · subst e; simp [mix', hb]
    · simp [mix', mix, update_of_ne e]
  have first : (sample (unif (Hid F)) >>= fun m => sample (unif (F.Sources × F.Values)) >>= fun a => before >>= fun _ =>
      (some b, ·) <$> Copy.make ⟨s', if f.records b.1 = none then withHid (update (mix f m) b.1 a) f' else withHid (mix f m) f', name⟩ o b.1).Same
      (sample (unif (Hid F)) >>= fun m => Φ (mix' m)) := by
    split_ifs with e
    · have hb : ¬ Unread.Born f b.1 := fun ⟨_, _, x, _⟩ => nomatch x.symm.trans e
      refine .trans (Prog.Same.sample_swap _ _ _) (.symm ((same_update b.1 _).trans (.of_eq ?_)))
      simp only [again hb]; rfl
    · refine Prog.Same.right _ fun m => (Prog.Same.sample_const _ _).trans (.of_eq (congrArg Φ (funext fun rid => ?_)))
      by_cases d : rid = b.1
      · subst d
        have : (f.records b.1).map (·.x) ≠ none := by simpa using e
        by_cases hb : Unread.Born f b.1 <;> simp [mix', mix, Open, hb, this]
      · simp [mix', update_of_ne d]
  refine first.trans ?_
  rw [bind_assoc]
  refine (Prog.Same.sample_comm _ before fun m _ => (some b, ·) <$> Copy.make ⟨s', withHid (mix' m) f', name⟩ o b.1).trans
    (Prog.Same.right _ fun _ => ?_)
  unfold atJoin
  split_ifs with J
  · have hb := no J.2
    have born : Unread.Born f' b.1 := by
      obtain ⟨B', x, y⟩ := J.1
      obtain rfl := Option.some.inj (x.symm.trans now)
      exact (born_iff now hx).2 (by rw [if_neg J.2]; exact y)
    refine (same_update b.1 _).trans ?_
    rw [bind_assoc]
    refine .trans (Prog.Same.right _ fun a => ?_) (Prog.Same.sample_map _ _ _).symm
    let c' : F.Copy C C' := ⟨s', withHid (update f'.hid b.1 a) f', name⟩
    have e₁ (m : Hid F) : (some b, ·) <$> Copy.make ⟨s', withHid (mix' (update m b.1 a)) f', name⟩ o b.1 =
        (fun r => (r.1, setH (update (mix f m) b.1 (r.2.func.hid b.1)) r.2)) <$> ((some b, ·) <$> Copy.make c' o b.1) := by
      rw [again hb, show (⟨s', withHid (update (mix f m) b.1 a) f', name⟩ : F.Copy C C') = setH (update (mix f m) b.1 a) c' from rfl,
        make_hid (by simp [c'])]
      simp only [Functor.map_map, update_idem]
    simp only [e₁]
    refine settle _ (fun m c => setH (update (mix f m) b.1 (c.func.hid b.1)) c) (leaves_map (leaves_mono (make_leaves c' o b.1) fun r hr m => ?_))
    dsimp only
    congr 1
    funext rid
    by_cases e : rid = b.1
    · subst e; rw [mix_born _ _ (by rw [hr]; exact born), update_self]
    · have x : Open r.func rid ↔ Open f rid := by rw [hr]; exact off rid e
      have y : r.func.hid rid = f.hid rid := by rw [hr]; simp [setH, c', update_of_ne e, hid]
      simp [mix, x, y, update_of_ne e]
  · refine .trans ?_ ((Prog.Same.sample_pure f' _).symm.left after)
    have idle (t : Hid F) : Copy.make ⟨s', withHid t f', name⟩ o b.1 = pure ⟨s', withHid t f', name⟩ := make_idle J
    simp only [idle, show Copy.make ⟨s', f', name⟩ o b.1 = pure ⟨s', f', name⟩ from make_idle J]
    refine settle ((some b, ·) <$> pure ⟨s', f', name⟩) (fun m => setH (mix' m)) fun m => ?_
    have iff : Unread.Born f' b.1 ↔ Unread.Born f b.1 := by
      by_cases a : o.program = .attempts
      · exact att a
      · refine iff_of_false (fun x => J ⟨⟨B, now, ?_⟩, a⟩) (no a)
        have := (born_iff now hx).1 x
        rwa [if_neg a] at this
    show setH _ _ = setH (mix f' m) _
    congr 1
    funext rid
    by_cases e : rid = b.1
    · subst e
      by_cases hb : Unread.Born f b.1 <;> simp [mix', mix, Open, hb, iff, now, hid]
    · simp [mix', mix, update_of_ne e, off rid e, hid]

end MoulinCores.Run.LateRight
