import MoulinCores.Proof.Engine.First.TauSteps

/-! # The translator's own copy: all moves -/
noncomputable section
namespace MoulinCores.Run.TauRight
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Unread LateRight
variable [D : Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {β : Type}

variable (X) in
/-- After a step, the other masks and the shown values are drawn. -/
def later (r : β × F.Copy C C') : F.Relay C C' (β × F.Copy C C' × (F.Dg → F.Values)) :=
  (fun m => (r.1, setH (hidS X r.2.func m) r.2, tauS X r.2.func m)) <$> sample (unif (Cells F))
theorem settle' {f : (F.setting C C').Func} (i : Inv X f) {S : Cells F → F.Relay C C' (β × F.Copy C C')} {K : F.Relay C C' (β × F.Copy C C')}
    (hS : ∀ m, (S m).Same ((fun r => (r.1, setH (hidS X r.2.func m) r.2)) <$> K)) (hK : Leaves (fun r => Steady f r.2.func) K) :
    (sample (unif (Cells F)) >>= fun m => (fun r => (r.1, r.2, tauS X f m)) <$> S m).Same (K >>= later X) := by
  refine (Prog.Same.right _ fun m => (hS m).map _).trans ?_
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  refine (Prog.Same.sample_comm _ K _).trans (same_right hK fun r hr => .of_eq ?_)
  simp only [later, map_eq_pure_bind, hr.tau i]
theorem plain' {f : (F.setting C C').Func} (i : Inv X f) {S : Cells F → F.Relay C C' (β × F.Copy C C')} {K : F.Relay C C' (β × F.Copy C C')}
    (hS : ∀ m, S m = (fun r => (r.1, setH (hidS X f m) r.2)) <$> K) (hK : Leaves (fun r => Steady f r.2.func ∧ r.2.func.hid = f.hid) K) :
    (sample (unif (Cells F)) >>= fun m => (fun r => (r.1, r.2, tauS X f m)) <$> S m).Same (K >>= later X) :=
  settle' i (fun m => by
    rw [hS, map_eq_pure_bind, map_eq_pure_bind]
    exact same_right hK fun r hr => .of_eq (by rw [hr.1.hid hr.2])) (leaves_mono hK fun _ a => a.1)

/-! ## Moves that open no record -/
theorem both {Q α : Type} {R : Q → Type} {P P' : α → Prop} {x : Prog Q R α} (a : Leaves P x) (b : Leaves P' x) : Leaves (fun r => P r ∧ P' r) x := by
  induction x with
  | ret _ => exact ⟨a, b⟩
  | draw _ _ ih => exact fun y => ih y (a y) (b y)
  | ask _ _ ih => exact fun y => ih y (a y) (b y)
theorem at_put {t : (F.setting C C').Store} (h : Bare (t.at none)) (n l v y) : Bare ((t.put (.short n) l v y).at none) := by
  unfold Store.put
  split_ifs
  · exact ⟨fun i => by simpa [Store.at] using h.1 i, fun i => by simpa [Store.at] using h.2 i⟩
  · exact h
variable (X) in
/-- What all moves but starts keep. -/
def Calm (c c' : F.Copy C C') : Prop := LateRight.Good X c' ∧ Zero c'.func ∧ Steady c.func c'.func ∧ c'.func.hid = c.func.hid
theorem move_calm (g : Given X) {c : F.Copy C C'} (h : LateRight.Good X c) (z : Zero c.func) (x) (hx : ∀ j o, x ≠ .start j (.inl o)) :
    Leaves (fun r => Calm X c r.2) (Copy.move N X x c) := by
  have front {c' : F.Copy C C'} (f : c'.func = c.func) (name : c'.name = c.name) (orders : c'.orders = c.orders) (salts : c'.salts = c.salts)
      (runs : c'.runs = c.runs) : Calm X c c' := ⟨(h.front f name orders salts runs).1, f ▸ z, f ▸ .refl _, by rw [f]⟩
  have still : Calm X c c := front rfl rfl rfl rfl rfl
  have adv (y) (t) (hy : ¬ FirstTerms { c.func with entry := t } y) : Leaves (fun r : Adv.Ans _ y × F.Copy C C' => Calm X c r.2)
      ((fun r => (r.1, { c with func := r.2 })) <$> inner (adversary X.matching y { c.func with entry := t })) :=
    leaves_map (leaves_inner (leaves_mono (both (adversary_moves g (h.inv.entry t).1 y hy) (adversary_steady (f := { c.func with entry := t }) ⟨z.1, z.2⟩ y))
      fun r hr => ⟨h.moves hr.1.1.1 ⟨hr.1.2.1, hr.1.2.2, hr.1.2.3, hr.1.2.4, hr.1.2.5⟩ rfl rfl rfl rfl, hr.2.1,
        ⟨funext hr.1.2.1, hr.2.2, fun rid => by rw [hr.1.1.2.1]⟩, hr.1.1.2.1⟩))
  cases x with
  | hash y =>
    simp only [Copy.move]
    split_ifs
    exacts [leaves_map (leaves_all _ fun _ => still), still]
  | key named short =>
    simp only [Copy.move]
    have b : Bare ((List.foldl (fun t (i : F.Position × Entry) => Store.put (G := F.setting C C') t (.short ⟨16, by omega⟩) i 0
        (F.short.pts.fill (F.short.slot i.1) C'.1 0 (short i))) c.func.store univ.toList).at none) :=
      List.foldlRecOn (motive := fun t => Bare (Store.at t none)) _ _ z.1 fun _ a _ _ => at_put a ..
    generalize List.foldl _ c.func.store _ = st at b
    split_ifs
    · exact still
    · refine leaves_bind (leaves_true _) fun k _ => ?_
      cases k
      · exact front rfl rfl rfl rfl rfl
      · exact ⟨h.moves (h.inv.store st).1 ⟨fun _ => rfl, rfl, rfl, fun _ => id, fun _ _ => .inl rfl⟩ rfl rfl rfl rfl, ⟨b, z.2⟩,
          ⟨rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩
  | draw j =>
    simp only [Copy.move]
    split_ifs
    · exact still
    · refine leaves_map (leaves_inner ?_)
      have k := draw_kept h.inv j
      simp only [user] at k ⊢
      split_ifs at k ⊢
      · refine fun a => ⟨⟨(k a).1, h.named, ?_, fun i m n e => ?_, h.runs⟩, ⟨z.1, z.2⟩, ⟨rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩
        · show update c.salts j (c.salts j + 1) = update c.func.count j (c.func.count j + 1)
          rw [h.salts]
        · have := h.fresh i m n e
          show m < update c.func.count j (c.func.count j + 1) i ∨ m = update c.func.count j (c.func.count j + 1) i ∧ update c.func.salt j (some a) i = none
          by_cases b : i = j
          · subst b; rw [update_self]; omega
          · rwa [update_of_ne b, update_of_ne b]
      · exact still
  | start j x =>
    cases x with
    | inl o => exact absurd rfl (hx j o)
    | inr x => exact still
  | collect j m =>
    simp only [Copy.move]
    split
    · split_ifs
      exacts [leaves_map (leaves_all _ fun _ => front rfl rfl rfl rfl rfl), still]
    · exact still
  | fail j m =>
    simp only [Copy.move]
    split
    exacts [leaves_map (leaves_all _ fun _ => front rfl rfl rfl rfl rfl), still]
  | late x marks =>
    simp only [Copy.move]
    split_ifs
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => front rfl rfl rfl rfl rfl
    · exact still
  | engine y =>
    cases y with
    | enter j m e offset =>
      by_cases n : ∃ y, Next c.func j m y
      · rw [show Copy.move N X (.engine (.enter j m e offset)) c = _ from dif_pos n]
        have las : Leaves (fun r => Zero r.2.func ∧ r.2.func.known = c.func.known) (Copy.enter c j m n.choose.1 n.choose.2.1 n.choose.2.2 e offset) :=
          leaves_bind (leaves_true _) fun _ _ => ⟨⟨z.1, fun rid B a => by
            by_cases b : rid = n.choose.1
            · subst b
              cases (update_self n.choose.1 _ c.func.records).symm.trans a
              exact z.records _ n.choose.2.1 n.choose_spec.2.1
            · exact z.records _ _ ((update_of_ne b ..).symm.trans a)⟩, rfl⟩
        refine leaves_mono (both (enter_leaves h.inv n.choose_spec e offset) las) fun r hr => ?_
        obtain ⟨⟨i, mv, hid, -, -, fr, nm⟩, zr, kn⟩ := hr
        exact ⟨h.moves i mv nm (by rw [fr]) (by rw [fr]) (by rw [fr]), zr, ⟨funext mv.1, fun _ => kn, fun _ => by rw [hid]⟩, hid⟩
      · rw [show Copy.move N X (.engine (.enter j m e offset)) c = _ from dif_neg n]
        exact adv (.enter j m e offset) _ fun ⟨y, b, _⟩ => n ⟨y, b⟩
    | hash y => exact adv (.hash y) c.func.entry id
    | fix k => exact adv (.fix k) c.func.entry id
    | points => exact adv .points c.func.entry id
    | go i n => exact adv (.go i n) c.func.entry id
    | name rid e => exact adv (.name rid e) c.func.entry id
    | «show» rid places => exact adv (.show rid places) c.func.entry id
    | spoil rid => exact adv (.spoil rid) c.func.entry id
    | judge i n o => exact adv (.judge i n o) c.func.entry id

theorem move_own (g : Given X) {c : F.Copy C C'} (h : LateRight.Good X c) (z : Zero c.func) (m x) (hx : ∀ j o, x ≠ .start j (.inl o)) :
    @starMove (D.withTau F (tauS X c.func m)) p F C C' N X x (setH (hidS X c.func m) c) =
      (fun r => (r.1, setH (hidS X c.func m) r.2)) <$> Copy.move N X x c := by
  have other (y) : (fun r => (r.1, { setH (hidS X c.func m) c with func := r.2 })) <$>
      inner (@Over.adv (D.withTau F (tauS X c.func m)) p F C C' X y (setH (hidS X c.func m) c).func) =
      (fun r => (r.1, setH (hidS X c.func m) r.2)) <$> (fun r => (r.1, { c with func := r.2 })) <$> inner (adversary X.matching y c.func) := by
    rw [show (setH (hidS X c.func m) c).func = withHid (hidS X c.func m) c.func from rfl, adv_own g h.inv z, inner_map, Functor.map_map, Functor.map_map]; rfl
  have pass (j n out) : (setH (hidS X c.func m) c).pass j n out = c.pass j n out := by
    unfold Copy.pass
    rw [show (setH (hidS X c.func m) c).toFront = c.toFront from rfl, show (setH (hidS X c.func m) c).name = c.name from rfl]
    split
    · rename_i o rid _ hrid
      obtain ⟨o', -, e⟩ := h.named n rid hrid
      obtain ⟨B, hB, -⟩ := Option.map_eq_some_iff.1 e
      have k := (h.inv.records rid B hB).1
      rw [show (setH (hidS X c.func m) c).under rid = (setH (hidS X c.func m) c).func.streams B.req.prog rid from under_record hB, under_record hB,
        show o.others (C' := C') ((setH (hidS X c.func m) c).func.streams B.req.prog rid) = o.others (c.func.streams B.req.prog rid) from funext₃ (others_src (src_of k m rid)),
        show (setH (hidS X c.func m) c).standing n = c.standing n from funext (standing_hid k _ n)]
      rfl
    · rfl
  have enter (j n e offset) : Copy.move N X (.engine (.enter j n e offset)) (setH (hidS X c.func m) c) =
      (fun r => (r.1, setH (hidS X c.func m) r.2)) <$> Copy.move N X (.engine (.enter j n e offset)) c := by
    by_cases a : ∃ y, Next c.func j n y
    · rw [show Copy.move N X (.engine (.enter j n e offset)) c = _ from dif_pos a]
      exact (dif_pos a).trans (enter_own h.inv a.choose_spec.2.1 ..)
    · rw [show Copy.move N X (.engine (.enter j n e offset)) c = _ from dif_neg a]
      refine (dif_neg a).trans ?_
      have := adv_own g (h.inv.entry (put c.func.entry j n (some fun _ => ()))).1 ⟨z.1, z.2⟩ m (.enter j n e offset)
      refine (congrArg (fun x => _ <$> inner x) this).trans ?_
      rw [inner_map, Functor.map_map, Functor.map_map]; rfl
  generalize hidS X c.func m = t at *
  have a : (setH t c).toFront = c.toFront := rfl
  cases x with
  | hash y =>
    show (if c.desk.Answers y then _ else _) = _ <$> (if c.desk.Answers y then _ else _)
    split_ifs <;> simp only [Functor.map_map, map_pure]
  | key named short =>
    show Copy.move N X (.key named short) (setH t c) = _
    simp only [Copy.move]
    show (if c.desk.book.keyed then _ else _) = _
    split_ifs
    · rfl
    · rw [show (setH t c).func.store = c.func.store from rfl]
      generalize List.foldl _ c.func.store _ = st
      simp only [_root_.map_bind, map_pure]
      refine congrArg _ (funext fun k => ?_)
      cases k <;> rfl
  | draw j =>
    show Copy.move N X (.draw j) (setH t c) = _
    simp only [Copy.move]
    show (if c.desk.book.key = none then _ else _) = _
    split_ifs
    · rfl
    · rw [show (setH t c).func = withHid t c.func from rfl, user_hid _ (by intro _ _ _ h; cases h), inner_map, Functor.map_map, Functor.map_map]; rfl
  | start j x =>
    cases x with
    | inl o => exact absurd rfl (hx j o)
    | inr x => rfl
  | collect j n =>
    show Copy.move N X (.collect j n) (setH t c) = _
    have b : (setH t c).func.stand = c.func.stand := rfl
    simp only [Copy.move, a, b, pass]
    split
    · split_ifs
      · simp only [Functor.map_map]; rfl
      · rfl
    · rfl
  | fail j n =>
    show Copy.move N X (.fail j n) (setH t c) = _
    simp only [Copy.move, a]
    split
    · simp only [Functor.map_map]; rfl
    · rfl
  | late x marks =>
    show Copy.move N X (.late x marks) (setH t c) = _
    simp only [Copy.move, a]
    split_ifs
    · simp only [_root_.map_bind, map_pure]; rfl
    · rfl
  | engine y =>
    cases y
    case enter j n e offset => exact enter ..
    all_goals exact other _

/-! ## Starts -/
theorem start_zero {f : (F.setting C C').Func} (z : Zero f) (j x w) :
    Leaves (fun r => Zero r.2 ∧ r.2.known = f.known) (user X.profile (.start j x w) f) := by
  simp only [user]
  split
  · exact ⟨z, rfl⟩
  · split_ifs
    · refine leaves_bind (leaves_true _) fun rid _ => ?_
      show Zero (Prod.snd _) ∧ (Prod.snd _ : (F.setting C C').Func).known = _
      split_ifs
      · refine ⟨⟨z.1, fun rid' B a => ?_⟩, rfl⟩
        by_cases b : rid' = rid
        · subst b
          cases (update_self rid' _ f.records).symm.trans a
          rcases e : f.records rid' with _ | B₀
          exacts [z.1, z.records _ B₀ e]
        · exact z.records _ _ ((update_of_ne b ..).symm.trans a)
      · exact ⟨⟨z.1, z.2⟩, rfl⟩
    · exact ⟨z, rfl⟩
/-- The stream of a new name, and the values that it shows. -/
theorem fresh_name {γ : Type} {f f' : (F.setting C C').Func} {rid} (i : Inv X f) (none' : f.records rid = none) {k} (hk : f.known = some k)
    (hk' : f'.known = some k) (hid : f'.hid = f.hid) (off : ∀ rid', rid' ≠ rid → inputs f' rid' = inputs f rid')
    (Ψ : Hid F → (F.Dg → F.Values) → F.Relay C C' γ) :
    (sample (unif (Cells F)) >>= fun m => sample (unif (F.Sources × F.Values)) >>= fun a => Ψ (update (hidS X f m) rid a) (tauS X f m)).Same
      (sample (unif (F.Sources × F.Values)) >>= fun a => sample (unif (Cells F)) >>= fun m =>
        Ψ (hidS X (withHid (update f'.hid rid a) f') m) (tauS X (withHid (update f'.hid rid a) f') m)) := by
  let l := Lo X f' rid
  let κ (y : F.Spot) := ∑ U ∈ univ.erase C', (knownAt X k (inputs f' rid) rid U).2 y
  let e : Cells F × F.Sources × F.Values ≃ Cells F × F.Sources × F.Values :=
    ⟨fun x => (update x.1 rid (fun y => if l y then x.2.2 y else (x.1 rid).1 y, fun y => if l y then (x.1 rid).1 y else (x.1 rid).2 y),
      x.2.1, fun y => if l y then -(x.1 rid).2 y - κ y else x.2.2 y),
    fun x => (update x.1 rid (fun y => if l y then (x.1 rid).2 y else (x.1 rid).1 y, fun y => if l y then -x.2.2 y - κ y else (x.1 rid).2 y),
      x.2.1, fun y => if l y then (x.1 rid).1 y else x.2.2 y),
    fun x => by
      refine Prod.ext (funext fun r => ?_) (Prod.ext rfl (funext fun y => ?_))
      · by_cases a : r = rid
        · subst a; refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;> by_cases b : l y <;> simp [b]
        · simp [a]
      · by_cases b : l y <;> simp [b],
    fun x => by
      refine Prod.ext (funext fun r => ?_) (Prod.ext rfl (funext fun y => ?_))
      · by_cases a : r = rid
        · subst a; refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;> by_cases b : l y <;> simp [b]
        · simp [a]
      · by_cases b : l y <;> simp [b]⟩
  have lo (rid') (a : rid' ≠ rid) (t) : Lo X (withHid t f') rid' = Lo X f rid' := by unfold Lo; rw [← off rid' a]
  have sw (t rid' U) : allAt X (withHid t f') rid' U = if U = C' then t rid' else knownAt X k (inputs f' rid') rid' U := by
    rw [allAt, show (withHid t f').known = some k from hk']; rfl
  refine .trans ?_ (Prog.Same.sample_swap _ _ _)
  refine (Prog.Same.sample_pair _ _ _).trans (.trans ?_ (Prog.Same.sample_pair _ _ _).symm)
  rw [← unif_prod]
  refine .trans (.of_eq (congrArg _ (funext fun x => ?_))) (Prog.Same.sample_unif_equiv e _)
  congr 1 <;> funext rid' <;> by_cases a : rid' = rid
  · subst a
    refine (update_self ..).trans (Prod.ext (by simp [hidS, e]) (funext fun y => ?_))
    show _ = if l y then _ else _
    by_cases b : l y <;> simp [b, e]
  · simp only [hidS, update_of_ne a, lo _ a, e, Equiv.coe_fn_mk, hid]
  · subst a
    funext y
    rw [tauS, if_neg (lo_none none' y)]
    show _ = if l y then _ else _
    by_cases b : l y
    · rw [if_pos b, ← add_sum_erase _ _ (mem_univ C'), sw, if_pos rfl, sum_congr rfl fun U hU => by rw [sw, if_neg (ne_of_mem_erase hU)]]
      simp [b, e, κ]
    · simp [b, e]
  · funext y
    simp only [tauS, lo _ a, e, Equiv.coe_fn_mk, update_of_ne a, sw, hid, off _ a]
    simp only [allAt, hk, Option.getD_some]
theorem step_start' {c : F.Copy C C'} (h : LateRight.Good X c) (j o) (before : F.Relay C C' Unit) (s' : F.Front) (name : F.Dg → ℕ → Option F.Dg) :
    (sample (unif (Cells F)) >>= fun m => (fun r => (r.1, r.2, tauS X c.func m)) <$> ((setH (hidS X c.func m) c).start X j (.inl o) >>= fun r => match r with
      | (none, f) => pure (none, { c with func := f })
      | (some b, f) => before >>= fun _ => (some b, ·) <$> Copy.make ⟨s', f, name b.1⟩ o b.1)).Same
    ((c.start X j (.inl o) >>= fun r => match r with
      | (none, f) => pure (none, { c with func := f })
      | (some b, f) => before >>= fun _ => (some b, ·) <$> Copy.make ⟨s', f, name b.1⟩ o b.1) >>= later X) := by
  have e (t : Hid F) : user X.profile (.start j (.inl o) 0) (setH t c).func =
      (fun r => (r.1, withHid t r.2)) <$> user X.profile (.start j (.inl o) 0) c.func := user_hid _ (by intro _ _ _ h; cases h) _ _
  simp only [Copy.start, e, inner_map, bind_assoc, bind_map_left, pure_bind, _root_.map_bind]
  refine (Prog.Same.sample_comm _ _ _).trans (same_right (leaves_inner (both (both (start_kept h.inv j o 0) (start_counted c.func j o 0))
    (show Leaves (fun r => r.2.known = c.func.known) _ from by
      simp only [user]
      (repeat' split) <;> first | rfl | exact leaves_bind (leaves_true _) fun _ _ => by show (Prod.snd _ : (F.setting C C').Func).known = _; split_ifs <;> rfl))) ?_)
  rintro ⟨_ | b, f⟩ ⟨⟨st, ct⟩, kn⟩ <;> dsimp only at kn ⊢
  · have r : f.records = c.func.records := st.2.2
    have sd : Steady c.func f := ⟨by unfold inputs; rw [r], fun _ => kn, fun _ => by rw [show f.hid = _ from st.2.1]⟩
    refine (Prog.Same.right _ fun m => Prog.Same.sample_const _ _).trans (.trans ?_ (Prog.Same.sample_const _ _).symm)
    exact plain' h.inv (S := fun m => pure (none, { c with func := withHid (hidS X c.func m) f })) (K := pure (none, { c with func := f }))
      (fun _ => rfl) ⟨sd, st.2.1⟩
  · have ins := (good_start (N := ⟨0, 0⟩) h st ct (.inl ⟨rfl, rfl⟩)).2
    let K (f : (F.setting C C').Func) : F.Relay C C' (Option (F.Dg × ℕ) × F.Copy C C') :=
      before >>= fun _ => (some b, ·) <$> Copy.make ⟨s', f, name b.1⟩ o b.1
    have go {f : (F.setting C C').Func} (i : Inv X f) : (sample (unif (Cells F)) >>= fun m => (fun r => (r.1, r.2, tauS X f m)) <$>
        K (withHid (hidS X f m) f)).Same (K f >>= later X) := by
      refine settle' i (fun m => .of_eq ?_) (leaves_bind (leaves_true _) fun _ _ => leaves_map (leaves_mono
        (make_steady (c := ⟨s', f, name b.1⟩) i o b.1) fun c' ⟨t, a, d⟩ => a ▸ ⟨rfl, fun _ => rfl, d⟩))
      simp only [K, _root_.map_bind, Functor.map_map]
      refine congrArg _ (funext fun _ => ?_)
      exact (congrArg _ (make_own (c := ⟨s', f, name b.1⟩) i m o b.1)).trans (Functor.map_map ..)
    have i : Inv X f := st.1
    obtain ⟨B, hB⟩ : ∃ B, f.records b.1 = some B := by
      have := congrFun ins b.1; rw [update_self] at this
      exact (Option.map_eq_some_iff.1 this).imp fun _ a => a.1
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (i.records _ _ hB).1
    by_cases new : c.func.records b.1 = none
    · simp only [show ∀ t, (setH t c).func.records = c.func.records from fun _ => rfl, if_pos new]
      refine .trans (.trans (.of_eq ?_) (fresh_name (f' := f) h.inv new (kn ▸ hk) hk st.2.1 (fun rid a => by rw [ins, update_of_ne a])
        fun t τ => (fun r => (r.1, r.2, τ)) <$> K (withHid t f))) (Prog.Same.right _ fun a => (go (i.hid _)).trans (.of_eq ?_))
      · simp only [K, _root_.map_bind]
      · simp only [K, bind_assoc]
    · simp only [show ∀ t, (setH t c).func.records = c.func.records from fun _ => rfl, if_neg new]
      have sd : Steady c.func f := ⟨by
        rw [ins]
        rcases ct.2.2.2.2.2 with a | a
        · exact absurd (by simpa [inputs] using a) new
        · rw [← a, update_eq_self], fun _ => kn, fun _ => by rw [show f.hid = _ from st.2.1]⟩
      refine (Prog.Same.right _ fun m => Prog.Same.sample_const _ _).trans (.trans ?_ (Prog.Same.sample_const _ _).symm)
      refine .trans (.of_eq ?_) ((go i).trans (.of_eq ?_))
      · simp only [K, _root_.map_bind, sd.tau h.inv, sd.hid st.2.1]
      · simp only [K, bind_assoc]

theorem step_own (g : Given X) {c : F.Copy C C'} (h : LateRight.Good X c) (z : Zero c.func) (x) :
    (sample (unif (Cells F)) >>= fun m => (fun r => (r.1, r.2, tauS X c.func m)) <$>
      @starMove (D.withTau F (tauS X c.func m)) p F C C' N X x (setH (hidS X c.func m) c)).Same (Copy.move N X x c >>= later X) := by
  by_cases hx : ∃ j o, x = .start j (.inl o)
  on_goal 2 =>
    have hx j o : x ≠ .start j (.inl o) := fun e => hx ⟨j, o, e⟩
    exact plain' h.inv (fun m => move_own g h z m x hx) (leaves_mono (move_calm g h z x hx) fun _ a => a.2.2)
  obtain ⟨j, o, rfl⟩ := hx
  have a (t) : (setH t c).toFront = c.toFront := rfl
  show (sample _ >>= fun m => _ <$> Copy.move N X (.start j (.inl o)) (setH (hidS X c.func m) c)).Same _
  by_cases hj : j ∈ p.signers o.crew
  · cases hs : c.join N C j o with
    | none =>
      simp only [Copy.move, if_pos hj, a, hs]
      exact plain' h.inv (K := pure (none, c)) (fun _ => rfl) ⟨.refl _, rfl⟩
    | some s' =>
      refine .trans (.of_eq ?_) ((step_start' h j o (do
        if o ∉ c.orders then ideal' (.propose (c.request o))
        let _ ← ideal' (.act (c.number o) (.join j))) s' fun rid => update c.name (c.number o) (some rid)).trans (.of_eq ?_))
      · refine congrArg _ (funext fun m => congrArg _ ?_)
        simp only [Copy.move, if_pos hj, a, hs]
        refine congrArg _ (funext ?_)
        rintro ⟨_ | b, f⟩
        · rfl
        · dsimp only
          split_ifs <;> simp only [bind_assoc, pure_bind] <;> rfl
      · congr 1
        simp only [Copy.move, if_pos hj, hs]
        refine congrArg _ (funext ?_)
        rintro ⟨_ | b, f⟩
        · rfl
        · dsimp only
          split_ifs <;> simp only [bind_assoc, pure_bind]
  · refine .trans (.of_eq ?_) ((step_start' h j o (pure ()) c.toFront fun _ => c.name).trans (.of_eq ?_))
    · refine congrArg _ (funext fun m => congrArg _ ?_)
      simp only [Copy.move, if_neg hj]
      refine congrArg _ (funext ?_)
      rintro ⟨_ | b, f⟩ <;> rfl
    · congr 1
      simp only [Copy.move, if_neg hj]
      refine congrArg _ (funext ?_)
      rintro ⟨_ | b, f⟩ <;> rfl

theorem keeps_own (g : Given X) {c : F.Copy C C'} (h : LateRight.Good X c) (z : Zero c.func) (x) :
    Leaves (fun r => LateRight.Good X r.2 ∧ Zero r.2.func) (Copy.move N X x c) := by
  by_cases hx : ∃ j o, x = .start j (.inl o)
  on_goal 2 => exact leaves_mono (move_calm g h z x fun j o e => hx ⟨j, o, e⟩) fun _ a => ⟨a.1, a.2.1⟩
  obtain ⟨j, o, rfl⟩ := hx
  have st : Leaves (fun r => ∃ f t, r.2 = withHid t f ∧ Started X c.func o (r.1, f) ∧ Counted c.func j o (r.1, f) ∧ Zero f) (c.start X j (.inl o)) := by
    refine leaves_bind (leaves_inner (both (both (start_kept h.inv j o 0) (start_counted c.func j o 0)) (start_zero z ..))) ?_
    rintro ⟨b, f⟩ ⟨⟨x, y⟩, w, -⟩
    refine fun a => ⟨f, ?_⟩
    show ∃ t, Prod.snd _ = _ ∧ _
    rcases b with _ | b <;> dsimp only
    · exact ⟨f.hid, rfl, x, y, w⟩
    · split_ifs
      exacts [⟨_, rfl, x, y, w⟩, ⟨f.hid, rfl, x, y, w⟩]
  have no {f t} (x : Started X c.func o (none, f)) (y : Counted c.func j o (none, f)) (w : Zero f) :
      LateRight.Good X { c with func := withHid t f } ∧ Zero (withHid t f) := by
    have r : f.records = c.func.records := x.2.2
    refine ⟨LateRight.Good.hid (c := { c with func := f }) ⟨x.1, fun n rid e => r ▸ h.named n rid e, h.salts.trans y.1.symm, fun i m n e => ?_,
      fun i m n e => ?_⟩ t, w.1, w.2⟩
    · rw [show f.count = _ from y.1]; exact (h.fresh i m n e).imp_right fun a => ⟨a.1, y.2.1 i a.2⟩
    · obtain ⟨o', a, d⟩ := h.runs i m n e
      refine ⟨o', a, ?_⟩
      show On f o' (f.stand i m)
      rw [show f.stand = _ from y.2.2]
      exact d.mono (fun _ => by rw [r]; exact id) fun rid => (born_same r rid).2
  have yes {b f t s' name} (x : Started X c.func o (some b, f)) (y : Counted c.func j o (some b, f)) (w : Zero f)
      (hs : s' = c.toFront ∧ name = c.name ∨ c.join N C j o = some s' ∧ name = update c.name (c.number o) (some b.1)) :
      Leaves (fun r => LateRight.Good X r.2 ∧ Zero r.2.func) ((some b, ·) <$> Copy.make ⟨s', withHid t f, name⟩ o b.1) :=
    leaves_map (leaves_mono (make_leaves _ o b.1) fun c' e => by rw [e]; exact ⟨((good_start h x y hs).1.hid t).hid _, w.1, w.2⟩)
  by_cases hj : j ∈ p.signers o.crew
  · simp only [Copy.move, if_pos hj]
    split
    · exact ⟨h, z⟩
    · rename_i s' hs
      refine leaves_bind st ?_
      rintro ⟨_ | b, _⟩ ⟨f, t, rfl, x, y, w⟩
      · exact no x y w
      · dsimp only
        split_ifs
        · exact leaves_bind (leaves_true _) fun _ _ => yes x y w (.inr ⟨hs, rfl⟩)
        · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => yes x y w (.inr ⟨hs, rfl⟩)
  · simp only [Copy.move, if_neg hj]
    refine leaves_bind st ?_
    rintro ⟨_ | b, _⟩ ⟨f, t, rfl, x, y, w⟩
    exacts [no x y w, yes x y w (.inl ⟨rfl, rfl⟩)]

end MoulinCores.Run.TauRight
