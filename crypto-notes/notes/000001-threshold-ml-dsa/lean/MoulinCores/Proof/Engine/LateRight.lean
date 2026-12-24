import MoulinCores.Proof.Engine.LateRightSteps

/-! # The translator's own streams may be drawn late -/
noncomputable section
namespace MoulinCores.Run.LateRight
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Unread
open scoped ENNReal

/-! ## Results that can occur, and late draws of hosts -/
section Tools
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Each result that can occur under any host meets `P`. -/
def Ends (P : α → Prop) (x : Prog Q R α) : Prop := ∀ (σ : Type) (h : (z : Q) → σ → PMF (R z × σ)) (s : σ), ∀ r ∈ (lawWith h x s).support, P r.1
theorem Ends.of {P : α → Prop} {x : Prog Q R α} (h : Leaves P x) : Ends P x := fun _ _ s => lawWith_leaves h s
theorem Ends.bind {P : α → Prop} {P' : β → Prop} {x : Prog Q R α} {f : α → Prog Q R β} (h : Ends P x) (h' : ∀ a, P a → Ends P' (f a)) :
    Ends P' (x >>= f) := fun σ g s r hr => let ⟨y, a, b⟩ := mem_lawWith_seq.1 hr; h' y.1 (h σ g s y a) σ g y.2 r b
theorem Ends.sample {P : α → Prop} {l : PMF α} (h : ∀ a ∈ l.support, P a) : Ends P (sample l : Prog Q R α) := fun _ _ _ r hr =>
  h r.1 (mem_lawWith_sample.1 hr).1
theorem Ends.serve {P : α → Prop} {x : Prog Q R α} (h : Ends P x) (k : (z : Q) → σ → Prog Q' R' (R z × σ)) (s : σ) :
    Ends (fun r => P r.1) (x.serve k s) := fun τ g t r hr => by
  rw [lawWith_serve, PMF.mem_support_map_iff] at hr
  obtain ⟨y, a, rfl⟩ := hr
  exact h _ (under g k) (s, t) y a
theorem under_fill {E : (x : Q) → σ → PMF (R x × σ)} {L : (x : Q) → τ → PMF (R x × τ)} (fill : τ → PMF σ) (Inv : τ → Prop)
    (keeps : ∀ x u, Inv u → ∀ r ∈ (L x u).support, Inv r.2)
    (step : ∀ x u, Inv u → (fill u).bind (E x) = (L x u).bind fun r => (fill r.2).map (r.1, ·)) (D : Prog Q R α) :
    ∀ u, Inv u → ((fill u).bind fun s => (lawWith E D s).map Prod.fst) = (lawWith L D u).map Prod.fst := by
  induction D with
  | ret a => intro u _; simp [lawWith, PMF.pure_map]
  | draw d k ih =>
    intro u hu
    simp only [lawWith, PMF.map_bind]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun b => ih b u hu)
  | ask x k ih =>
    intro u hu
    simp only [lawWith, PMF.map_bind]
    rw [← PMF.bind_bind, step x u hu, PMF.bind_bind]
    refine bind_congr_support _ fun r hr => ?_
    rw [PMF.bind_map]; exact ih r.1 r.2 (keeps x u hu r hr)
theorem grows {Z : Type} {V : Z → Type} (μ : (z : Z) → PMF (V z)) (x : Prog Z V α) {T : (z : Z) → Option (V z)} {z v} (h : T z = some v) :
    ∀ r ∈ (lawWith (ro μ) x T).support, r.2 z = some v :=
  lawWith_inv (Inv := fun T : (z : Z) → Option (V z) => T z = some v) (fun y T e r hr => by
    obtain ⟨a, b⟩ := mem_ro μ hr
    rw [a]
    by_cases c : z = y
    · subst c; rw [update_self, b v e]
    · rw [update_of_ne c, e]) x h
end Tools

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {β : Type}
/-- A run that has passed lies on a born name. -/
def Passed (c : F.Copy C C') : Prop := ∀ j m n out rid, c.runs j m = some n → c.func.stand j m = .passed out → c.name n = some rid →
  Unread.Born c.func rid

theorem dealt_off (o : F.Order) {t t' : F.Streams} (h : ∀ U, U ≠ C' → t U = t' U) (a e g) :
    (o.dealt (C' := C') t a e).bad g = (o.dealt (C' := C') t' a e).bad g ∧
    ∀ d ∈ (o.dealt (C' := C') t a e).bad g, (o.dealt (C' := C') t a e).bits g d = (o.dealt (C' := C') t' a e).bits g d := by
  unfold Order.dealt
  dsimp only
  split_ifs
  · refine ⟨rfl, fun d hd => ?_⟩
    have s {γ : Type} [AddCommMonoid γ] (k : F.Sources × F.Values → γ) :
        ∑ U : Sets p.Party p.f with o.dealer (a, g, d) ∉ U.1, k (t U) = ∑ U : Sets p.Party p.f with o.dealer (a, g, d) ∉ U.1, k (t' U) :=
      sum_congr rfl fun U hU => by rw [h U fun e => (mem_filter.1 hU).2 (e ▸ (mem_filter.1 hd).2)]
    dsimp only
    simp only [s (·.1.xi (a, g, d)), fun i => s (·.2 (.input (a, g, d) (.inl i)))]
  · exact ⟨rfl, fun _ _ => rfl⟩
theorem merge_congr {e : Engine} {D D' : Fin e.groups → e.Dealt}
    (h : ∀ g, (D g).bad g = (D' g).bad g ∧ ∀ d ∈ (D g).bad g, (D g).bits g d = (D' g).bits g d) :
    (⟨fun g => (D g).bad g, fun g => (D g).few g, fun g d => if d ∈ (D g).bad g then (D g).bits g d else 0⟩ : e.Dealt) =
      ⟨fun g => (D' g).bad g, fun g => (D' g).few g, fun g d => if d ∈ (D' g).bad g then (D' g).bits g d else 0⟩ := by
  congr 1
  · exact funext fun g => (h g).1
  · refine funext₂ fun g d => ?_
    by_cases x : d ∈ (D g).bad g
    · rw [if_pos x, if_pos ((h g).1 ▸ x), (h g).2 d x]
    · rw [if_neg x, if_neg ((h g).1 ▸ x)]
/-- The bits that stand read no hidden stream. -/
theorem standing_hid {c : F.Copy C C'} (h : c.func.known.isSome) (t n a) : (setH t c).standing n a = c.standing n a := by
  have e (y g) : ((setH t c).entered y).bad g = (c.entered y).bad g ∧
      ∀ d ∈ ((setH t c).entered y).bad g, ((setH t c).entered y).bits g d = (c.entered y).bits g d := by
    unfold Copy.entered
    rw [show (setH t c).orders = c.orders from rfl, show (setH t c).name = c.name from rfl]
    split
    · split_ifs
      · exact dealt_off _ (under_off h t _) _ _ g
      · exact ⟨rfl, fun _ _ => rfl⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  exact merge_congr (D := fun g => (setH t c).entered ((c.desk.book.requests[n]?.map fun r => (r.blockAt n a (F.home g)).1).getD 0))
    (D' := fun g => c.entered ((c.desk.book.requests[n]?.map fun r => (r.blockAt n a (F.home g)).1).getD 0)) fun g => e _ g

/-! ## One move -/
theorem step_start {c} (h : Inv X (c : F.Copy C C').func) (j o) (before : F.Relay C C' Unit) (s' : F.Front) (name : F.Dg → ℕ → Option F.Dg) :
    (sample (fill c) >>= fun c => c.start X j (.inl o) >>= fun r => match r with
      | (none, f) => pure (none, { c with func := f })
      | (some b, f) => before >>= fun _ => (some b, ·) <$> Copy.make ⟨s', f, name b.1⟩ o b.1).Same
    ((inner (user X.profile (.start j (.inl o) 0) c.func) >>= fun r => match (r : Option (F.Dg × ℕ) × _) with
      | (none, f) => pure (none, { c with func := f })
      | (some b, f) => before >>= fun _ => sample (atJoin f o b.1) >>= fun f => (some b, ·) <$> Copy.make ⟨s', f, name b.1⟩ o b.1) >>= after) := by
  refine (Prog.Same.sample_map _ _ _).trans ?_
  have e (t : Hid F) : user X.profile (.start j (.inl o) 0) (setH t c).func =
      (fun r => (r.1, withHid t r.2)) <$> user X.profile (.start j (.inl o) 0) c.func := user_hid _ (by intro _ _ _ h; cases h) _ _
  simp only [Copy.start, e, inner_map, bind_assoc, bind_map_left, pure_bind]
  refine (Prog.Same.sample_comm _ _ _).trans (same_right (leaves_inner (start_kept h j o 0)) ?_)
  rintro ⟨_ | b, f⟩ st <;> dsimp only
  · refine (Prog.Same.right _ fun m => Prog.Same.sample_const _ _).trans ?_
    refine settle (pure (none, { c with func := f })) (fun m => setH (mix c.func m)) fun m => ?_
    have r : f.records = c.func.records := st.2.2
    show setH _ _ = setH (mix f m) _
    rw [mix_congr (f' := f) st.2.1 fun rid => by unfold Open; rw [born_same r, r]]
  · exact step_make st before s' (name b.1)

theorem step (g : Given X) {c : F.Copy C C'} (h : Inv X c.func) (pa : Passed c) (x) :
    (sample (fill c) >>= starMove N X x).Same (lateMove N X x c >>= after) := by
  have still : c.func.hid = c.func.hid ∧ ∀ rid, Open c.func rid ↔ Open c.func rid := ⟨rfl, fun _ => .rfl⟩
  have adv (z) (f) (hf : Inv X f) (hz : ¬ FirstTerms f z) (e : f.hid = c.func.hid ∧ f.records = c.func.records) : Leaves
      (fun r : Adv.Ans _ z × F.Copy C C' => r.2.func.hid = c.func.hid ∧ ∀ rid, Open r.2.func rid ↔ Open c.func rid)
      ((fun r => (r.1, { c with func := r.2 })) <$> inner (adversary X.matching z f)) :=
    leaves_map (leaves_inner (leaves_mono (adversary_moves g hf z hz) fun r hr => ⟨hr.1.2.1.trans e.1, fun rid =>
      (open_kept hr.1 hr.2 rid).trans (by unfold Open; rw [born_same e.2, e.2])⟩))
  have other (z) (hz : ¬ FirstTerms c.func z) : (sample (fill c) >>= fun c : F.Copy C C' =>
      (fun r => (r.1, { c with func := r.2 })) <$> inner (Over.adv X z c.func)).Same
      (((fun r => (r.1, { c with func := r.2 })) <$> inner (Over.adv X z c.func)) >>= after) :=
    plain _ (fun t ht => by
      rw [show (setH t c).func = withHid t c.func from rfl, adv_hid g h ht z hz, inner_map, Functor.map_map, Functor.map_map]; rfl)
      (leaves_map (leaves_inner (leaves_mono (adv_moves g h z hz) fun r hr => ⟨hr.1.2.1, open_kept hr.1 hr.2⟩)))
  have base (x) (hx : ∀ z, x ≠ .engine z) : starMove N X x = Copy.move N X x := by cases x <;> first | rfl | exact absurd rfl (hx _)
  cases x
  case hash z =>
    rw [base _ (by intro _ h; cases h)]
    refine plain (Copy.move N X (.hash z) c) (fun t _ => ?_) ?_ <;> simp only [Copy.move]
    · show (if c.desk.Answers z then _ else _) = _
      split_ifs <;> simp only [Functor.map_map, map_pure]
    · split_ifs
      exacts [leaves_map (leaves_all _ fun _ => still), still]
  case key named short =>
    rw [base _ (by intro _ h; cases h)]
    refine plain (Copy.move N X (.key named short) c) (fun t _ => ?_) ?_ <;> simp only [Copy.move]
    · show (if c.desk.book.keyed then _ else _) = _
      split_ifs
      · rfl
      · rw [show (setH t c).func.store = c.func.store from rfl]
        generalize List.foldl _ c.func.store _ = st
        simp only [_root_.map_bind, map_pure]
        refine congrArg _ (funext fun k => ?_)
        cases k <;> rfl
    · generalize List.foldl _ c.func.store _ = st
      split_ifs
      · exact still
      · refine leaves_bind (leaves_true _) fun k _ => ?_
        cases k <;> exact still
  case draw j =>
    rw [base _ (by intro _ h; cases h)]
    refine plain (Copy.move N X (.draw j) c) (fun t _ => ?_) ?_ <;> simp only [Copy.move]
    · show (if c.desk.book.key = none then _ else _) = _
      split_ifs
      · rfl
      · rw [show (setH t c).func = withHid t c.func from rfl, user_hid _ (by intro _ _ _ h; cases h), inner_map, Functor.map_map, Functor.map_map]; rfl
    · split_ifs
      · exact still
      · refine leaves_map (leaves_inner ?_)
        simp only [user]
        split_ifs
        exacts [leaves_map (leaves_all _ fun _ => still), still]
  case start j x =>
    rw [base _ (by intro _ h; cases h)]
    cases x with
    | inr x => exact plain (pure (none, c)) (fun _ _ => rfl) still
    | inl o =>
      by_cases hj : j ∈ p.signers o.crew
      · cases hs : c.join N C j o with
        | none =>
          have e (c' : F.Copy C C') (a : c'.toFront = c.toFront) : Copy.move N X (.start j (.inl o)) c' = pure (none, c') := by
            simp only [Copy.move, if_pos hj, a, hs]
          have e' : lateMove N X (.start j (.inl o)) c = pure (none, c) := by simp only [lateMove, if_pos hj, hs, Option.elim]
          rw [e']; exact plain _ (fun t _ => e _ rfl) still
        | some s' =>
          refine .trans (.trans (Prog.Same.sample_map _ _ _) (.trans (.of_eq ?_) (Prog.Same.sample_map _ _ _).symm)) (.trans (step_start h j o (do
            if o ∉ c.orders then ideal' (.propose (c.request o))
            let _ ← ideal' (.act (c.number o) (.join j))) s' fun rid => update c.name (c.number o) (some rid)) (.of_eq ?_))
          · refine congrArg _ (funext fun m => ?_)
            have a : (setH (mix c.func m) c).toFront = c.toFront := rfl
            simp only [Copy.move, if_pos hj, a, hs]
            refine congrArg _ (funext ?_)
            rintro ⟨_ | b, f⟩
            · rfl
            · dsimp only
              split_ifs <;> simp only [bind_assoc, pure_bind] <;> rfl
          · simp only [lateMove, if_pos hj, hs, Option.elim]; rfl
      · refine .trans (.trans (Prog.Same.sample_map _ _ _) (.trans (.of_eq ?_) (Prog.Same.sample_map _ _ _).symm))
          (.trans (step_start h j o (pure ()) c.toFront fun _ => c.name) (.of_eq ?_))
        · refine congrArg _ (funext fun m => ?_)
          simp only [Copy.move, if_neg hj]
          refine congrArg _ (funext ?_)
          rintro ⟨_ | b, f⟩ <;> rfl
        · simp only [lateMove, if_neg hj]; rfl
  case collect j m =>
    rw [base _ (by intro _ h; cases h)]
    refine plain (Copy.move N X (.collect j m) c) (fun t ht => ?_) ?_
    · have a : (setH t c).toFront = c.toFront := rfl
      have b : (setH t c).func.stand = c.func.stand := rfl
      simp only [Copy.move, a, b]
      split
      · rename_i n r out hr hs
        have hn : c.runs j m = some n := by
          obtain ⟨n', x, y⟩ := Option.bind_eq_some_iff.1 hr
          obtain ⟨_, -, y⟩ := Option.map_eq_some_iff.1 y
          cases y; exact x
        have e : (setH t c).pass j n out = c.pass j n out := by
          unfold Copy.pass
          rw [a, show (setH t c).name = c.name from rfl]
          split
          · rename_i o rid _ hrid
            obtain ⟨B, -, hB, -⟩ := pa j m n out rid hn hs hrid
            rw [under_born (ht rid (pa j m n out rid hn hs hrid)),
              show (setH t c).standing n = c.standing n from funext (standing_hid (h.records rid B hB).1 t n)]
            rfl
          · rfl
        rw [e]
        split_ifs
        · simp only [Functor.map_map]; rfl
        · rfl
      · rfl
    · simp only [Copy.move]
      split
      · split_ifs
        exacts [leaves_map (leaves_all _ fun _ => still), still]
      · exact still
  case fail j m =>
    rw [base _ (by intro _ h; cases h)]
    refine plain (Copy.move N X (.fail j m) c) (fun t _ => ?_) ?_
    · have a : (setH t c).toFront = c.toFront := rfl
      simp only [Copy.move, a]
      split
      · simp only [Functor.map_map]; rfl
      · rfl
    · simp only [Copy.move]
      split
      exacts [leaves_map (leaves_all _ fun _ => still), still]
  case late x marks =>
    rw [base _ (by intro _ h; cases h)]
    refine plain (Copy.move N X (.late x marks) c) (fun t _ => ?_) ?_
    · have a : (setH t c).toFront = c.toFront := rfl
      simp only [Copy.move, a]
      split_ifs
      · simp only [_root_.map_bind, map_pure]; rfl
      · rfl
    · simp only [Copy.move]
      split_ifs
      · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => still
      · exact still
  case engine z =>
    cases z with
    | enter j m e offset =>
      rw [show starMove N X (.engine (.enter j m e offset)) = Copy.move N X (.engine (.enter j m e offset)) from rfl]
      have a (t : Hid F) : Copy.move N X (.engine (.enter j m e offset)) (setH t c) = if n : ∃ y, Next c.func j m y then
          Copy.enter (setH t c) j m n.choose.1 n.choose.2.1 n.choose.2.2 e offset else (fun r => (r.1, { setH t c with func := r.2 })) <$>
            inner (adversary X.matching (.enter j m e offset) (withHid t { c.func with entry := put c.func.entry j m (some fun _ => ()) })) := rfl
      by_cases n : ∃ y, Next c.func j m y
      · refine .trans (.trans (Prog.Same.sample_map _ _ _) (.trans (.of_eq ?_) (Prog.Same.sample_map _ _ _).symm))
          (.trans (step_enter h n.choose_spec e offset) (.of_eq ?_))
        · simp only [a, dif_pos n]
        · simp only [lateMove, dif_pos n]
      · have hz : ¬ FirstTerms { c.func with entry := put c.func.entry j m (some fun _ => ()) } (.enter j m e offset) := fun ⟨y, b, _⟩ => n ⟨y, b⟩
        have b : lateMove N X (.engine (.enter j m e offset)) c = (fun r => (r.1, { c with func := r.2 })) <$>
            inner (adversary X.matching (.enter j m e offset) { c.func with entry := put c.func.entry j m (some fun _ => ()) }) := by
          simp only [lateMove, dif_neg n]; exact dif_neg n
        rw [b]
        refine plain _ (fun t ht => ?_) (adv _ _ (h.entry _).1 hz ⟨rfl, rfl⟩)
        rw [a, dif_neg n, adversary_hid g (h.entry (put c.func.entry j m (some fun _ => ()))).1 ht _ hz nofun, inner_map, Functor.map_map, Functor.map_map]; rfl
    | hash z => exact other _ id
    | fix k => exact other _ id
    | points => exact other _ id
    | go i n => exact other _ id
    | name rid e => exact other _ id
    | «show» rid places => exact other _ id
    | spoil rid => exact other _ id
    | judge i n o => exact other _ id

/-! ## The invariant is kept -/
abbrev inputs (f : (F.setting C C').Func) (rid : F.Dg) := (f.records rid).map (·.x)
theorem Good.hid {c : F.Copy C C'} (h : Good X c) (t) : Good X (setH t c) := ⟨h.inv.hid t, h.named, h.salts, h.fresh, h.runs⟩
theorem Good.front {c c' : F.Copy C C'} (h : Good X c) (f : c'.func = c.func) (name : c'.name = c.name) (orders : c'.orders = c.orders)
    (salts : c'.salts = c.salts) (runs : c'.runs = c.runs) : Good X c' ∧ inputs c'.func = inputs c.func :=
  ⟨h.moves (f ▸ h.inv) (f ▸ .refl _) name orders salts runs, by rw [f]⟩
theorem keeps (g : Given X) {c : F.Copy C C'} (h : Good X c) (x) (hx : ∀ j o, x ≠ .start j (.inl o)) :
    Ends (fun r => Good X r.2 ∧ inputs r.2.func = inputs c.func) (lateMove N X x c) := by
  have still : Good X c ∧ inputs c.func = inputs c.func := ⟨h, rfl⟩
  have adv (z) (t) (hz : ¬ FirstTerms { c.func with entry := t } z) : Leaves
      (fun r : Adv.Ans _ z × F.Copy C C' => Good X r.2 ∧ inputs r.2.func = inputs c.func)
      ((fun r => (r.1, { c with func := r.2 })) <$> inner (adversary X.matching z { c.func with entry := t })) :=
    leaves_map (leaves_inner (leaves_mono (adversary_moves g (h.inv.entry t).1 z hz) fun r hr =>
      ⟨h.moves hr.1.1 ⟨hr.2.1, hr.2.2, hr.2.3, hr.2.4, hr.2.5⟩ rfl rfl rfl rfl, funext hr.2.1⟩))
  have star (z) (hz : ¬ FirstTerms c.func z) : Leaves (fun r : Adv.Ans _ z × F.Copy C C' => Good X r.2 ∧ inputs r.2.func = inputs c.func)
      ((fun r => (r.1, { c with func := r.2 })) <$> inner (Over.adv X z c.func)) :=
    leaves_map (leaves_inner (leaves_mono (adv_moves g h.inv z hz) fun r hr => ⟨h.moves hr.1.1 hr.2 rfl rfl rfl rfl, funext hr.2.1⟩))
  cases x with
  | hash z =>
    refine .of (show Leaves _ (Copy.move N X (.hash z) c) from ?_)
    simp only [Copy.move]
    split_ifs
    exacts [leaves_map (leaves_all _ fun _ => still), still]
  | key named short =>
    refine .of (show Leaves _ (Copy.move N X (.key named short) c) from ?_)
    simp only [Copy.move]
    generalize List.foldl _ c.func.store _ = st
    split_ifs
    · exact still
    · refine leaves_bind (leaves_true _) fun k _ => ?_
      cases k
      · exact h.front rfl rfl rfl rfl rfl
      · exact ⟨h.moves (h.inv.store st).1 ⟨fun _ => rfl, rfl, rfl, fun _ => id, fun _ _ => .inl rfl⟩ rfl rfl rfl rfl, rfl⟩
  | draw j =>
    refine .of (show Leaves _ (Copy.move N X (.draw j) c) from ?_)
    simp only [Copy.move]
    split_ifs
    · exact still
    · refine leaves_map (leaves_inner ?_)
      have k := draw_kept h.inv j
      simp only [user] at k ⊢
      split_ifs at k ⊢
      · refine fun a => ⟨⟨(k a).1, h.named, ?_, fun i m n e => ?_, h.runs⟩, rfl⟩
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
    | inr x => exact .of still
  | collect j m =>
    refine .of (show Leaves _ (Copy.move N X (.collect j m) c) from ?_)
    simp only [Copy.move]
    split
    · split_ifs
      exacts [leaves_map (leaves_all _ fun _ => h.front rfl rfl rfl rfl rfl), still]
    · exact still
  | fail j m =>
    refine .of (show Leaves _ (Copy.move N X (.fail j m) c) from ?_)
    simp only [Copy.move]
    split
    exacts [leaves_map (leaves_all _ fun _ => h.front rfl rfl rfl rfl rfl), still]
  | late x marks =>
    refine .of (show Leaves _ (Copy.move N X (.late x marks) c) from ?_)
    simp only [Copy.move]
    split_ifs
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => h.front rfl rfl rfl rfl rfl
    · exact still
  | engine z =>
    cases z with
    | enter j m e offset =>
      by_cases n : ∃ y, Next c.func j m y
      · simp only [lateMove, dif_pos n]
        refine (Ends.sample (P := fun f => ∃ t, f = withHid t c.func) fun f hf => ?_).bind ?_
        · unfold atTerms at hf
          split_ifs at hf
          · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hf; exact ⟨_, rfl⟩
          · exact ⟨c.func.hid, (PMF.mem_support_pure_iff ..).1 hf⟩
        · rintro _ ⟨t, rfl⟩
          refine .of (leaves_mono (enter_leaves (c := setH t c) (h.inv.hid t) n.choose_spec e offset) fun r hr => ?_)
          obtain ⟨i, mv, -, -, -, fr, nm⟩ := hr
          exact ⟨(h.hid t).moves i mv nm (by rw [fr]) (by rw [fr]) (by rw [fr]), funext mv.1⟩
      · have b : lateMove N X (.engine (.enter j m e offset)) c = (fun r => (r.1, { c with func := r.2 })) <$>
            inner (adversary X.matching (.enter j m e offset) { c.func with entry := put c.func.entry j m (some fun _ => ()) }) := by
          simp only [lateMove, dif_neg n]; exact dif_neg n
        rw [b]; exact .of (adv (.enter j m e offset) _ fun ⟨y, b, _⟩ => n ⟨y, b⟩)
    | hash z => exact .of (star (.hash z) id)
    | fix k => exact .of (star (.fix k) id)
    | points => exact .of (star (.points) id)
    | go i n => exact .of (star (.go i n) id)
    | name rid e => exact .of (star (.name rid e) id)
    | «show» rid places => exact .of (star (.show rid places) id)
    | spoil rid => exact .of (star (.spoil rid) id)
    | judge i n o => exact .of (star (.judge i n o) id)

/-- Counts, salts and runs at a start. -/
def Counted (f : (F.setting C C').Func) (i : p.Party) (o : F.Order) (r : Option (F.Dg × ℕ) × (F.setting C C').Func) : Prop :=
  r.2.count = f.count ∧ (∀ j, f.salt j = none → r.2.salt j = none) ∧ match r.1 with
    | none => r.2.stand = f.stand
    | some b => f.salt i ≠ none ∧ r.2.salt i = none ∧ r.2.stand = put f.stand i (f.count i) (.joined b.1) ∧
        (inputs f b.1 = none ∨ inputs f b.1 = some (.inl o))
theorem start_counted (f : (F.setting C C').Func) (i o w) : Leaves (Counted f i o) (user X.profile (.start i (.inl o) w) f) := by
  have stay : Counted f i o (none, f) := ⟨rfl, fun _ => id, rfl⟩
  simp only [user]
  split
  · exact stay
  · split_ifs with c
    · have less (j) (e : f.salt j = none) : update f.salt i none j = none := by
        by_cases a : j = i
        · subst a; simp
        · rwa [update_of_ne a]
      refine leaves_bind (leaves_true _) fun rid _ => ?_
      show Counted f i o _
      split_ifs with d
      · refine ⟨rfl, less, by rw [c.2.1]; nofun, update_self .., rfl, ?_⟩
        cases hB : f.records rid with
        | none => exact .inl (by simp only [inputs, hB, Option.map_none])
        | some B => rw [hB] at d; exact .inr (by simp only [inputs, hB, Option.map_some]; exact congrArg some d.1)
      · exact ⟨rfl, less, rfl⟩
    · exact stay
theorem good_start {c : F.Copy C C'} (h : Good X c) {j o b f} (st : Started X c.func o (some b, f)) (ct : Counted c.func j o (some b, f))
    {s' : F.Front} {name} (hs : s' = c.toFront ∧ name = c.name ∨ c.join N C j o = some s' ∧ name = update c.name (c.number o) (some b.1)) :
    Good X ⟨s', f, name⟩ ∧ inputs f = update (inputs c.func) b.1 (some (.inl o)) := by
  obtain ⟨i, -, B, recs, hx, no, att⟩ := st
  obtain ⟨count, less, salt, now, stand, old⟩ := ct
  dsimp only at i recs no att count less now stand old
  have ins : inputs f = update (inputs c.func) b.1 (some (.inl o)) := funext fun rid => by
    by_cases e : rid = b.1
    · subst e; simp only [inputs, recs, update_self, Option.map_some, hx]
    · simp only [inputs, recs, update_of_ne e]
  have up (o') (rid) (e : inputs c.func rid = some (.inl o')) : inputs f rid = some (.inl o') := by
    rw [ins]
    by_cases a : rid = b.1
    · subst a; rw [update_self]; rcases old with x | x <;> rw [x] at e <;> cases e; rfl
    · rwa [update_of_ne a]
  have born (rid) (e : Unread.Born c.func rid) : Unread.Born f rid := by
    by_cases a : rid = b.1
    · subst a
      by_cases d : o.program = .attempts
      exacts [(att d).2 e, absurd e (no d)]
    · exact (born_off recs a).2 e
  have free : c.runs j (c.func.count j) = none := by
    by_contra e
    obtain ⟨n, e⟩ := Option.ne_none_iff_exists'.1 e
    rcases h.fresh j _ n e with a | a
    exacts [lt_irrefl _ a, salt a.2]
  have fresh (i m n) (e : c.runs i m = some n) : m < f.count i ∨ m = f.count i ∧ f.salt i = none := by
    rw [count]; exact (h.fresh i m n e).imp_right fun a => ⟨a.1, less i a.2⟩
  have runs (i m n) (e : c.runs i m = some n) : ∃ o', c.orders[n]? = some o' ∧ On f o' (f.stand i m) := by
    obtain ⟨o', a, d⟩ := h.runs i m n e
    refine ⟨o', a, ?_⟩
    rw [stand, put_at, if_neg fun x => by obtain ⟨rfl, rfl⟩ := x; rw [free] at e; cases e]
    exact d.mono (up o') born
  refine ⟨?_, ins⟩
  rcases hs with ⟨rfl, rfl⟩ | ⟨hs, rfl⟩
  · exact ⟨i, fun n rid e => (h.named n rid e).imp fun o' a => ⟨a.1, up o' rid a.2⟩, h.salts.trans count.symm, fresh, runs⟩
  · unfold Front.join at hs
    dsimp only at hs
    split_ifs at hs
    obtain rfl := Option.some.inj hs
    have lst : (c.list o).orders = if o ∈ c.orders then c.orders else c.orders ++ [o] := by
      unfold Front.list; by_cases a : o ∈ c.orders
      · rw [if_pos a, if_pos a]
      · rw [if_neg a, if_neg a]
    have more (n : ℕ) (o') (e : c.orders[n]? = some o') : (c.list o).orders[n]? = some o' := by
      rw [lst]; split_ifs
      · exact e
      · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
    have here : (c.list o).orders[c.number o]? = some o := by
      rw [lst, Front.number]; split_ifs with a
      · exact List.getElem?_idxOf a
      · rw [List.idxOf_eq_length a]; simp
    have salts : (c.list o).salts = c.salts := by unfold Front.list; split_ifs <;> rfl
    refine ⟨i, fun n rid e => ?_, salts.trans (h.salts.trans count.symm), fun l m n e => ?_, fun l m n e => ?_⟩
    · by_cases a : n = c.number o
      · subst a
        obtain rfl := Option.some.inj ((update_self (c.number o) (some b.1) c.name).symm.trans e)
        exact ⟨o, here, (congrFun ins _).trans (update_self ..)⟩
      · exact (h.named n rid ((update_of_ne a ..).symm.trans e)).imp fun o' d => ⟨more n o' d.1, up o' rid d.2⟩
    · have e : put (G := F.setting C C') c.runs j (c.salts j) (some (c.number o)) l m = some n := e
      rw [put_at] at e
      split_ifs at e with a
      · obtain ⟨rfl, rfl⟩ := a; exact .inr ⟨by rw [h.salts]; exact (congrFun count _).symm, now⟩
      · exact fresh l m n e
    · have e' : put (G := F.setting C C') c.runs j (c.salts j) (some (c.number o)) l m = some n := e
      rw [put_at] at e'
      by_cases a : l = j ∧ m = c.salts j
      on_goal 2 => rw [if_neg a] at e'; exact (runs l m n e').imp fun o' d => ⟨more n o' d.1, d.2⟩
      · rw [if_pos a] at e'
        obtain ⟨rfl, rfl⟩ := a
        obtain rfl : c.number o = n := Option.some.inj e'
        refine ⟨o, here, ?_⟩
        show On f o (f.stand l (c.salts l))
        rw [stand, h.salts, put_at, if_pos ⟨rfl, rfl⟩]
        exact (congrFun ins _).trans (update_self ..)
/-- After a start, the inputs change at the new name alone. -/
def Begun (c : F.Copy C C') (o : F.Order) (b : Option (F.Dg × ℕ)) (r : Option (F.Dg × ℕ) × F.Copy C C') : Prop :=
  r.1 = b ∧ Good X r.2 ∧ inputs r.2.func = b.elim (inputs c.func) fun b => update (inputs c.func) b.1 (some (.inl o))
theorem begun {c : F.Copy C C'} (h : Good X c) {j o} (before : F.Relay C C' Unit) {s' : F.Front} {name : F.Dg → ℕ → Option F.Dg}
    (hs : ∀ rid, s' = c.toFront ∧ name rid = c.name ∨ c.join N C j o = some s' ∧ name rid = update c.name (c.number o) (some rid))
    (r) (st : Started X c.func o r) (ct : Counted c.func j o r) : Ends (Begun (X := X) c o r.1) (match (r : Option (F.Dg × ℕ) × _) with
      | (none, f) => (pure (none, { c with func := f }) : F.Relay C C' _)
      | (some b, f) => before >>= fun _ => sample (atJoin f o b.1) >>= fun f => (some b, ·) <$> Copy.make ⟨s', f, name b.1⟩ o b.1) := by
  obtain ⟨_ | b, f⟩ := r
  · have r : f.records = c.func.records := st.2.2
    refine .of ⟨rfl, ⟨st.1, fun n rid e => r ▸ h.named n rid e, h.salts.trans ct.1.symm, fun i m n e => ?_, fun i m n e => ?_⟩,
      funext fun rid => by simp only [inputs, r, Option.elim]⟩
    · rw [show f.count = _ from ct.1]; exact (h.fresh i m n e).imp_right fun a => ⟨a.1, ct.2.1 i a.2⟩
    · obtain ⟨o', a, d⟩ := h.runs i m n e
      refine ⟨o', a, ?_⟩
      show On f o' (f.stand i m)
      rw [show f.stand = _ from ct.2.2]
      exact d.mono (fun _ => by rw [r]; exact id) fun rid => (born_same r rid).2
  · obtain ⟨good, ins⟩ := good_start h st ct (hs b.1)
    refine (Ends.of (leaves_true before)).bind fun _ _ => (Ends.sample (P := fun f' => ∃ t, f' = withHid t f) fun f' hf => ?_).bind ?_
    · unfold atJoin at hf
      split_ifs at hf
      · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hf; exact ⟨_, rfl⟩
      · exact ⟨f.hid, (PMF.mem_support_pure_iff ..).1 hf⟩
    · rintro _ ⟨t, rfl⟩
      refine .of (leaves_map (leaves_mono (make_leaves _ o b.1) fun c' e => ?_))
      rw [e]; exact ⟨rfl, (good.hid t).hid _, ins⟩

/-! ## The hosts -/
/-- The table of the oracle holds the name of each record. -/
def Named (f : (F.setting C C').Func) (T : (z : Z F C C') → Option (ZV F C C' z)) : Prop :=
  ∀ rid x, inputs f rid = some x → T (.inl (.inl (.name x))) = some rid
theorem passed {c : F.Copy C C'} (h : Good X c) {T} (t : Named c.func T) : Passed c := fun j m n out rid a b d => by
  obtain ⟨o, e, x⟩ := h.runs j m n a
  obtain ⟨o', e', y⟩ := h.named n rid d
  obtain rfl := Option.some.inj (e.symm.trans e')
  rw [b] at x
  obtain ⟨rid', x, z⟩ := x
  obtain rfl : rid' = rid := Option.some.inj ((t _ _ x).symm.trans (t _ _ y))
  exact z
theorem serveWire_inner {α γ : Type} (key : Key) (x : Prog (F.setting C C').Hash (Hash.Ans _) α) (k : α → F.Relay C C' γ) (w) :
    serveWire N key (inner x >>= k) w = port x >>= fun a => serveWire N key (k a) w := by
  unfold serveWire
  rw [serve_seq, Frame.inner, serve_via]
  simp only [serve_call]
  rw [serve_still (fun z => port (call z)), bind_map_left]
  simp only [port, via_call]
theorem served_ends {α : Type} {P : α → Prop} {x : F.Relay C C' α} (h : Ends P x) (key : Key) (w T) :
    ∀ r ∈ (lawWith (ro ν) (serveWire N key x w) T).support, P r.1.1 := h.serve _ w _ (ro ν) T
theorem start_named (f : (F.setting C C').Func) (j o w T) :
    ∀ r ∈ (lawWith (ro ν) (port (F := F) (user X.profile (.start j (.inl o) w) f)) T).support, ∀ b : F.Dg × ℕ, r.1.1 = some b →
      r.2 (.inl (.inl (.name (.inl o)))) = some b.1 := by
  intro r hr b hb
  simp only [user] at hr
  split at hr
  · obtain rfl := mem_lawWith_pure.1 hr; cases hb
  · split_ifs at hr
    · simp only [port, via_bind, via_call, via_pure] at hr
      obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      obtain rfl := mem_lawWith_pure.1 hr
      rw [lawWith_call] at hy
      dsimp only at hb ⊢
      have e : y.2 (.inl (.inl (.name (.inl o)))) = some y.1 := by rw [(mem_ro ν hy).1]; convert update_self ..
      split_ifs at hb
      cases hb; exact e
    · obtain rfl := mem_lawWith_pure.1 hr; cases hb
theorem kept_served (g : Given X) (key : Key) {c : F.Copy C C'} (h : Good X c) {T} (t : Named c.func T) (x w) :
    ∀ r ∈ (lawWith (ro ν) (serveWire N key (lateMove N X x c) w) T).support, Good X r.1.1.2 ∧ Named r.1.1.2.func r.2 := by
  intro r hr
  by_cases hx : ∃ j o, x = .start j (.inl o)
  · obtain ⟨j, o, rfl⟩ := hx
    have go (before : F.Relay C C' Unit) {s' : F.Front} {name : F.Dg → ℕ → Option F.Dg}
        (hs : ∀ rid, s' = c.toFront ∧ name rid = c.name ∨ c.join N C j o = some s' ∧ name rid = update c.name (c.number o) (some rid))
        (hr : r ∈ (lawWith (ro ν) (serveWire N key (inner (user X.profile (.start j (.inl o) 0) c.func) >>= fun r => match (r : Option (F.Dg × ℕ) × _) with
          | (none, f) => pure (none, { c with func := f })
          | (some b, f) => before >>= fun _ => sample (atJoin f o b.1) >>= fun f => (some b, ·) <$> Copy.make ⟨s', f, name b.1⟩ o b.1) w) T).support) :
        Good X r.1.1.2 ∧ Named r.1.1.2.func r.2 := by
      rw [serveWire_inner] at hr
      obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      have st := lawWith_leaves (leaves_via (start_kept h.inv j o 0) _) T y hy
      have ct := lawWith_leaves (leaves_via (start_counted (X := X) c.func j o 0) _) T y hy
      obtain ⟨-, good, ins⟩ := served_ends (begun h before hs y.1 st ct) key w y.2 r (by obtain ⟨⟨_ | b, f⟩, T'⟩ := y <;> exact hr)
      refine ⟨good, fun rid x e => grows ν _ ?_ r hr⟩
      rw [ins] at e
      cases hb : y.1.1 with
      | none => rw [hb] at e; exact grows ν _ (t rid x e) y hy
      | some b =>
        rw [hb] at e
        dsimp only [Option.elim] at e
        by_cases a : rid = b.1
        · subst a; rw [update_self] at e; cases e; exact start_named _ j o 0 T y hy b hb
        · exact grows ν _ (t rid x ((update_of_ne a ..).symm.trans e)) y hy
    by_cases hj : j ∈ p.signers o.crew
    · cases hs : c.join N C j o with
      | none =>
        simp only [lateMove, if_pos hj, hs, Option.elim] at hr
        obtain rfl := mem_lawWith_pure.1 hr; exact ⟨h, t⟩
      | some s' =>
        simp only [lateMove, if_pos hj, hs, Option.elim] at hr
        exact go _ (name := fun rid => update c.name (c.number o) (some rid)) (fun _ => .inr ⟨hs, rfl⟩) hr
    · simp only [lateMove, if_neg hj] at hr
      exact go _ (name := fun _ => c.name) (fun _ => .inl ⟨rfl, rfl⟩) hr
  · obtain ⟨good, ins⟩ := served_ends (keeps g h x fun j o e => hx ⟨j, o, e⟩) key w T r hr
    exact ⟨good, fun rid x e => grows ν _ (t rid x (ins ▸ e)) r hr⟩

theorem step_served (g : Given X) (key : Key) {c : F.Copy C C'} (h : Inv X c.func) (pa : Passed c) (x w) :
    (sample (fill c) >>= fun c => served N key (starMove N X) x (c, w)).Same
      (served N key (lateMove N X) x (c, w) >>= fun r => (fun c => (r.1, c, r.2.2)) <$> sample (fill r.2.1)) := by
  have := ((step (N := N) g h pa x).serve (k := fun
    | .inl (.inl z), w => (·, w) <$> hashed z
    | .inl (.inr x), w => (Draws.move C C'.1 N key x w).via fun | .inl z => hashed z | .inr z => look z
    | .inr z, w => (·, w) <$> port (call z)) w).map fun r => (r.1.1, r.1.2, r.2)
  simp only [serve_seq, serve_sample, serve_map, after, bind_map_left, _root_.map_bind, Functor.map_map] at this
  simp only [served, serveWire, bind_map_left]
  exact this

/-- The filling of a state of the host. -/
def fillH (u : Right F C C' × Tab (ZV F C C')) : PMF (Right F C C' × Tab (ZV F C C')) := (fill u.1.1).map fun c => ((c, u.1.2), u.2)
def InvH (X : F.Rules C C') (u : Right F C C' × Tab (ZV F C C')) : Prop := Good X u.1.1 ∧ Named u.1.1.func u.2
theorem inv_start : InvH X (firstRight, fun _ => none) := ⟨⟨inv_first _, nofun, rfl, nofun, nofun⟩, nofun⟩
theorem fill_first : fill (firstRight : Right F C C').1 = .pure (firstRight : Right F C C').1 := by
  have m (t : Hid F) : setH (mix (firstRight : Right F C C').1.func t) (firstRight : Right F C C').1 = (firstRight : Right F C C').1 := by
    rw [show mix (firstRight : Right F C C').1.func t = (firstRight : Right F C C').1.func.hid from funext fun rid => if_neg fun c => c.1 rfl]
    rfl
  simp only [fill, m]
  exact PMF.map_const _ _
theorem keeps_host (g : Given X) (key : Key) (x u) (h : InvH X u) : ∀ r ∈ (hostRL N X key x u).support, InvH X r.2 := by
  revert x u
  rintro ((z | x) | _) ⟨⟨c, w⟩, T⟩ ⟨h, t⟩ r hr <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  · obtain ⟨y', hy', rfl⟩ := mem_lawWith_map.1 hy
    exact ⟨h, fun rid x e => grows ν _ (t rid x e) y' hy'⟩
  · obtain ⟨y', hy', rfl⟩ := mem_lawWith_map.1 hy
    exact kept_served g key h t x w y' hy'
  · obtain rfl := mem_lawWith_pure.1 hy
    exact ⟨h, t⟩
theorem step_host (g : Given X) (key : Key) (x u) (h : InvH X u) :
    (fillH u).bind (hostR N X key x) = (hostRL N X key x u).bind fun r => (fillH r.2).map (r.1, ·) := by
  have lift {γ : Type} {c : F.Copy C C'} {w T} {E : Right F C C' → O F C C' (γ × Right F C C')} {L : O F C C' (γ × Right F C C')}
      (e : (sample (fill c) >>= fun c => E (c, w)).Same (L >>= fun r => (fun c => (r.1, c, r.2.2)) <$> sample (fill r.2.1))) :
      ((fillH ((c, w), T)).bind fun u => (lawWith (ro ν) (E u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)) =
        ((lawWith (ro ν) L T).map fun r => (r.1.1, r.1.2, r.2)).bind fun r => (fillH r.2).map (r.1, ·) := by
    have := congrArg (PMF.map fun r => (r.1.1, r.1.2, r.2)) (e _ (ro ν) T)
    simp only [lawWith_sample_seq, lawWith_seq, lawWith_map, lawWith_sample, PMF.map_bind, PMF.map_comp, PMF.bind_map, comp_def] at this
    simpa only [fillH, PMF.bind_map, PMF.map_comp, comp_def] using this
  revert x u
  rintro ((z | x) | _) ⟨⟨c, w⟩, T⟩ ⟨h, t⟩
  · refine lift (E := fun s => (·, s) <$> hashed z) ?_
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    exact Prog.Same.sample_comm _ _ fun c a => pure (a, c, w)
  · exact lift (E := served N key (starMove N X) x) (step_served g key h.inv (passed h t) x w)
  · exact lift (E := fun s => pure ((s.2.1.book.key, s.2.1.book.signed), s)) (.of_eq (by simp only [pure_bind, map_eq_pure_bind]))

theorem _root_.MoulinCores.Run.stepRight : StepRight := by
  intro p F C C' X N key g α D φ _
  have main := under_fill (E := hostR N X key) (L := hostRL N X key) fillH (InvH X) (keeps_host g key) (step_host g key) D _ inv_start
  rw [fillH, fill_first, PMF.pure_map, PMF.pure_bind] at main
  have := congrArg (fun l => mean l φ) main
  simp only [mean_map] at this
  exact this.ge

end MoulinCores.Run.LateRight
