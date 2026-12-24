import Sylvanite.Spec.Final.RedForger
import Sylvanite.Proof.Math.Final.Judge
import Sylvanite.Proof.Math.Final.AverageRom
/-! The forger with its random function as an oracle. -/
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {α β υ : Type}
  (L : S.Last) (X : S.ClientSim) (E : S.Echo X) (made : List (Named Leak))

abbrev FQ (M : Model Q R) := (M.E ⊕ Q) ⊕ Srv
abbrev FR (M : Model Q R) (Leak : Type) : FQ M → Type := SumR (SumR M.RE R) (Srv.Ans Leak)
abbrev WithFn (M : Model Q R) (Leak : Type) := Comp (FQ M ⊕ Triple) (SumR (FR M Leak) fun _ => Bytes)

def look1 (p : Triple) : WithFn M Leak Bytes := liftR (ask (R := fun _ => Bytes) p)

def looks (i : ℕ) (t : Bytes) : List Bytes → WithFn M Leak (List Bytes)
  | [] => pure []
  | x :: xs => do let y ← look1 (i, t, x); (y :: ·) <$> looks i t xs

def limitedF (b : Book) (p : Triple) (f : Fn) : WithFn M Leak (Option Bytes × Fn) :=
  if p.1 ∈ b.corrupt ∨ p ∈ f.used then (some ·, f) <$> look1 p
  else if (f.used.countP fun u => (u.1, u.2.1) = (p.1, p.2.1)) < b.cnt p.1 p.2.1 * S.nOut then
    (some ·, { f with used := p :: f.used }) <$> look1 p
  else pure (none, { f with refused := true })

noncomputable def hashF (q : Q) (s : S.Forging X) : WithFn M Leak (R q × S.Forging X) := do
  let r ← liftL (alone (hon (ask q)) : Forger M Leak _)
  let some (nm, t, x) := L.parse q | pure (r, s)
  let some i := (made.map Prod.snd).idxOf? (some nm) | pure (r, s)
  let (_, ok) ← liftL (call (RG := Srv.Ans Leak) (.check i t x (L.out q r)) : Forger M Leak _)
  if !ok then pure (r, s) else
  let found := ((i, t, x), L.out q r) :: s.found
  let (y, f) ← if (s.live.getD i none).isSome then S.limitedF s.book (i, t, x) s.fn
    else pure (none, s.fn)
  match y with
  | some y => pure (L.patch q r y,
      { s with fn := f, found := if f.used = s.fn.used then s.found else found })
  | none => pure (r, { s with forgery := some (i, t, found.filterMap fun o =>
      if (o.1.1, o.1.2.1) = (i, t) then some (o.1.2.2, o.2) else none) })

/-- An honest program. -/
abbrev honF (c : Comp Q R α) : WithFn M Leak α := liftL (alone (hon c) : Forger M Leak α)

noncomputable def callF : ∀ q : Srv, S.Forging X → WithFn M Leak (q.Ans Leak × S.Forging X)
  | .value i t x, s => (s.live.getD i none).elim (pure (([], none), s)) fun k => do
    let (l, ok) ← honF (L.permit k.2 t x.length)
    if !ok then pure (([l], none), s) else (fun y => (([l], some y), s)) <$> look1 (i, t, x)
  | .check i t x y, s => look1 (i, t, x) >>= fun o =>
    (s.live.getD i none).elim (pure (([], false), s)) fun k => honF do
      let (_, ok) ← L.permit k.2 t x.length
      let v := ok && decide (o = y)
      (fun l => (([l], v), s)) <$> L.verdict k.2 t x.length y.length v
  | .session i t xs shown, s => (s.live.getD i none).elim (pure (([], none, none, none), s)) fun k => do
    let ((l, o), s) ← honF (S.forgeRequest X E i t (xs.map List.length) k s)
    let some (req, st, resp) := o | pure ((l, none, none, none), s)
    let (l₂, resp) ← honF (E.again k.1 t req resp)
    let some resp := resp | pure ((l ++ [l₂], some req, none, none), s)
    let ((l₃, d), _) ← honF (X.finish st resp)
    if !(d.isSome && shown) then pure ((l ++ [l₂, l₃], some req, some resp, none), s) else
    (fun o => ((l ++ [l₂, l₃], some req, some resp, some o), s)) <$> looks i t xs
  | q, s => liftL (S.forgeCall L X E made q s)

variable {S X} in
/-- The state without the table and the record of tests. -/
def Forging.clean (s : S.Forging X) : S.Forging X :=
  { s with fn := { s.fn with table := [] }, book := { s.book with tested := [] } }

noncomputable def stepF : ∀ q : FQ M, S.Forging X → WithFn M Leak (FR M Leak q × S.Forging X)
  | .inl (.inr q), s => if s.forgery.isSome then (·, s) <$> honF (ask q) else S.hashF L X made q s
  | .inr q, s => if s.forgery.isSome then pure (q.idle, s) else
      (fun o => (o.1, Forging.clean { o.2 with book := S.note s.book q o.1 })) <$> S.callF L X E made q s
  | q, s => liftL (S.forgeStep L X E made q s)

variable (g : ∀ q : FQ M, υ → PMF (FR M Leak q × υ))

/-- `g` beside the lazily sampled function. -/
noncomputable abbrev both := prodH g (ro (R := fun _ : Triple => Bytes) fun _ => S.out)

theorem run_hon_coin (p : PMF α) (u : υ) :
    (alone (hon (coin p)) : Forger M Leak α).run g u = p.map (·, u) := run_coin ..

theorem run_look (p : Triple) (u : υ) (T) : (look1 p).run (S.both g) (u, T) =
    (ro (fun _ => S.out) p T).map fun o => (o.1, u, o.2) := by
  rw [look1, run_liftR, run_ask]

theorem run_looks (i t xs) (f : Fn) (u : υ) : (looks i t xs).run (S.both g) (u, f.table) =
    (S.rands i t xs f).map fun o => (o.1, u, o.2.table) := by
  induction xs generalizing f with
  | nil => simp [looks, rands, PMF.pure_map]
  | cons x xs ih =>
    simp only [looks, rands, run_bind, run_look, rand, PMF.bind_map, PMF.map_bind, run_map,
      Function.comp_def, PMF.map_comp]
    congr 1; funext o
    have := ih { f with table := o.2 }
    simp only at this
    rw [this, PMF.map_comp]; rfl

theorem rands_rest (i t xs) (f : Fn) :
    ∀ o ∈ (S.rands i t xs f).support, o.2 = { f with table := o.2.table } := by
  induction xs generalizing f with
  | nil => simp [rands]
  | cons x xs ih =>
    simp only [rands, rand, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    rintro _ ⟨_, ⟨a, -, rfl⟩, o, ho, rfl⟩
    exact ih { f with table := a.2 } o ho

/-- The results agree, and the right side holds the table. -/
def Split {γ : Type} (o : (γ × S.Forging X) × υ) (o' : (γ × S.Forging X) × υ × Log Triple fun _ => Bytes) :
    Prop := o' = ((o.1.1, o.1.2.clean), o.2, o.1.2.fn.table)

theorem lift_left {γ : Type} (c : Forger M Leak γ) (u T) :
    Lift (fun o o' => o' = (o.1, o.2, T)) 0 (c.run g u) ((liftL c : WithFn M Leak γ).run (S.both g) (u, T)) := by
  rw [run_liftL]; exact Lift.map_right (Lift.refl _ fun _ _ => by rfl)

theorem split_bind {γ δ : Type} {c : Forger M Leak γ} {k : γ → Forger M Leak (δ × S.Forging X)}
    {k' : γ → WithFn M Leak (δ × S.Forging X)} {u T}
    (h : ∀ a u, Lift (S.Split X) 0 ((k a).run g u) ((k' a).run (S.both g) (u, T))) :
    Lift (S.Split X) 0 ((c >>= k).run g u) ((liftL c >>= k').run (S.both g) (u, T)) := by
  rw [run_bind, run_bind]
  simpa using (S.lift_left g c u T).bind (δ := 0) (by rintro o - _ - rfl; exact h _ _)

theorem split_pure {γ : Type} (a : γ) (s : S.Forging X) (u) :
    Lift (S.Split X) 0 ((pure (a, s) : Forger M Leak _).run g u)
      ((pure (a, s.clean) : WithFn M Leak _).run (S.both g) (u, s.fn.table)) := Lift.pure (by rfl)

theorem lift_rand (p : Triple) (f : Fn) (u) :
    Lift (fun o o' => o' = (o.1.1, o.2, o.1.2.table) ∧ o.1.2 = { f with table := o.1.2.table }) 0
      ((alone (hon (coin (S.rand p f))) : Forger M Leak _).run g u)
      ((look1 p).run (S.both g) (u, f.table)) := by
  rw [run_hon_coin, run_look, rand, PMF.map_comp]
  exact Lift.map_iff (Lift.refl _ fun _ _ => ⟨rfl, rfl⟩)

theorem lift_rands (i t xs) (f : Fn) (u) :
    Lift (fun o o' => o' = (o.1.1, o.2, o.1.2.table) ∧ o.1.2 = { f with table := o.1.2.table }) 0
      ((alone (hon (coin (S.rands i t xs f))) : Forger M Leak _).run g u)
      ((looks i t xs).run (S.both g) (u, f.table)) := by
  rw [run_hon_coin, run_looks]
  exact Lift.map_iff (Lift.refl _ fun o ho => ⟨rfl, S.rands_rest i t xs f o ho⟩)

theorem lift_limited (b : Book) (p : Triple) (f : Fn) (u) :
    Lift (fun o o' => o' = ((o.1.1, { o.1.2 with table := [] }), o.2, o.1.2.table) ∧
        (o.1.1 = none → o.1.2.table = f.table)) 0
      ((alone (hon (S.limited b p f)) : Forger M Leak _).run g u)
      ((S.limitedF { b with tested := [] } p { f with table := [] }).run (S.both g) (u, f.table)) := by
  unfold limited limitedF
  dsimp only
  split_ifs
  · rw [hon_map, alone_map, run_map, run_map]
    refine Lift.map_iff ((S.lift_rand g p f u).mono ?_ le_rfl)
    rintro ⟨⟨y, f'⟩, u⟩ _ ⟨rfl, e⟩
    exact ⟨by dsimp only at e ⊢; rw [e]; rfl, nofun⟩
  · rw [hon_map, alone_map, run_map, run_map]
    refine Lift.map_iff ((S.lift_rand g p { f with used := p :: f.used } u).mono ?_ le_rfl)
    rintro ⟨⟨y, f'⟩, u⟩ _ ⟨rfl, e⟩
    exact ⟨by dsimp only at e ⊢; rw [e]; rfl, nofun⟩
  · exact Lift.pure ⟨rfl, fun _ => rfl⟩

theorem lift_then {γ γ' δ δ' σ σ' Q₁ Q₂ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
    {h : ∀ q, σ → PMF (R₁ q × σ)} {h' : ∀ q, σ' → PMF (R₂ q × σ')} {c : Comp Q₁ R₁ γ} {c' : Comp Q₂ R₂ γ'}
    {k : γ → Comp Q₁ R₁ δ} {k' : γ' → Comp Q₂ R₂ δ'} {Φ Ψ s s'} (a : Lift Φ 0 (c.run h s) (c'.run h' s'))
    (b : ∀ o o', Φ o o' → Lift Ψ 0 ((k o.1).run h o.2) ((k' o'.1).run h' o'.2)) :
    Lift Ψ 0 ((c >>= k).run h s) ((c' >>= k').run h' s') := by
  rw [run_bind, run_bind]; simpa using a.bind fun o _ o' _ x => b o o' x

theorem split_hash (q s u) : Lift (S.Split X) 0 ((S.forgeHash L X made q s).run g u)
    ((S.hashF L X made q s.clean).run (S.both g) (u, s.fn.table)) := by
  unfold forgeHash hashF
  refine S.split_bind X g fun r u => ?_
  rcases L.parse q with _ | ⟨nm, t, x⟩
  · exact S.split_pure X g _ _ _
  dsimp only
  rcases (made.map Prod.snd).idxOf? (some nm) with _ | i
  · exact S.split_pure X g _ _ _
  refine S.split_bind X g fun o u => ?_
  obtain ⟨l, _ | _⟩ := o
  · exact S.split_pure X g _ _ _
  by_cases h : (s.live.getD i none).isSome
  · simp only [Forging.clean, h, if_true, Bool.not_true, Bool.false_eq_true, if_false]
    refine lift_then (S.lift_limited g s.book (i, t, x) s.fn u) ?_
    rintro ⟨⟨_ | y, f⟩, u⟩ _ ⟨rfl, e⟩
    · dsimp only at e ⊢; rw [e rfl]; exact Lift.pure (by rfl)
    · exact Lift.pure (by rfl)
  · simp only [Forging.clean, h, Bool.not_true, Bool.false_eq_true, if_false]
    exact Lift.pure (by rfl)

theorem request_clean (i t lens k) (s : S.Forging X) : S.forgeRequest X E i t lens k s.clean =
    Prod.map id Forging.clean <$> S.forgeRequest X E i t lens k s := by
  simp only [forgeRequest, map_bind]
  congr 1; funext ⟨l, ck⟩; cases ck
  · rfl
  simp only [map_bind]
  congr 1; funext ⟨l, o⟩; rcases o with _ | ⟨req, st⟩
  · rfl
  simp only [map_bind]; rfl

theorem request_fn (i t lens k) (s : S.Forging X) : S.forgeRequest X E i t lens k s =
    (fun o => (o.1, { o.2 with fn := s.fn })) <$> S.forgeRequest X E i t lens k s := by
  simp only [forgeRequest, map_bind]
  congr 1; funext ⟨l, ck⟩; cases ck
  · rfl
  simp only [map_bind]
  congr 1; funext ⟨l, o⟩; rcases o with _ | ⟨req, st⟩
  · rfl
  simp only [map_bind]; rfl

theorem split_map {γ δ : Type} (c : Forger M Leak γ) {k k' : γ → δ × S.Forging X} (u T)
    (h : ∀ a, k' a = ((k a).1, (k a).2.clean) ∧ (k a).2.fn.table = T) :
    Lift (S.Split X) 0 ((k <$> c).run g u) ((liftL (k' <$> c) : WithFn M Leak _).run (S.both g) (u, T)) := by
  rw [run_liftL, run_map, run_map, PMF.map_comp]
  exact Lift.map_iff (Lift.refl _ fun o _ => by simp [Split, (h o.1).1, (h o.1).2])

theorem split_call (q s u) : Lift (S.Split X) 0 ((S.forgeCall L X E made q s).run g u)
    ((S.callF L X E made q s.clean).run (S.both g) (u, s.fn.table)) := by
  have lv : s.clean.live = s.live := rfl
  cases q with
  | key src => exact Lift.pure (by rfl)
  | corrupt i =>
    simp only [callF, forgeCall, onLive, lv]; cases s.live.getD i none
    exacts [S.split_pure X g _ _ _, S.split_map X g _ _ _ fun _ => ⟨rfl, rfl⟩]
  | upkeep i =>
    simp only [callF, forgeCall, onLive, lv]; cases s.live.getD i none
    exacts [S.split_pure X g _ _ _, S.split_map X g _ _ _ fun _ => ⟨rfl, rfl⟩]
  | eval i t req =>
    simp only [callF, forgeCall, onLive, lv, show s.clean.replies = s.replies from rfl]
    cases s.live.getD i none
    · exact S.split_pure X g _ _ _
    simp only [Option.elim]
    cases s.replies.lookup (i, t, S.reqId req) <;> exact S.split_map X g _ _ _ fun _ => ⟨rfl, rfl⟩
  | finish j resp =>
    simp only [callF, forgeCall, show s.clean.sessions = s.sessions from rfl]
    rcases s.sessions[j]? with _ | _ | st
    exacts [S.split_pure X g _ _ _, S.split_pure X g _ _ _, S.split_map X g _ _ _ fun _ => ⟨rfl, rfl⟩]
  | start i t xs =>
    simp only [callF, forgeCall, onLive, lv]; cases s.live.getD i none
    · exact Lift.pure (by rfl)
    simp only [Option.elim]
    rw [request_clean, request_fn]
    simp only [hon_map, alone_map, Functor.map_map]
    exact S.split_map X g _ _ _ fun _ => ⟨rfl, rfl⟩
  | value i t x =>
    simp only [callF, forgeCall, onLive, lv]; cases s.live.getD i none
    · exact S.split_pure X g _ _ _
    simp only [Option.elim, hon_bind, alone_bind]
    refine S.split_bind X g ?_
    rintro ⟨l, _ | _⟩ u
    · exact S.split_pure X g _ _ _
    simp only [Bool.not_true, Bool.false_eq_true, if_false, hon_map, alone_map, run_map]
    refine Lift.map_iff ((S.lift_rand g _ s.fn u).mono ?_ le_rfl)
    rintro ⟨⟨y, f⟩, u⟩ _ ⟨rfl, e⟩
    dsimp only at e; rw [Split, e]; rfl
  | check i t x y =>
    simp only [callF, forgeCall, onLive, lv]
    refine lift_then (S.lift_rand g _ s.fn u) ?_
    rintro ⟨⟨y', f⟩, u⟩ _ ⟨rfl, e⟩
    dsimp only at e ⊢
    rcases s.live.getD i none with _ | k
    · exact Lift.pure (by rw [Split, e]; rfl)
    have : ∀ s' : S.Forging X, (alone (hon (do
        let (_, ok) ← L.permit k.2 t x.length
        let v := ok && decide (y' = y)
        (fun l => (([l], v), s')) <$> L.verdict k.2 t x.length y.length v)) : Forger M Leak _) =
        (·, s') <$> alone (hon (do
          let (_, ok) ← L.permit k.2 t x.length
          let v := ok && decide (y' = y)
          (fun l => ([l], v)) <$> L.verdict k.2 t x.length y.length v)) := fun s' => by
      simp only [← hon_map, ← alone_map, map_bind, Functor.map_map]
    simp only [Option.elim, honF]
    rw [this, this]
    exact S.split_map X g _ _ _ fun _ => ⟨by rw [e]; rfl, rfl⟩
  | session i t xs shown =>
    simp only [callF, forgeCall, onLive, lv]
    rcases s.live.getD i none with _ | k
    · exact S.split_pure X g _ _ _
    simp only [Option.elim, honF]
    rw [request_clean, request_fn]
    simp only [hon_bind, alone_bind, hon_map, alone_map, liftL, subst_map, bind_map_left]
    refine S.split_bind X g ?_
    rintro ⟨⟨l, _ | ⟨req, st, resp⟩⟩, s'⟩ u
    · exact Lift.pure (by rfl)
    simp only [hon_bind, alone_bind, Prod.map, id]
    refine S.split_bind X g ?_
    rintro ⟨l₂, _ | resp⟩ u
    · exact Lift.pure (by rfl)
    simp only [hon_bind, alone_bind]
    refine S.split_bind X g ?_
    rintro ⟨⟨l₃, d⟩, _⟩ u
    dsimp only
    split_ifs
    · exact Lift.pure (by rfl)
    simp only [hon_map, alone_map, run_map]
    refine Lift.map_iff ((S.lift_rands g i t xs s.fn u).mono ?_ le_rfl)
    rintro ⟨⟨y, f⟩, u⟩ _ ⟨rfl, e⟩
    dsimp only at e; rw [Split, e]; rfl

theorem note_clean (b : Book) (q : Srv) (r : q.Ans Leak) :
    { S.note { b with tested := [] } q r with tested := [] } = { S.note b q r with tested := [] } := by
  cases q <;> simp only [note, Book.answer] <;> split_ifs <;> rfl

theorem split_step (q s u) : Lift (S.Split X) 0 ((S.forgeStep L X E made q s).run g u)
    ((S.stepF L X E made q s.clean).run (S.both g) (u, s.fn.table)) := by
  have e : s.clean.forgery = s.forgery := rfl
  rcases q with (q | q) | q <;> simp only [forgeStep, stepF, e]
  · exact S.split_map X g _ _ _ fun _ => ⟨rfl, rfl⟩
  · split_ifs
    · have := S.split_map X g (alone (hon (ask q))) (k := (·, s)) (k' := (·, s.clean)) u s.fn.table
        fun _ => ⟨rfl, rfl⟩
      rwa [liftL, subst_map] at this
    · exact S.split_hash L X made g q s u
  · split_ifs
    · exact S.split_pure X g _ _ _
    · rw [run_map, run_map]
      refine Lift.map_iff ((S.split_call L X E made g q s u).mono ?_ le_rfl)
      rintro ⟨⟨r, s'⟩, u⟩ _ rfl
      simp only [Split, Forging.clean, note_clean]

/-- The forgery and the state of `g` have the same law. -/
theorem split_run (A : Forger M Leak α) (s u) :
    ((A.sim (S.forgeStep L X E made) s).run g u).map (fun o => (o.1.2.forgery, o.2)) =
      ((A.sim (S.stepF L X E made) s.clean).run (S.both g) (u, s.fn.table)).map
        fun o => (o.1.2.forgery, o.2.1) := by
  have : Lift (S.Split X) 0 ((A.sim (S.forgeStep L X E made) s).run g u)
      ((A.sim (S.stepF L X E made) s.clean).run (S.both g) (u, s.fn.table)) := by
    induction A generalizing s u with
    | pure a => exact Lift.pure (by rfl)
    | query q k ih =>
      exact lift_then (S.split_step L X E made g q s u) (by rintro o _ rfl; exact ih _ _ _)
    | sample p k ih => exact Lift.bind_same p fun b _ => ih b s u
  exact close_zero (this.close (by rintro o _ rfl; rfl))

end Sylvanite.Final.Scheme
