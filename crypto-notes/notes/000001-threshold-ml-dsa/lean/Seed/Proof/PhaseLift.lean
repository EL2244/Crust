import Seed.Proof.PhaseNoted
/-! # A member whose points are shifted makes the same posts -/
noncomputable section
namespace Seed.Phase
open Classical Finset
variable {F : Type} [Field F] {τ : Types} {q : Plan F τ} {H H' : Tables F τ} {e e' : Env F τ}
  {x : Step → F → Option (Got F τ)}

/-- The member with a added to its points of the dealings and b to its points of the values. -/
def lift (a : F → Shares F τ) (b : τ.V → F) (m : Member F τ) : Member F τ :=
  { m with shares := fun i => (m.shares i).map (· + a i), values := m.values.map (· + b) }
def liftOut (a : F → Shares F τ) (b : τ.V → F) (o : Member F τ × Option (Post F τ)) := (lift a b o.1, o.2)
variable {a a' : F → Shares F τ} {b b' : τ.V → F} {m : Member F τ}

theorem lift_bare (h1 : m.shares = fun _ => none) (h2 : m.values = none) : lift a b m = m := by
  cases m
  simp only at h1 h2
  subst h1 h2
  rfl
theorem lift_zero (m : Member F τ) : lift 0 0 m = m := by
  cases m
  simp [lift]
theorem lift_lift (m : Member F τ) : lift a' b' (lift a b m) = lift (a + a') (b + b') m := by
  simp [lift, Function.comp_def, add_assoc]

/-- The two members post digits, of points that differ by b. -/
def Digits (q : Plan F τ) (a : F → Shares F τ) (b : τ.V → F) (o o' : Out F τ) : Prop := ∃ n c v, n.went ∧
  o = some (n, some (c, .digits fun l => v (q.digit l), fun _ => none, fun _ => none)) ∧
  o' = some (lift a b n, some (c, .digits fun l => (v + b) (q.digit l), fun _ => none, fun _ => none))
theorem follow_lift (he : e'.seed = e.seed) : follow q e' (lift a b m) x = (follow q e m x).map (liftOut a b) ∨
    Digits q a b (follow q e m x) (follow q e' (lift a b m) x) := by
  unfold follow
  rw [show votes q (lift a b m) x none = votes q m x none from rfl,
    show ((lift a b m).squares <|> decoded q (lift a b m) x) = (m.squares <|> decoded q m x) from rfl]
  split_ifs
  · exact .inl (by simp only [reveal, seedOf, he]; rfl)
  generalize (m.squares <|> decoded q m x) = y
  cases hv : m.values with
  | none => exact .inl (by simp only [lift, hv, Option.map_none, pause, Option.map_some, liftOut])
  | some v =>
    have : (lift a b m).values = some (v + b) := by simp only [lift, hv, Option.map_some]
    rw [this]
    cases y with
    | none => exact .inl rfl
    | some y =>
      dsimp only
      rw [show votes q (lift a b m) x (some (q.go (countedOf q (lift a b m)) y)) =
        votes q m x (some (q.go (countedOf q m) y)) from rfl]
      split_ifs
      · exact .inr ⟨_, _, v, rfl, rfl, by simp only [post, lift, hv, Option.map_some]; rfl⟩
      · exact .inl (by simp only [pause, lift, hv, Option.map_some, liftOut])
theorem late_lift (x : Inbox F τ) (c s) : late q (lift a b m) x c s = lift a b (late q m x c s) := by
  unfold late
  rw [apply_ite (lift a b)]
  rfl
theorem note_lift (x : Inbox F τ) (c s) : note q (lift a b m) x c s = lift a b (note q m x c s) := rfl
theorem catchUp_lift (x : Inbox F τ) : catchUp q (lift a b m) x = lift a b (catchUp q m x) := by
  unfold catchUp
  simp only [late_lift, note_lift, show nameOf q (lift a b m) = nameOf q m from rfl]
  generalize note q (late q m x (.name (nameOf q m)) .join) x (.name (nameOf q m)) .decide = n
  rw [apply_ite (lift a b)]
  refine if_congr Iff.rfl rfl ?_
  have key : ∀ n : Member F τ, (let m := lift a b n
      let m := late q (late q m x (.run (runOf q m)) .deal) x (.run (runOf q m)) .state
      note q (late q m x (.counted (recorded q m)) .spread) x (.counted (recorded q m)) .gather) =
      lift a b (let m := late q (late q n x (.run (runOf q n)) .deal) x (.run (runOf q n)) .state
        note q (late q m x (.counted (recorded q m)) .spread) x (.counted (recorded q m)) .gather) := fun n => by
    simp only [late_lift, note_lift, show ∀ n : Member F τ, recorded q (lift a b n) = recorded q n from fun _ => rfl,
      show runOf q (lift a b n) = runOf q n from rfl]
  exact key { n with joins := _ }
theorem catchUp_name (x : Inbox F τ) : nameOf q (catchUp q m x) = nameOf q m := by
  obtain ⟨_, _, _, e, -⟩ := split_catchUp q m x
  rw [e]; rfl
theorem catchUp_points (x : Inbox F τ) : (catchUp q m x).shares = m.shares ∧ (catchUp q m x).values = m.values ∧
    (m.joins = none ∨ runOf q (catchUp q m x) = runOf q m) := by
  obtain ⟨J, _, _, e, h⟩ := split_catchUp q m x
  rw [e]
  refine ⟨rfl, rfl, ?_⟩
  cases hj : m.joins with
  | none => exact .inl rfl
  | some u => exact .inr (by rw [h (by simp [hj])]; rfl)
theorem noted_is (x : Inbox F τ) : ∃ s t, noted q m x = { m with seen := s, twice := t } := by
  unfold noted
  split
  · split_ifs <;> exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- What a round on shifted points needs, step by step. -/
structure Quiet (q : Plan F τ) (H H' : Tables F τ) (e e' : Env F τ) (a : F → Shares F τ) (b : τ.V → F)
    (m : Member F τ) (x : Step → F → Option (Got F τ)) : Prop where
  me : e'.me = e.me
  seed : e'.seed = e.seed
  kem : H'.kemSeed = H.kemSeed
  deal : m.last = some .join → ∀ n : Member F τ, n.batch = m.batch → n.out = m.out → n.joins = some (joinsIn q m x) →
    joinsIn q m x e.me = some (myKey q H e m) → (∀ j ∈ active q m, joinsIn q m x j ≠ none) →
    dealing q H' (frameOf q n) e.me (seedOf q e m) = dealing q H (frameOf q n) e.me (seedOf q e m) ∧
      parts q H' (frameOf q n) e.me (seedOf q e m) = parts q H (frameOf q n) e.me (seedOf q e m)
  state : m.last = some .deal → ∀ i, receive q H' e' m x i =
    (receive q H e m x i).map fun r => (r.1, r.2.1.map (· + a i), r.2.2)
  spread : m.last = some .state → m.values = none ∧ (AllSaid q m x →
    valuesOf q (active q m) (lift a b m).shares = valuesOf q (active q m) m.shares + b ∧
      maskedOf q (active q m) (lift a b m).shares = maskedOf q (active q m) m.shares)
  keys : m.last = some .digits → ∀ W v y, q.decDigits (digitsIn q m x) = some W → m.values = some v →
    m.squares = some y → e'.tails.isSome = e.tails.isSome ∧ keyList q e' m y (W 0) (v + b) = keyList q e m y (W 0) v
  blame : m.last = some .reveal → ∀ n, nameOf q n = nameOf q m → ∀ sd two, replay q H' n sd two = replay q H n sd two

theorem Quiet.noted {y} (h : Quiet q H H' e e' a b m y) (x : Inbox F τ) : Quiet q H H' e e' a b (noted q m x) y := by
  unfold Phase.noted
  split
  · split_ifs
    · exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
    · exact h
  · exact h
theorem round_lift_or {x : Inbox F τ} (h : Quiet q H H' e e' a b m (view q m x).1) :
    round q H' e' (lift a b m) x = (round q H e m x).map (liftOut a b) ∨
      Digits q a b (round q H e m x) (round q H' e' (lift a b m) x) := by
  obtain ⟨me, sd, tl⟩ := e
  obtain ⟨me', sd', tl'⟩ := e'
  obtain rfl : me' = me := h.me
  obtain rfl : sd' = sd := h.seed
  have hk : ∀ n i s, keyPair q H' n i s = keyPair q H n i s := fun n i s => by rw [keyPair, h.kem]; rfl
  unfold round
  rw [show (lift a b m).last = m.last from rfl]
  split
  · left
    unfold join
    rw [show (lift a b m).batch = m.batch from rfl, show (lift a b m).out = m.out from rfl, hk,
      show active q (lift a b m) = active q m from rfl]
    dsimp only
    split_ifs <;> rfl
  rename_i s hl
  have en : (if s.noted then note q m x (context q m s) s else m) = noted q m x := by simp only [noted, hl]
  have en' : (if s.noted then note q (lift a b m) x (context q (lift a b m) s) s else lift a b m) =
      lift a b (noted q m x) := by rw [← en, apply_ite (lift a b)]; rfl
  replace hl : (noted q m x).last = some s := by rw [← en]; split_ifs <;> exact hl
  replace h := h.noted x
  dsimp only
  rw [en, en', show view q (lift a b m) x = view q m x from rfl]
  generalize (view q m x).1 = y at h ⊢
  generalize noted q m x = m at h hl ⊢
  rw [show Lacking q ⟨me', sd', tl'⟩ (lift a b m) y s = Lacking q ⟨me', sd', tl⟩ m y s from rfl]
  split_ifs
  · exact follow_lift rfl
  cases s <;> dsimp only
  case decide => exact follow_lift rfl
  case gather =>
    unfold Phase.decide
    rw [show decoded q (lift a b m) y = decoded q m y from rfl]
    split
    · exact .inl rfl
    · by_cases c : ¬ q.timely ∧ ∃ j ∈ active q m, y .gather j = none
      · rw [if_pos c, if_pos (by exact c)]; exact follow_lift rfl
      · rw [if_neg c, if_neg (by exact c)]; exact .inl rfl
  all_goals left
  · unfold Phase.deal
    dsimp only
    rw [hk]
    change (if ∃ j ∈ active q m, joinsIn q m y j = none then _ else
      if joinsIn q m y me' ≠ some (myKey q H ⟨me', sd', tl⟩ m) then _ else _) = Option.map _
        (if ∃ j ∈ active q m, joinsIn q m y j = none then _ else
      if joinsIn q m y me' ≠ some (myKey q H ⟨me', sd', tl⟩ m) then _ else _)
    by_cases d1 : ∃ j ∈ active q m, joinsIn q m y j = none
    · rw [if_pos d1, if_pos d1]; rfl
    rw [if_neg d1, if_neg d1]
    by_cases d2 : joinsIn q m y me' = some (myKey q H ⟨me', sd', tl⟩ m)
    · rw [if_neg (not_not.2 d2), if_neg (not_not.2 d2)]
      have := h.deal hl { m with joins := some (joinsIn q m y) } rfl rfl rfl d2
        fun j hj a => d1 ⟨j, hj, a⟩
      exact congrArg₂ (fun d p => some (_, some (_, Body.deal d, p, _))) this.1 this.2
    · rw [if_pos d2, if_pos d2]; rfl
  · have := h.state hl
    have e1 : ∀ i, receive q H' ⟨me', sd', tl'⟩ (lift a b m) y i =
      (receive q H ⟨me', sd', tl⟩ m y i).map fun r => (r.1, r.2.1.map (· + a i), r.2.2) := this
    unfold Phase.state
    simp only [e1]
    generalize receive q H ⟨me', sd', tl⟩ m y = r
    have e2 : (fun i => ((r i).map fun r => (r.1, r.2.1.map (· + a i), r.2.2)).map (·.1)) = fun i => (r i).map (·.1) :=
      funext fun i => by cases r i <;> rfl
    have e3 : (fun i => ((r i).map fun r => (r.1, r.2.1.map (· + a i), r.2.2)).bind (·.2.1)) =
        fun i => ((r i).bind (·.2.1)).map (· + a i) := funext fun i => by cases r i <;> rfl
    have e4 : ∀ ρ, (fun i => ((r i).map fun r => (r.1, r.2.1.map (· + a i), r.2.2)).bind fun r =>
        if r.2.2 then some (r.2.1.isSome, q.id ρ i r.1) else none) =
        fun i => (r i).bind fun r => if r.2.2 then some (r.2.1.isSome, q.id ρ i r.1) else none :=
      fun ρ => funext fun i => by cases r i <;> simp
    rw [e2, e3, e4]
    rfl
  · obtain ⟨hv, hs⟩ := h.spread hl
    unfold Phase.spread
    have : AllSaid q (lift a b m) y ↔ AllSaid q m y := by
      simp only [AllSaid, lift, Option.isSome_map]; rfl
    by_cases c : AllSaid q m y
    · rw [if_pos (by exact this.2 c), if_pos (by exact c)]
      obtain ⟨h1, h2⟩ := hs c
      dsimp only
      rw [show valuesOf q (active q (lift a b m)) (lift a b m).shares
          = _
        from h1, show maskedOf q (active q (lift a b m))
          (lift a b m).shares = _ from h2]
      rfl
    · rw [if_neg (by exact fun d => c (this.1 d)), if_neg (by exact c)]; rfl
  · rfl
  · unfold Phase.blame
    dsimp only
    rw [catchUp_lift, show view q (lift a b m) x = view q m x from rfl,
      show ∀ sd two, replay q H' (lift a b (catchUp q m x)) sd two = replay q H' (catchUp q m x) sd two from
        fun _ _ => rfl, h.blame hl _ (catchUp_name x)]
    change (if ¬ q.timely ∧ ¬ (verdictOf q H m x).2.2 ⊆ (verdictOf q H m x).1 then _ else _) =
      Option.map _ (if ¬ q.timely ∧ ¬ (verdictOf q H m x).2.2 ⊆ (verdictOf q H m x).1 then _ else _)
    split_ifs <;> rfl
  · have hk := h.keys hl
    change spreadKeys q ⟨me', sd', tl'⟩ (lift a b m) y = (spreadKeys q ⟨me', sd', tl⟩ m y).map _
    unfold spreadKeys
    rw [Option.map_bind]
    refine Option.bind_congr fun W hW => ?_
    cases hv : m.values with
    | none => simp [lift, hv]
    | some v =>
      cases hy : m.squares with
      | none => simp [lift, hv, hy]
      | some u =>
        obtain ⟨h1, h2⟩ := hk W v u hW hv hy
        have h3 : ∀ g : F → τ.SliceD, tl'.map (fun _ => g) = tl.map fun _ => g := fun g => by
          cases tl <;> cases tl' <;> simp_all
        simp only [lift, hv, hy, Option.map_some, Option.bind_some, Function.comp]
        change post q _ _ (.spreadKeys (tl'.map fun _ j => q.slice (keyList q ⟨me', sd', tl'⟩ m u (W 0) (v + b) j))) _
          (keyList q ⟨me', sd', tl'⟩ m u (W 0) (v + b)) = _
        rw [h2, h3]
        simp only [post, Option.map_some, liftOut, lift]
        rfl
  · change gatherKeys q ⟨me', sd', tl'⟩ (lift a b m) y = (gatherKeys q ⟨me', sd', tl⟩ m y).map _
    unfold gatherKeys
    change (if ¬ q.timely ∧ q.decCol m.squares (keySlicesIn q ⟨me', sd', tl⟩ m y) = none then _ else _) =
      Option.map _ (if ¬ q.timely ∧ q.decCol m.squares (keySlicesIn q ⟨me', sd', tl⟩ m y) = none then _ else _)
    split_ifs <;> rfl
  · change «show» q (lift a b m) y = («show» q m y).map _
    unfold «show»
    rw [Option.map_bind]
    refine Option.bind_congr fun W _ => ?_
    change (m.squares.bind fun y => m.digits.bind fun w => _) = Option.map _ (m.squares.bind fun y => m.digits.bind
        fun w => _)
    rw [Option.map_bind]
    refine Option.bind_congr fun y _ => ?_
    simp only [Function.comp]
    rw [Option.map_bind]
    exact Option.bind_congr fun w _ => rfl
  · rfl
theorem round_lift {x : Inbox F τ} (h : Quiet q H H' e e' a b m (view q m x).1)
    (hd : ∀ n c y, round q H e m x = some (n, some (c, .digits y, fun _ => none, fun _ => none)) → n.went →
      ∀ l, b (q.digit l) = 0) : round q H' e' (lift a b m) x = (round q H e m x).map (liftOut a b) := by
  refine (round_lift_or h).elim id fun ⟨n, c, v, hn, e1, e2⟩ => ?_
  rw [e1, e2]
  simp only [Pi.add_apply, hd n _ _ e1 hn, add_zero]
  rfl
/-- The round in which a member goes on reads no table. -/
theorem round_goes {x : Inbox F τ} {n o} (h : round q H e m x = some (n, o)) (hm : ¬ m.went) (hn : n.went)
    (h1 : e'.me = e.me) (h2 : e'.seed = e.seed) : (∃ s ∈ m.last, s.noted) ∧ n.last = some .digits ∧
      ∃ o', round q H' e' (lift a b m) x = some (lift a b n, o') := by
  obtain ⟨s', t', en⟩ := noted_is (q := q) (m := m) x
  obtain ⟨t, hl, ht, hd⟩ : ∃ t, m.last = some t ∧ t.noted ∧ n.last = some .digits := by
    rcases round_cases h with ⟨-, rfl, -⟩ | ⟨-, ⟨-, -, rfl⟩ | ⟨_, -, -, rfl | ⟨_, -, -, rfl⟩⟩⟩ | ⟨n, s, y, ps, sl, mv,
        rfl, -⟩
    · cases hn
    · refine absurd ?_ hm
      obtain ⟨_, _, _, e, -⟩ := split_catchUp q m x
      rwa [e] at hn
    · rw [en] at hn; exact absurd hn hm
    · rw [en] at hn; exact absurd hn hm
    · rw [en] at mv
      cases mv
      case deal => subst_vars; exact absurd hn hm
      case digits t _ _ hl ht _ _ _ _ => exact ⟨t, hl, ht, rfl⟩
      all_goals exact absurd hn hm
  refine ⟨⟨t, hl, ht⟩, hd, ?_⟩
  have fo : ∀ {m : Member F τ} {y}, follow q e m y = some (n, o) → ∃ o', follow q e' (lift a b m) y = some (lift a b
      n, o') :=
    fun {m y} h => by
      rcases follow_lift (q := q) (a := a) (b := b) (m := m) (x := y) h2 with e | ⟨_, _, _, _, e1, e2⟩
      · exact ⟨_, by rw [e, h]; rfl⟩
      · cases h.symm.trans e1
        exact ⟨_, e2⟩
  obtain ⟨me, sd, tl⟩ := e
  obtain ⟨me', sd', tl'⟩ := e'
  obtain rfl : me' = me := h1
  unfold round at h ⊢
  rw [show (lift a b m).last = m.last from rfl]
  rw [hl] at h ⊢
  dsimp only at h ⊢
  rw [if_pos ht] at h ⊢
  change ∃ o', (if ¬ q.timely ∧ t.early ∧ Lacking q ⟨me', sd, tl⟩ (note q m x (context q m t) t) (view q m x).1 t then
    follow q _ (lift a b (note q m x (context q m t) t)) (view q m x).1 else _) = _
  split_ifs at h ⊢
  · exact fo h
  cases t <;> dsimp only at h ⊢ <;> (try cases ht)
  · unfold Phase.deal at h
    split_ifs at h <;> cases h <;> first | cases hd | cases hl.symm.trans hd
  · cases h; cases hd
  · unfold Phase.spread at h
    split_ifs at h <;> cases h <;> cases hd
  · cases h; cases hd
  · unfold Phase.decide at h ⊢
    rw [show decoded q (note q (lift a b m) x (context q (lift a b m) .gather) .gather) (view q (lift a b m) x).1 =
      decoded q (note q m x (context q m .gather) .gather) (view q m x).1 from rfl]
    split at h
    · cases h; cases hd
    · split_ifs at h with c
      · rw [if_pos (by exact c)]; exact fo h
      · cases h; cases hd
  · exact fo h
theorem round_lift_fst {x : Inbox F τ} (h : Quiet q H H' e e' a b m (view q m x).1) :
    (round q H' e' (lift a b m) x).map (·.1) = (round q H e m x).map fun o => lift a b o.1 :=
  (round_lift_or h).elim (fun e => by rw [e, Option.map_map]; rfl) fun ⟨_, _, _, _, e1, e2⟩ => by rw [e1, e2]; rfl
end Seed.Phase
