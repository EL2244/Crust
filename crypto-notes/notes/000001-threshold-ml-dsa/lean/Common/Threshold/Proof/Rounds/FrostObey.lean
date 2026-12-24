import Common.Threshold.Proof.Rounds.FrostCourt
/-! # The FROST-shaped coordinator beside cheaters that obey -/
noncomputable section
namespace Common.Threshold.Rounds.Frost
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {place : ℕ → ℕ}
variable {g : Hash F G N → F} {K : Coordinator (scheme Φ place)} {s : ℕ} {M : Model (scheme Φ place)}
  {t : Task (types F G N)} {l : List (Record (scheme Φ place))}

/-- The state of a machine, whether the cheaters or the game hold it. -/
def virt (held : Fin N → Option (Store F G)) (c : Config (scheme Φ place)) (i : Fin N) : Store F G := (held i).getD (c.state i)
/-- The token that party `j` issued in a run. -/
def tokenAt (j : Fin N) (run : ℕ) : List (Event (scheme Φ place)) → Option (G × G)
  | [] => none
  | .corrupt _ :: l => tokenAt j run l
  | .step i run' _ o _ :: l => if i = j ∧ run' = run then some o.2 else tokenAt j run l
theorem tokenAt_none {pub j run} {l : List (Event (scheme Φ place))} (h : ∀ t, ¬ (Log.mk pub l).Started j run t) :
    tokenAt j run l = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have ih := ih fun t q => h t (started_suffix _ _ (List.suffix_cons _ _) q)
    cases e with
    | corrupt => exact ih
    | step i run' x o n =>
      rw [tokenAt, if_neg, ih]
      rintro ⟨rfl, rfl⟩
      exact absurd (started_of_mem List.mem_cons_self) (not_exists.2 h)
variable (Φ place) in
/-- The keys of the set-up stay, the corrupt machines are those of `C`, nobody reshares, and each run shows one token. -/
structure Calm (C : Finset (Fin N)) (p : Polynomial F) (held : Fin N → Option (Store F G)) (c : Config (scheme Φ place)) : Prop where
  low : p.degree < Φ.T
  pub : c.log.pub = pubOf Φ p
  key : ∀ i, (virt held c i).key = (pubOf Φ p).1 ∧ (virt held c i).share = p.eval (Φ.point i)
  bad : ∀ i, c.log.Corrupt i ↔ i ∈ C
  holds : ∀ i, held i = none ↔ i ∉ C
  still : ∀ i run h d a, ¬ c.log.Started i run (.reshare h d a)
  once : ∀ i run x o n, .step i run x o n ∈ c.log.events → tokenAt i run c.log.events = some o.2
theorem Calm.start {r} (C : Finset (Fin N)) (h : r ∈ (fixed (V := fun _ => F) g (scheme Φ place).setup).support)
    {D : ∀ i, Decidable (i ∈ C)} : ∃ p, Calm Φ place C p (fun i => @ite _ (i ∈ C) (D i) (some (r.2.1 i)) none) (start C r) := by
  obtain ⟨p, hp, rfl⟩ := setup_support h
  refine ⟨p, Φ.low p hp, rfl, fun i => ?_, by simp [Log.Corrupt], by simp, by simp [Log.Started], by simp⟩
  unfold virt; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
theorem once_steps {c c' : Config (scheme Φ place)} {i run x y} (st : Steps (S := scheme Φ place) g c i run x y c')
    (h : ∀ i run x o n, .step i run x o n ∈ c.log.events → tokenAt i run c.log.events = some o.2) :
    ∀ i run x o n, .step i run x o n ∈ c'.log.events → tokenAt i run c'.log.events = some o.2 := by
  intro j run' x' o n m
  rw [st.events] at m ⊢
  rcases List.mem_cons.1 m with u | u
  · cases u; simp [tokenAt]
  · rw [tokenAt, if_neg, h _ _ _ _ _ u]
    rintro ⟨rfl, rfl⟩
    exact absurd (started_of_mem u) (not_exists.2 (steps_iff st).1)
theorem obeys_once {ask L} {z z' : Stage (scheme Φ place)} (o : Obeys (S := scheme Φ place) g ask L z z')
    (h : ∀ i run x o n, .step i run x o n ∈ z.game.log.events → tokenAt i run z.game.log.events = some o.2) :
    ∀ i run x o n, .step i run x o n ∈ z'.game.log.events → tokenAt i run z'.game.log.events = some o.2 := by
  induction o with
  | nil => exact h
  | skip _ _ ih | corrupt _ _ _ _ _ _ ih => exact ih h
  | honest _ _ _ st _ ih => exact ih (once_steps st h)
/-- A step of an honest machine on a command other than a resharing keeps the calm. -/
theorem Calm.steps {C p held} {c c' : Config (scheme Φ place)} (h : Calm Φ place C p held c) {i run a y}
    (st : Steps (S := scheme Φ place) g c i run (.inl (.other a)) y c') : Calm Φ place C p held c' := by
  refine ⟨h.low, st.pub.trans h.pub, fun j => ?_, fun j => ?_, h.holds, fun j run' k d b ⟨o, n, m⟩ => ?_, once_steps st h.once⟩
  · obtain ⟨-, n, -, -, rfl⟩ := steps_iff st
    have := h.key j
    unfold virt at this ⊢
    by_cases e : j = i
    · subst e; cases q : held j <;> simp_all [stateOf]
    · simpa only [update_of_ne e] using this
  · rw [← h.bad j]; simp only [Log.Corrupt, st.events, List.mem_cons, reduceCtorEq, false_or]
  · rw [st.events] at m
    exact h.still j run' k d b ⟨o, n, by simpa using m⟩
variable (g) in
/-- What a round beside obedient cheaters gives. -/
structure Obeyed (C : Finset (Fin N)) (p : Polynomial F) (s : ℕ) (P : Finset (Fin N)) (y : Command (types F G N)) (k : Book G N)
    (held : Fin N → Option (Store F G)) (c : Config (scheme Φ place)) (said : Fin N → Option (Option F × (G × G)))
    (held' : Fin N → Option (Store F G)) (u' : Mail (scheme Φ place)) (c' : Config (scheme Φ place)) : Prop where
  calm : Calm Φ place C p held' c'
  asked : ∀ d ∈ P, ∃ n, said d = some (shareOf Φ place g d (Nat.pair s (k.count d)) (.inl y) (virt held c d), Φ.token n) ∧
    virt held' c' d = stateOf place (virt held c d) (Nat.pair s (k.count d)) n
  rest : ∀ d ∉ P, virt held' c' d = virt held c d ∧ u' d = none
  later : c.log.events <:+ c'.log.events
  own : ∀ i run x o n, .step i run x o n ∈ c'.log.events → .step i run x o n ∈ c.log.events ∨ run.unpair.1 = s
  kept : ∀ d ∈ P, d ∉ C → ∃ y', u' d = some ((Nat.pair s (k.count d), .inl y), some (some y')) ∧ said d = some y'.1
theorem obeyed (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x) {fs C p P y k held next} {z : Place (scheme Φ place)} (sub : P ⊆ t.parties)
    (cov : t.Covers y) (hy : ∀ h d a, y ≠ .reshare h d a) (set : Settled K s (past l z) z.1 z.2.2) (b : Booked s k (past l z))
    (calm : Calm Φ place C p held z.2.2) (clear : ∀ d, z.1 d = none) {w}
    (h : w ∈ (guarded (S := scheme Φ place) g K s M fs ((obedient s next).answer (sent K s t l (asks Φ place s P y k) z.2.1)
      (z.2.2.log.pub, held, t.parties.toList)) (opened K s t l (asks Φ place s P y k) z.2.1 z.1) z.2.2).support) :
    w.1.1.2.1 = w.2.log.pub ∧ w.1.1.2.2.2 = t.parties.toList ∧ Obeyed g C p s P y k held z.2.2 w.1.1.1 w.1.1.2.2.1 w.1.2 w.2 := by
  obtain ⟨e₁, e₂, o⟩ := obeys_round free set (fun i => by rw [calm.holds, calm.bad]) h
  have snt := sent_asks hK sub cov b
  have nd := Finset.nodup_toList t.parties
  have yes : ∀ d ∈ P, sent K s t l (asks Φ place s P y k) z.2.1 d = some (Nat.pair s (k.count d), .inl y) := fun d h => by
    rw [snt]; exact if_pos h
  have no : ∀ d ∉ P, sent K s t l (asks Φ place s P y k) z.2.1 d = none := fun d h => by rw [snt]; exact if_neg h
  have asked : ∀ d ∈ P, ∃ n, w.1.1.1 d = some (shareOf Φ place g d (Nat.pair s (k.count d)) (.inl y) (virt held z.2.2 d), Φ.token n) ∧
      virt w.1.1.2.2.1 w.2 d = stateOf place (virt held z.2.2 d) (Nat.pair s (k.count d)) n := fun d hd => by
    obtain ⟨n, -, y', bad, sh, sh', a, b⟩ := (o.state nd (fun _ _ e => e) d).2 (Finset.mem_toList.2 (sub hd)) _ (yes d hd)
    rw [fixed_step, PMF.support_pure, Set.mem_singleton_iff] at a
    have a₁ := congrArg (·.1.1) a
    exact ⟨n, by rw [show y' = _ from a₁] at b; exact b, congrArg (·.1.2) a⟩
  have rest : ∀ d ∉ P, virt w.1.1.2.2.1 w.2 d = virt held z.2.2 d := fun d hd => (o.state nd (fun _ _ e => e) d).1 (.inr (no d hd))
  have mach : ∀ d, machine (scheme Φ place) z.2.2.log.pub d = some d := fun d => machine_of_sole (w := z.2.2.log) fun _ => Iff.rfl
  refine ⟨e₁.trans o.pub.symm, e₂, ⟨calm.low, o.pub.trans calm.pub, fun i => ?_, fun i => (o.corrupt_iff i).trans (calm.bad i),
    fun i => (o.held_iff i).trans (calm.holds i), fun i run h d a ⟨o', n, m⟩ => ?_, obeys_once o calm.once⟩, asked,
    fun d hd => ⟨rest d hd, ?_⟩, (plays_of_guarded _ _ _ w h).suffix, fun i run x o' n m => ?_, fun d hd hc => ?_⟩
  · by_cases q : i ∈ P
    · obtain ⟨n, -, e⟩ := asked i q
      rw [e]; exact calm.key i
    · rw [rest i q]; exact calm.key i
  · rcases o.events _ m with q | ⟨d', -, x, hx, j, -, _, _, q⟩
    · exact calm.still _ _ _ _ _ ⟨_, _, q⟩
    · rw [snt] at hx
      unfold asks at hx
      split_ifs at hx <;> cases hx
      cases q; exact hy _ _ _ rfl
  · have : opened K s t l (asks Φ place s P y k) z.2.1 z.1 d = none := (opened_none (no d hd)).trans (clear d)
    by_cases q : d ∈ t.parties
    · exact ((o.kept nd (Finset.mem_toList.2 q)).1 (no d hd)).2.trans this
    · exact (o.other (by simpa using q)).2.trans this
  · refine (o.events _ m).imp_right fun ⟨d', _, x, hx, j, _, _, _, q⟩ => ?_
    cases q
    exact (hK _).symm.trans (sent_some.1 hx).2.2.1
  · exact ((o.kept nd (Finset.mem_toList.2 (sub hd))).2 _ (yes d hd) d (mach d)).2 ((calm.holds d).2 hc)
/-- What the frames and the mail are after such a round, when the replies are changed to `said'`. -/
theorem Obeyed.after (hK : ∀ run, K.link run = run.unpair.1) {C p P y k held said held' u' c' said'} {z : Place (scheme Φ place)}
    (o : Obeyed g C p s P y k held z.2.2 said held' u' c') (sub : P ⊆ t.parties) (cov : t.Covers y) (b : Booked s k (past l z))
    (open' : ∀ d ∈ P, (u' d).isSome) :
    (∀ d ∈ P, heard K s t l (asks Φ place s P y k) z.2.1 u' said' d = said' d) ∧
    (∀ d, (d ∈ P → (said' d).isSome) → closed K s t l (asks Φ place s P y k) z.2.1 u' said' d = none) ∧
    ∀ f ∈ framesOf K s t l (asks Φ place s P y k) z.2.1 u' said', f.card ∈ P ∧ f.heard = said' f.card ∧
      (f.card ∉ C → said' f.card = said f.card → f.Kept) := by
  have yes : ∀ d ∈ P, sent K s t l (asks Φ place s P y k) z.2.1 d = some (Nat.pair s (k.count d), .inl y) := fun d h => by
    rw [sent_asks hK sub cov b]; exact if_pos h
  have one : ∀ d ∈ P, heard K s t l (asks Φ place s P y k) z.2.1 u' said' d = said' d := fun d h => by
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (open' d h)
    simp [heard, due_sent (yes d h), e]
  refine ⟨one, fun d h => ?_, fun f hf => ?_⟩
  · unfold closed
    split_ifs with q
    · rfl
    · exact (o.rest d fun m => q (by rw [one d m]; exact h m)).2
  · obtain ⟨-, a, e⟩ := mem_framesOf.1 hf
    have a := due_sub a
    have m : f.card ∈ P := not_not.1 fun q => by rw [(o.rest _ q).2] at a; cases a
    refine ⟨m, e, fun hc q => ?_⟩
    obtain ⟨y', u, v⟩ := o.kept _ m hc
    exact (kept_some (by rw [e, q, v])).2 ⟨y'.2, congrArg Prod.snd (Option.some.inj (a.symm.trans u))⟩

/-- Obedient cheaters with moves before each round and a change of the replies after it. -/
def meddled (s : ℕ) (next : G × (Fin N → G) → List (Record (scheme Φ place)) → Task (types F G N))
    (before : (Fin N → Option (Input (scheme Φ place))) → Prog (Move (scheme Φ place)) Move.Reply Unit)
    (change : (Fin N → Option (Option F × (G × G))) → Fin N → Option (Option F × (G × G))) : Cheaters (scheme Φ place) :=
  { obedient (S := scheme Φ place) s next with
    answer := fun ask b => do before ask; (fun y => (change y.1, y.2)) <$> (obedient (S := scheme Φ place) s next).answer ask b }
theorem obedient_eq (s next) : obedient (S := scheme Φ place) s next = meddled s next (fun _ => pure ()) id := by
  have : (fun ask b => do (fun _ => pure ()) ask; (fun y => (id y.1, y.2)) <$> (obedient (S := scheme Φ place) s next).answer ask b) =
      (obedient (S := scheme Φ place) s next).answer := by
    funext ask b
    exact Pg.map_id' _
  exact (congrArg (fun a => ({ obedient (S := scheme Φ place) s next with answer := a } : Cheaters (scheme Φ place))) this).symm
/-- One round beside such cheaters. `Pre` holds of the game after their own moves. -/
theorem runs_round (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x) {C p P y k held next before change} {z : Place (scheme Φ place)}
    (sub : P ⊆ t.parties) (cov : t.Covers y) (hy : ∀ h d a, y ≠ .reshare h d a) (set : Settled K s (past l z) z.1 z.2.2)
    (b : Booked s k (past l z)) (clear : ∀ d, z.1 d = none) {Pre : Config (scheme Φ place) → Prop}
    (pre : ∀ u, ∀ a ∈ (guarded (S := scheme Φ place) g K s M (past l z) (before (asks Φ place s P y k)) u z.2.2).support,
      a.1.2 = u ∧ Calm Φ place C p held a.2 ∧ Pre a.2) :
    Runs (S := scheme Φ place) g K M t l (meddled s next before change) (round s P y k) (z.2.2.log.pub, held, t.parties.toList) z
      fun x b' z' => x.2 = booked P k x.1 ∧ Rounded g K s M l P y k z x.1 z' ∧ ∃ c₁ said held' u', Pre c₁ ∧
        b' = (z'.2.2.log.pub, held', t.parties.toList) ∧ Obeyed g C p s P y k held c₁ said held' u' z'.2.2 ∧
        (∀ d ∈ P, x.1 d = change said d) ∧ (∀ d, (d ∈ P → (change said d).isSome) → z'.1 d = none) ∧
        ∀ f ∈ z'.2.1.flatten, f ∈ z.2.1.flatten ∨ f.card ∈ P ∧ f.heard = change said f.card ∧
          (f.card ∉ C → change said f.card = said f.card → f.Kept) := by
  intro w hw
  change w ∈ (guarded (S := scheme Φ place) g K s M (past l z) (before (sent K s t l (asks Φ place s P y k) z.2.1) >>= fun _ =>
    (fun y => (change y.1, y.2)) <$> (obedient (S := scheme Φ place) s next).answer (sent K s t l (asks Φ place s P y k) z.2.1)
      (z.2.2.log.pub, held, t.parties.toList)) (opened K s t l (asks Φ place s P y k) z.2.1 z.1) z.2.2).support at hw
  have pl := plays_of_guarded _ _ _ w hw
  have rd := rounded (said := w.1.1.1) hK free sub cov set b pl
  refine ⟨rfl, rd, ?_⟩
  obtain ⟨a, ha, hw⟩ := (guarded_bind _ _ _ _).1 hw
  obtain ⟨w', hw', rfl⟩ := (guarded_map _ _ _ _).1 hw
  have pa := plays_of_guarded _ _ _ a ha
  have snt : sent K s t l (asks Φ place s P y k) z.2.1 = _ := sent_asks hK sub cov b
  obtain ⟨e, calm, q⟩ := pre _ a (snt ▸ ha)
  have set' : Settled K s (past l (z.1, z.2.1, a.2)) z.1 a.2 := by
    have td := set.opened (t := t) (ask := asks Φ place s P y k) |>.plays pa
    refine ⟨⟨fun d x y q => by simp [clear] at q, td.frames, fun i run y' hl hs => ?_⟩, fun d x q => by simp [clear] at q⟩
    refine (td.started i run y' hl hs).imp_right fun ⟨v, q⟩ => ?_
    dsimp only at q
    rw [e] at q
    cases h : sent K s t l (asks Φ place s P y k) z.2.1 i with
    | none => exact ⟨v, (opened_none h).symm.trans q⟩
    | some x => rw [opened_sent h] at q; cases q
  obtain ⟨e₁, e₂, o⟩ := obeyed (z := (z.1, z.2.1, a.2)) (next := next) (M := M) hK free sub cov hy set' b calm clear (w := w')
    (by rw [e] at hw'; rw [show a.2.log.pub = z.2.2.log.pub from pa.pub]; exact hw')
  obtain ⟨h₁, h₂, h₃⟩ := o.after (z := (z.1, z.2.1, a.2)) (said' := change w'.1.1.1) hK sub cov b fun d hd => by
    obtain ⟨v, q, -⟩ := frame_of_sent (said := w'.1.1.1) (by rw [snt]; exact if_pos hd) pl
    exact Option.isSome_iff_exists.2 ⟨_, q⟩
  refine ⟨a.2, w'.1.1.1, w'.1.1.2.2.1, w'.1.2, q, Prod.ext e₁ (Prod.ext rfl e₂), o, h₁, h₂, fun f hf => ?_⟩
  exact (List.mem_append.1 hf).symm.imp_right (h₃ f)
theorem no_moves {fs C p held} {c : Config (scheme Φ place)} (calm : Calm Φ place C p held c) (u) :
    ∀ a ∈ (guarded (S := scheme Φ place) g K s M fs (pure ()) u c).support, a.1.2 = u ∧ Calm Φ place C p held a.2 ∧ a.2 = c := by
  intro a ha
  rw [guarded_pure] at ha
  subst ha; exact ⟨rfl, calm, rfl⟩
end Common.Threshold.Rounds.Frost
