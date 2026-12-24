import ExactSeeds.Robust.Proof.Join.BatchStep
/-! # The oracles, salts, and the acts and ends of a batch, call by call -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Batching
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Shares (Rg Wire)
open Engine (front parties memory)
open LowerBounds.Exact (law)
open SlotBatch.Joined.Proof.Ending (coupled_support coupled_then coupled_left coupled_map_left under_keeps_left under_keeps_right kept'
  law_leaves pure_inj forall₂_get forall₂_set get_set map_set_same)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {kn : Option (J a.2).Tables} {sd : G.accounts.veils.Said} {st : (J a.2).State}
  {T : Tapes (J a.2)} {T' : Tape G} {w : (J a.2).Inner' (h a.2) × Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h}

variable (E cap hid T T' w k x st kn sd) in
/-- The two answers to the call `c` are coupled. -/
abbrev Both (H : Bytes → Out) (s : Pair) (c : (J a.2).Calls) : Prop :=
  Coupled (Goal H cap s kn sd) 1 0 (lawWith (lowest (J a.2) (h a.2)) (honest H a s hid c st) (T, w))
    (lawWith (below J h H E cap a s hid) (clerk (.plain H E) (a, image a.2 s) c k) (x, T', ()))

theorem both_runs (r : Rel H s (⟨st, kn, sd⟩, T, w) (k, x, T', ())) (z : G.Hash) :
    Both E cap hid kn sd st T T' w k x H s (.inl (.inr (.inl z))) := by
  have e : lawWith (lowest (J a.2) (h a.2)) (honest H a s hid (.inl (.inr (.inl z))) st) (T, w) =
      (kept' (J a.2).laws (.inl z) T).map fun y => ((y.1, st), y.2, w) := by
    show lawWith _ ((·, st) <$> oracle z) _ = _
    rw [lawWith_map, oracle, lawWith_call, lowest_hash, PMF.map_comp]
    rfl
  have e' : lawWith (below J h H E cap a s hid) (clerk (.plain H E) (a, image a.2 s) (.inl (.inr (.inl z))) k) (x, T', ()) =
      (kept' G.uniform z T').map fun y => ((y.1, k), x, y.2, ()) := by
    show lawWith _ ((·, k) <$> call (R := Heard J h (.plain H E)) (.inl (.inr z))) _ = _
    rw [lawWith_map, lawWith_call]
    simp only [below, under, front]
    erw [lawWith_map, lawWith_call, under_keeps_right]
    simp only [PMF.map_comp]
    rfl
  obtain rfl : T' = fun y => T (.inl y) := r.tape.1
  rw [Both, e, e']
  exact ((kept_runs z T).mono (fun y y' q _ => .inr ⟨q.1, rel_tape r q.2.1 (r.tape.2.trans q.2.2.symm)⟩) le_rfl le_rfl).map
theorem both_accounts (r : Rel H s (⟨st, kn, sd⟩, T, w) (k, x, T', ())) (z : (J a.2).Hash) :
    Both E cap hid kn sd st T T' w k x H s (.inl (.inr (.inr z))) := by
  have e : lawWith (lowest (J a.2) (h a.2)) (honest H a s hid (.inl (.inr (.inr z))) st) (T, w) =
      (kept' (J a.2).laws (.inr z) T).map fun y => ((y.1, st), y.2, w) := by
    show lawWith _ ((·, st) <$> oracle' z) _ = _
    rw [lawWith_map, oracle', lawWith_call, lowest_hash, PMF.map_comp]
    rfl
  have e' : lawWith (below J h H E cap a s hid) (clerk (.plain H E) (a, image a.2 s) (.inl (.inr (.inr z))) k) (x, T', ()) =
      (kept' (J a.2).uniform z k.table).map fun y => ((y.1, { k with table := y.2 }), x, T', ()) := by
    show lawWith _ (k.counts (.plain H E) (call (R := Two (fun _ : Empty => Unit) Setup.Hash.Ans) (.inr z))) _ = _
    rw [Clerk.counts, serve_call, lawWith_map]
    unfold keeps kept'
    dsimp only
    cases k.table z with
    | some v => simp only [via_pure, lawWith_pure, PMF.pure_map]
    | none => simp only [via_map, via_sample, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  rw [Both, e, e', show k.table = fun y => T (.inr y) from r.tape.2]
  exact ((kept_accounts z T).mono (fun y y' q _ => .inr ⟨q.1, rel_tape r (r.tape.1.trans q.2.2.symm) q.2.1⟩) le_rfl le_rfl).map

variable (es : EngineStep) (ts : TidyStays) (rr : RulesRenamed) (ms : MarksStay) (f : (J a.2).Fits a.2) (f' : G.Fits)
  (r : Rel H s (⟨st, kn, sd⟩, T, w) (k, x, T', ())) (room : Room cap w.1 k x)
include es ts f f' r room

theorem both_hash (z) : Both E cap hid kn sd st T T' w k x H s (.inl (.inl z)) := by
  have e : clerk (.plain H E) (a, image a.2 s) (.inl (.inl z)) k = k.engine (.plain H E) (.inl z) >>= pure := (bind_pure _).symm
  rw [Both, e]
  exact engine_then es ts f f' (.inl z) nofun nofun r.tidy r.desks room (g := fun o => pure (o, st)) fun o o' w' k' x' y =>
    Coupled.pure fun _ => .inr ⟨y.alike, y.same r (.inl nofun) nofun⟩
theorem both_draw (i) : Both E cap hid kn sd st T T' w k x H s (.inr (.draw i)) := by
  refine engine_then es ts f f' (.inr (.draw _)) nofun nofun r.tidy r.desks room fun o o' w' k' x' y => ?_
  obtain rfl : o' = o := y.alike
  obtain ⟨g, rfl, count⟩ : ∃ g, o' = .salt g ∧ _ := watch_draw _ w _ y.mem
  have salts : k'.salts = fun j => (st.party j).salts := by rw [y.clerk]; exact funext fun j => (r.party j).salts.1
  cases g with
  | none =>
    have := y.rel r (.inl nofun) _ fun j => (congrFun count _).trans (r.party j).salts.2
    rw [← salts] at this
    exact Coupled.pure fun _ => .inr ⟨rfl, this⟩
  | some g =>
    have := y.rel r (.inl nofun) (update k'.salts i (k'.salts i + 1)) fun j => by
      have c (l : G.H) : w.1.desk.state.1.count ((J a.2).holder l) = (st.party l).salts := (r.party l).salts.2
      rw [show w'.1.desk.state.1.count = _ from count, salts]
      by_cases q : j = i
      · subst q; simp [c]
      · simp [update_of_ne q, update_of_ne ((J a.2).holder.injective.ne q), c]
    refine Coupled.pure fun _ => .inr ⟨rfl, ?_⟩
    convert this using 3
    simp only [Setup.State.put, salts]
    congr 1
    funext j
    by_cases q : j = i
    · subst q; simp
    · simp [update_of_ne q]
theorem both_pads (i n b) : Both E cap hid kn sd st T T' w k x H s (.inr (.pads i n b)) := by
  refine book_both r i n _ fun B B' eB eB' q _ => ?_
  rw [q]
  exact engine_then es ts f f' (.inr (.pads ..)) nofun nofun r.tidy r.desks room (g := fun o => pure (Setup.Answer.batch o, st))
    (g' := fun o => pure (Setup.Answer.batch o.1, o.2)) fun o o' w' k' x' y =>
      Coupled.pure fun _ => .inr ⟨congrArg Setup.Answer.batch y.alike, y.same r (.inl nofun) nofun⟩
theorem both_entry (i n) : Both E cap hid kn sd st T T' w k x H s (.inr (.entry i n)) := by
  refine book_both r i n _ fun B B' eB eB' q _ => ?_
  rw [q]
  exact engine_then es ts f f' (.inr (.entry ..)) nofun nofun r.tidy r.desks room (g := fun o => pure (Setup.Answer.batch o, st))
    (g' := fun o => pure (Setup.Answer.batch o.1, o.2)) fun o o' w' k' x' y =>
      Coupled.pure fun _ => .inr ⟨congrArg Setup.Answer.batch y.alike, y.same r (.inl nofun) nofun⟩
include rr ms
theorem both_root (i n g) : Both E cap hid kn sd st T T' w k x H s (.inr (.root i n g)) := by
  refine waiting_both r i n _ fun B B' eB eB' hj q q' => ?_
  rw [q]
  refine engine_then es ts f f' (.inr (.root ..)) nofun nofun r.tidy r.desks room fun o o' w' k' x' z => ?_
  obtain rfl : o' = o := z.alike
  have r' := z.same r (.inl nofun) nofun
  have eB'' : (k'.books i)[n]? = some B' := by rw [z.clerk]; exact eB'
  have said := rel_said ms f f' r' eB eB'' hj B.said
  rw [show { B' with said := B.said } = B' by rw [← q'.2]] at said
  cases o' with
  | stop => exact fails_goal rr ms f f' r' eB eB'' hj _
  | _ => exact Coupled.pure fun u => .inr ⟨rfl, said u⟩
theorem both_list (i n g) : Both E cap hid kn sd st T T' w k x H s (.inr (.list i n g)) := by
  refine waiting_both r i n _ fun B B' eB eB' hj q q' => ?_
  rw [q]
  refine engine_then es ts f f' (.inr (.list ..)) nofun nofun r.tidy r.desks room fun o o' w' k' x' z => ?_
  obtain rfl : o' = o := z.alike
  have r' := z.same r (.inl nofun) nofun
  have eB'' : (k'.books i)[n]? = some B' := by rw [z.clerk]; exact eB'
  have said := rel_said ms f f' r' eB eB'' hj B.said
  rw [show { B' with said := B.said } = B' by rw [← q'.2]] at said
  cases o' with
  | stop => exact fails_goal rr ms f f' r' eB eB'' hj _
  | _ => exact Coupled.pure fun u => .inr ⟨rfl, said u⟩
omit es ts f f' r room rr ms in
/-- A reply changes the list of replies only, by a rule on the input and this list. -/
theorem hears_said {B B' : (J a.2).Book} (q : B'.x = B.x ∧ B'.said = B.said) (e o) :
    B'.hears e o = { B' with said := (B.hears e o).said } := by
  obtain ⟨y, _, _, _, l, _⟩ := B
  obtain ⟨y', _, _, _, l', _⟩ := B'
  obtain ⟨rfl, rfl⟩ : y' = y ∧ l' = l := q
  cases o <;> try rfl
  all_goals
    simp only [Book.hears]
    cases (J a.2).X.parse y' with
    | none => rfl
    | some z =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases (J a.2).X.read z.prog (l'.length + 1) e <;> rfl
theorem both_round (i n e) : Both E cap hid kn sd st T T' w k x H s (.inr (.round i n e)) := by
  refine waiting_both r i n _ fun B B' eB eB' hj q q' => ?_
  rw [q]
  refine engine_then es ts f f' (.inr (.reply ..)) nofun nofun r.tidy r.desks room fun o o' w' k' x' z => ?_
  obtain rfl : o' = o := z.alike
  have r' := z.same r (.inl nofun) nofun
  have eB'' : (k'.books i)[n]? = some B' := by rw [z.clerk]; exact eB'
  have said := rel_said ms f f' r' eB eB'' hj (B.hears e o').said
  rw [← hears_said q', ← hears_said ⟨rfl, rfl⟩] at said
  cases o' with
  | stop => exact fails_goal rr ms f f' r' eB eB'' hj _
  | _ => exact Coupled.pure fun u => .inr ⟨rfl, said u⟩
theorem both_opens (i n) : Both E cap hid kn sd st T T' w k x H s (.inr (.opens i n)) := by
  refine book_both r i n _ fun B B' eB eB' q _ => ?_
  rw [q]
  refine engine_then es ts f f' (.inr (.open ..)) nofun nofun r.tidy r.desks room fun o o' w' k' x' z => ?_
  obtain rfl : o' = o := z.alike
  have r' := z.same r (.inl nofun) nofun
  cases o' with
  | opened o =>
    have hw : k'.waits i n = true ↔ (st.party i).mind.joined n = some true := (r'.party i).waits n
    dsimp only
    by_cases hj : (st.party i).mind.joined n = some true
    · rw [if_pos hj, if_pos (hw.2 hj)]
      exact fails_goal rr ms f f' r' eB (by rw [z.clerk]; exact eB') hj _
    · rw [if_neg hj, if_neg fun z => hj (hw.1 z)]
      exact Coupled.pure fun _ => .inr ⟨rfl, r'⟩
  | _ => exact Coupled.pure fun _ => .inr ⟨rfl, r'⟩
theorem both_ready (i n y) : Both E cap hid kn sd st T T' w k x H s (.inr (.ready i n y)) := by
  refine waiting_both r i n _ fun B B' eB eB' hj q _ => ?_
  rw [q]
  refine engine_then es ts f f' (.inr (.ready ..)) nofun nofun r.tidy r.desks room fun o o' w' k' x' z => ?_
  obtain rfl : o' = o := z.alike
  by_cases done : o' = .done
  · subst done
    have m := moves_moved z.moves
    refine engine_then es ts f f' (.inr (.result ..)) nofun nofun z.tidy z.desks (room_move room m (by rw [z.clerk]) z.still)
      fun o o' w'' k'' x'' z' => ?_
    obtain ⟨out, out', rfl, rfl, ho⟩ := z'.alike
    have m' := moves_moved z'.moves
    refine ends_goal rr ms f f' r eB eB' hj z'.tidy (m.quiet m') z'.desks (still_trans z.still z'.still) (by rw [z'.clerk, z.clerk])
      (funext fun j => ?_) ho (fun u => ?_) ?_
    · exact (z'.moves.count j nofun).1.trans (z.moves.count j nofun).1
    · rw [m'.others _ _ (by simp [runOf])]
      exact watch_result _ _ w' _ z'.mem out rfl u
    · rw [show out'.isSome = out.isSome by simpa using congrArg Option.isSome ho]
  · have r' := z.same r (.inr ((watch_ready _ _ _ w _ z.mem).resolve_left done)) nofun
    cases o' with
    | done => exact (done rfl).elim
    | _ => exact Coupled.pure fun _ => .inr ⟨rfl, r'⟩
omit es ts room in
theorem both_fail (i n) : Both E cap hid kn sd st T T' w k x H s (.inr (.fail i n)) :=
  waiting_both r i n _ fun _ _ eB eB' hj _ _ => fails_goal rr ms f f' r eB eB' hj _
end ExactSeeds.Robust.Join.Proof.Batching
