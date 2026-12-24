import ExactSeeds.SlotBatch.Proof.Joined.BatchStep
/-! # The oracles, the known streams, salts, and the rounds and ends of a batch -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine Rg Wire)
open SlotRuns.Engine (front parties memory)
open SeedEngine.Setting (Call)
open LowerBounds.Exact (law)
open Protocol (Local)
namespace Ending

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {k₀ : ℕ}

theorem batch_goal (es : EngineStep) (ts : TidyStays) (rr : RulesRenamed) (ms : MarksStay) (S : Set J C a k₀) (c : (J a.2).Calls)
    {st : (J a.2).State} {T : Tape G} {w : (J a.2).Inner (h a.2) × Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h}
    (hc : match c with
      | .inl _ | .inr (.fix ..) | .inr (.draw _) | .inr (.join ..) | .inr (.round ..) | .inr (.verdict ..) | .inr (.fail ..) => True
      | _ => False)
    (r : Rel H C s (st, T, w) (k, x, T, ())) (room : Room C cap w.1 k x) :
    Coupled (Goal H C cap s) 1 0 (lawWith (lower (J a.2) (h a.2)) (host H C a s (moved C hid) c st) (T, w))
      (lawWith (below J h H E C cap a s hid) (clerk (.plain H E) c k) (x, T, ())) := by
  rcases c with (z | z) | c
  · have e : clerk (.plain H E) (.inl (.inl z)) k = k.engine (.plain H E) (.hash z) >>= pure := (bind_pure _).symm
    rw [e]
    refine engine_then es ts S (.hash z) T (fun _ _ _ y => nomatch y) (fun _ y => nomatch y) r.tidy r.desks room
      (f := fun o => pure (o, st)) fun o o' w' k' x' y => Coupled.pure fun _ => .inr ⟨y.alike, ?_⟩
    exact y.same r (fun _ _ _ y => nomatch y) fun _ y => nomatch y
  · have e : lawWith (lower (J a.2) (h a.2)) (host H C a s (moved C hid) (.inl (.inr z)) st) (T, w) =
        (kept' G.uniform z T).map fun y => ((y.1, st), y.2, w) := by
      show lawWith _ ((·, st) <$> oracle z) _ = _
      rw [lawWith_map, oracle, lawWith_call, lower, under_keeps_right, PMF.map_comp]
      rfl
    have e' : lawWith (below J h H E C cap a s hid) (clerk (.plain H E) (.inl (.inr z)) k) (x, T, ()) =
        (kept' G.uniform z T).map fun y => ((y.1, k), x, y.2, ()) := by
      show lawWith _ ((·, k) <$> call (R := Told J h (.plain H E)) (.inl (.inr z))) _ = _
      rw [lawWith_map, lawWith_call]
      simp only [below, under, front]
      erw [lawWith_map, lawWith_call, under_keeps_right]
      simp only [PMF.map_comp]
      rfl
    rw [e, e']
    exact ((Coupled.refl _).mono (fun y y' q _ => .inr ⟨by rw [q], by subst q; exact { r with tape := rfl }⟩) le_rfl le_rfl).map
  cases c with
  | fix t u key =>
    obtain ⟨m, ss⟩ := x
    have hk : k.known = none ↔ st.known = none := by
      rw [show k.known = _ from r.known]; exact Option.map_eq_none_iff
    simp only [host, clerk]
    by_cases z : st.known = none
    · rw [if_pos z, if_pos (hk.2 z), lawWith_seq, below_fix _ _ (r.desks.known.1.2 (hk.2 z)), PMF.pure_bind]
      have r₂ := rel_fix ms S r z u key
      have e : ((fun y => ((.done : (J a.2).Answer), { y.2 with known := some u })) <$> k.engine (.plain H E) (.fix t)) =
          Clerk.engine (.plain H E) { k with known := some u } (.fix t) >>= fun y => pure (Answer.done, y.2) := by
        simp only [Clerk.engine, Functor.map_map, bind_pure_comp]
        rw [simulate_fix (k.back _) (Clerk.back _ { k with known := some u })]
      erw [e]
      refine engine_then es ts S (.fix t) T (fun _ _ _ y => nomatch y) (fun _ _ => Option.some_ne_none _) r₂.tidy r₂.desks { room with }
        (f := fun _ => pure (Answer.done, { st with known := some (u, key) })) fun o o' w' k' x' y => Coupled.pure fun _ => .inr ⟨rfl, ?_⟩
      exact y.same r₂ (fun _ _ _ y => nomatch y) fun _ y => nomatch y
    · rw [if_neg z, if_neg fun y => z (hk.1 y)]
      exact Coupled.pure fun _ => .inr ⟨rfl, r⟩
  | draw i =>
    simp only [host, clerk]
    refine engine_then es ts S (.draw _) T (fun _ _ _ y => nomatch y) (fun _ y => nomatch y) r.tidy r.desks room
      fun o o' w' k' x' y => ?_
    obtain rfl : o' = o := y.alike
    have count := watch_draw _ w _ y.mem
    have salts : k'.salts = fun j => (st.party j).salts := by rw [y.clerk]; exact funext fun j => (r.party j).salts.1
    cases o' with
    | none =>
      have := y.rel r (fun _ _ _ y => nomatch y) _ fun j => (congrFun count _).trans (r.party j).salts.2
      rw [← salts] at this
      exact Coupled.pure fun _ => .inr ⟨rfl, this⟩
    | some g =>
      have := y.rel r (fun _ _ _ y => nomatch y) (update k'.salts i (k'.salts i + 1)) fun j => by
        have c (l : G.H) : w.1.desk.state.1.count ((J a.2).holder l) = (st.party l).salts := (r.party l).salts.2
        rw [show w'.1.desk.state.1.count = _ from count, salts]
        by_cases q : j = i
        · subst q; simp [c]
        · simp [update_of_ne q, update_of_ne ((J a.2).holder.injective.ne q), c]
      refine Coupled.pure fun _ => .inr ⟨rfl, ?_⟩
      convert this using 2
      simp only [State.put, salts]
      congr 1
      funext j
      by_cases q : j = i
      · subst q; simp
      · simp [update_of_ne q]
  | join i n y =>
    simp only [host, clerk]
    refine waiting_both r i n _ fun B B' eB eB' hj q => ?_
    rw [q]
    refine engine_then es ts S (.join ..) T (fun _ _ _ y => nomatch y) (fun _ y => nomatch y) r.tidy r.desks room
      fun o o' w' k' x' z => ?_
    obtain rfl : o' = o := z.alike
    have r' := z.same r (fun _ _ _ y => nomatch y) fun _ y => nomatch y
    cases o' with
    | stop => exact fails_goal rr ms S r' eB (by rw [z.clerk]; exact eB') hj
    | _ => exact Coupled.pure fun _ => .inr ⟨rfl, r'⟩
  | round i n y =>
    simp only [host, clerk]
    refine waiting_both r i n _ fun B B' eB eB' hj q => ?_
    rw [q]
    refine engine_then es ts S (.reply ..) T (fun _ _ _ y => nomatch y) (fun _ y => nomatch y) r.tidy r.desks room
      fun o o' w' k' x' z => ?_
    obtain rfl : o' = o := z.alike
    have r' := z.same r (fun _ _ _ y => nomatch y) fun _ y => nomatch y
    cases o' with
    | stop => exact fails_goal rr ms S r' eB (by rw [z.clerk]; exact eB') hj
    | _ => exact Coupled.pure fun _ => .inr ⟨rfl, r'⟩
  | verdict i n y =>
    simp only [host, clerk]
    refine waiting_both r i n _ fun B B' eB eB' hj q => ?_
    rw [q]
    refine engine_then es ts S (.verdict ..) T (fun _ _ _ y => nomatch y) (fun _ y => nomatch y) r.tidy r.desks room
      fun o o' w' k' x' z => ?_
    have m := moves_moved z.moves
    refine engine_then es ts S (.result ..) T (fun _ _ _ y => nomatch y) (fun _ y => nomatch y) z.tidy z.desks
      (room_move room m (by rw [z.clerk]) z.still) fun out out' w'' k'' x'' z' => ?_
    have m' := moves_moved z'.moves
    refine ends_goal rr ms S r eB eB' hj z'.tidy (m.quiet m') z'.desks
      ⟨⟨z'.still.mem.1.trans z.still.mem.1, z'.still.mem.2.1.trans z.still.mem.2.1, z'.still.mem.2.2.1.trans z.still.mem.2.2.1,
        z'.still.mem.2.2.2.trans z.still.mem.2.2.2⟩, z'.still.state.1.trans z.still.state.1,
        z'.still.state.2.1.trans z.still.state.2.1, z'.still.state.2.2.1.trans z.still.state.2.2.1,
        z'.still.state.2.2.2.trans z.still.state.2.2.2⟩ (by rw [z'.clerk, z.clerk]) (funext fun j => ?_) z'.alike fun u => ?_
    · exact (z'.moves.count j fun _ y => nomatch y).1.trans (z.moves.count j fun _ y => nomatch y).1
    · rw [m'.others _ _ (by simp [runOf])]
      exact watch_result _ _ w' _ z'.mem u
  | fail i n =>
    simp only [host, clerk]
    exact waiting_both r i n _ fun B B' eB eB' hj _ => fails_goal rr ms S r eB eB' hj
  | _ => exact hc.elim
end Ending

theorem stepBatch_of (es : EngineStep) (ts : TidyStays) (rr : RulesRenamed) (us : UsableStays) (ms : MarksStay)
    (rt : ResponseTrue) : StepBatch := by
  intro Γ G J h H E C cap a s hid k₀ S c ⟨st, T, w⟩ ⟨k, x, T', ⟨⟩⟩ hc r nb
  obtain rfl : T' = T := r.tape
  have room := (rt Γ G J h H E C cap a s hid k₀ S _ _ r).1 (not_lt.1 fun z => nb (.inr (.inr z)))
  have usable := lawWith_leaves (h := Ending.lower (J a.2) (h a.2)) (us Γ G (J a.2) H C a s (moved C hid) a.2 k₀ c st S.batches
    (fun i => ⟨(r.party i).usable, _, _, (r.party i).minds⟩) (Ending.no_books r)) (T', w)
  exact (Ending.coupled_support (Ending.batch_goal es ts rr ms S c
    (by rcases c with _ | c; exacts [trivial, by cases c <;> exact hc]) r room) fun y hy _ z => z (usable y hy)).map
end ExactSeeds.SlotBatch.Joined.Proof
