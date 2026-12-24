import Graupel.Release.Main
import Graupel.Turns.Request.Proof.Bounds
import Graupel.Turns.Request.Statement.Release
/-! # Graupel on request: the relay keeps the record of releases -/
noncomputable section
namespace Graupel.OnRequest
namespace Rule
open Classical Function Common Common.Threshold
variable {τ : Types} {O α β L : Type} {RO : O → Type} {S : Scheme τ O RO} {W : Rule S} {M : Model S} (V : W.Recall)
def noted (M : Model S) (ent : Config S → (x : Move S) → x.Reply → List L) (x : Move S) (g : Config S × List L) :
    Prog O RO (x.Reply × Config S × List L) := (fun r => (r.1, r.2, ent g.1 x r.1 ++ g.2)) <$> M.answer x g.1
theorem asks_any {σ : Type} (ans : (x : Move S) → σ → Prog O RO (x.Reply × σ)) (i run) (l : List W.Ask) {k : τ.Id → Option W.Store} {s}
    (e : k i = some s) (g : σ) : ∃ r : List (Option (W.Out × List (Note τ))),
    (l.mapM fun a => stepping i run (.inr (.inr a))).serve (fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (W.host x u.1).serve ans u.2) (k, g) =
      pure (r, update k i (some (W.serveAll l s).2), g) ∧ r.filterMap (Option.map (·.1)) = (W.serveAll l s).1 := by
  induction l generalizing k s with
  | nil => exact ⟨[], by simp [serveAll, ← e], rfl⟩
  | cons a l ih =>
    obtain ⟨r, u, v⟩ := ih (k := update k i (some (W.serve a s).2)) (update_self ..)
    refine ⟨some ((W.serve a s).1, []) :: r, ?_, congrArg (List.cons _) v⟩
    rw [List.mapM_cons, serve_seq, serve_call, host_ask e]
    simp only [serve_pure, map_pure, pure_bind, serve_seq, u, update_idem]
    rfl
/-- Recall.inStep, over a game with a record. -/
theorem Recall.inStepNoted {J : W.Store → W.Store → Prop} {f : S.Out → S.Out} (h : ∀ run x y e s, J e s → let l := V.asks run (W.sent y) e
      V.join (W.sent y) (W.serveAll l (W.keep run x y s)).1 = f y ∧
      J (W.serveAll l (W.keep run x (f y) e)).2 (W.serveAll l (W.keep run x y s)).2) (ent : Config S → (x : Move S) → x.Reply → List L)
    (h0 : ∀ g i run x, ent g (.step i run x) none = []) (h1 : ∀ g i, ent g (.corrupt i) none = []) :
    InStep (fun x (u : (τ.Id → W.Store) × (τ.Id → Option W.Store) × Config S × List L) => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (V.host x u.1).serve (fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (W.host x u.1).serve (noted M ent) u.2) u.2)
      (fun x g => (through f x).serve (noted M ent) g) β
      (fun u s => u.2.2 = s ∧ ∀ i, if s.1.log.Corrupt i then u.2.1 i = none else ∃ s, u.2.1 i = some s ∧ J (u.1 i) s) := by
  rintro x ⟨e, k, g, l⟩ _ κ κ' ⟨rfl, t⟩ u
  dsimp only at t ⊢
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rw [through, serve_call]
    swap; · nofun
    exact .right (call z) fun r => u r _ _ ⟨rfl, t⟩
  · have ti := t i
    rw [V.host_step, serve_seq, serve_call, through, serve_map, serve_call, bind_map_left, bind_map_left]
    split_ifs at ti with bad
    · rw [host_bad ti, noted, Model.answer, if_neg fun c => c.1 bad]
      simp only [map_pure, pure_bind, h0, List.nil_append]
      exact u none _ _ ⟨rfl, t⟩
    obtain ⟨s, ek, j⟩ := ti
    rw [host_whole ek, serve_map, serve_call, bind_map_left, bind_map_left, LawfulMonad.bind_assoc, noted, bind_map_left, bind_map_left, Model.answer]
    by_cases c : ¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)
    · simp only [if_pos c, LawfulMonad.bind_assoc]
      refine .right _ fun v => .right _ fun y => ?_
      obtain ⟨r, er, ej⟩ := asks_any (noted M ent) i run (V.asks run (W.sent y.1.1.1) (e i))
        (k := update k i (some (W.keep run x y.1.1.1 s))) (update_self ..)
        (⟨g.log.add (.step i run x y.1.1.1 y.1.1.2), update g.state i y.1.2, y.2⟩, ent g (.step i run x) (some y.1.1) ++ l)
      obtain ⟨h₁, h₂⟩ := h run x y.1.1.1 (e i) s j
      simp only [pure_bind, Option.map_some, Option.elim, serve_seq, er, serve_pure, ej, h₁, update_idem]
      refine u _ _ _ ⟨rfl, fun i' => ?_⟩
      by_cases m : i' = i
      · subst m
        rw [if_neg (mt corrupt_add.1 bad)]
        simpa using h₂
      · simpa only [corrupt_add, update_of_ne m] using t i'
    · rw [if_neg c]
      simp only [pure_bind, h0, List.nil_append]
      refine u none _ _ ⟨rfl, ?_⟩
      simpa [← ek] using t
  · have ti := t i
    rw [V.host_corrupt, serve_map, serve_call, through, serve_call]
    swap; · nofun
    split_ifs at ti with bad
    · rw [host_bad' ti, noted, Model.answer, if_neg fun c => c.2 bad]
      simp only [map_pure, pure_bind, h1, List.nil_append]
      exact u none _ _ ⟨rfl, t⟩
    obtain ⟨s, ek, j⟩ := ti
    rw [Rule.host_corrupt ek, serve_map, serve_call, noted, Model.answer]
    split_ifs with c
    · refine u (some (g.state i)) (e, update k i none, _) _ ⟨rfl, fun i' => ?_⟩
      by_cases m : i' = i
      · subst m; simp [Log.Corrupt, Log.add]
      · have : (g.log.add (.corrupt i)).Corrupt i' ↔ g.log.Corrupt i' := by simp [Log.Corrupt, Log.add, m]
        simpa only [this, update_of_ne m] using t i'
    · exact u none _ _ ⟨rfl, t⟩
  · rw [V.host_ideal, serve_map, serve_call, through, serve_call, Rule.host_ideal, serve_map, serve_call, noted,
      bind_map_left, bind_map_left, bind_map_left, bind_map_left, bind_map_left, bind_map_left, Model.answer]
    swap; · nofun
    split_ifs
    · rw [bind_map_left, bind_map_left]
      exact .right _ fun r => u _ _ _ ⟨rfl, t⟩
    · exact u none _ _ ⟨rfl, t⟩
end Rule
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {F : Primitives E} {T N : ℕ}
/-- What the proof uses of a record ent of Graupel's game and of its form ent' at the locks. -/
structure Record (ent : Config (Graupel.scheme F T N) → (x : Move (Graupel.scheme F T N)) → x.Reply → List Release.Entry)
    (ent' : Config (Graupel.scheme F T N) → (x : Move (scheme F T N)) → x.Reply → List Release.Entry) : Prop where
  state : ∀ {g g'}, g.state = g'.state → ∀ x r, ent' g x r = ent' g' x r
  host : ∀ x k g l, ((rule F T N).host x k).serve (Rule.noted (Graupel.model F T N) ent) (g, l) =
    (fun r => (r.1, r.2, ent' g x r.1.1 ++ l)) <$> ((rule F T N).host x k).serve (Graupel.model F T N).answer g
theorem entries_read (g i run x) (y : Option (Output × List (Note types))) :
    Release.entries F T N g (.step i run x) (y.map fun y => (read (sent y.1), y.2)) = Release.entries F T N g (.step i run x) y := by
  rcases x with c | (_ | _ | _ | _ | _ | _ | v') <;> rcases y with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> rfl
theorem clear_read (κ g i run x) (y : Option (Output × List (Note types))) : Release.clearEntries F T N κ g (.step i run x)
    (y.map fun y => (read (sent y.1), y.2)) = Release.clearEntries F T N κ g (.step i run x) y := by
  rcases x with c | (_ | _ | _ | _ | _ | _ | v') <;> rcases y with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> rfl
theorem record : Record (Release.entries F T N) (entries F T N) := by
  refine ⟨fun {g g'} h x r => ?_, fun x k g l => ?_⟩
  · obtain ⟨_, s, _⟩ := g
    obtain ⟨_, s', _⟩ := g'
    cases h
    unfold entries Release.entries
    split
    · split <;> rfl
    · rfl
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rfl
  · rcases e : k i with _ | s
    · rw [Rule.host_bad e]
      rcases x with c | (_ | _ | _ | _ | _ | _ | _) | a <;> rfl
    rcases x with c | x | a
    · erw [Rule.host_whole e run (.inl c)]
      simp only [serve_map, serve_call, Rule.noted, Functor.map_map]
      rfl
    · erw [Rule.host_whole e run (.inr x)]
      simp only [serve_map, serve_call, Rule.noted, Functor.map_map]
      exact congrArg (· <$> _) (funext fun r => congrArg (fun y => (_, _, y ++ l))
        ((entries_read g i run _ r.1).symm.trans (congrArg _ (by cases r.1 <;> rfl))))
    · rw [Rule.host_ask e]; rfl
  · rcases e : k i with _ | s
    · rw [Rule.host_bad' e]; rfl
    · rw [Rule.host_corrupt e]
      simp only [serve_map, serve_call, Rule.noted, Functor.map_map]
      rfl
  · exact x.elim
theorem clear_record (κ) : Record (Release.clearEntries F T N κ) (clearEntries F T N κ) := by
  refine ⟨fun {g g'} h x r => ?_, fun x k g l => ?_⟩
  · obtain ⟨_, s, _⟩ := g
    obtain ⟨_, s', _⟩ := g'
    cases h
    unfold clearEntries Release.clearEntries
    split
    · split <;> rfl
    · rfl
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rfl
  · rcases e : k i with _ | s
    · rw [Rule.host_bad e]
      rcases x with c | (_ | _ | _ | _ | _ | _ | _) | a <;> rfl
    rcases x with c | x | a
    · erw [Rule.host_whole e run (.inl c)]
      simp only [serve_map, serve_call, Rule.noted, Functor.map_map]
      rfl
    · erw [Rule.host_whole e run (.inr x)]
      simp only [serve_map, serve_call, Rule.noted, Functor.map_map]
      exact congrArg (· <$> _) (funext fun r => congrArg (fun y => (_, _, y ++ l))
        ((clear_read κ g i run _ r.1).symm.trans (congrArg _ (by cases r.1 <;> rfl))))
    · rw [Rule.host_ask e]; rfl
  · rcases e : k i with _ | s
    · rw [Rule.host_bad' e]; rfl
    · rw [Rule.host_corrupt e]
      simp only [serve_map, serve_call, Rule.noted, Functor.map_map]
      rfl
  · exact x.elim
theorem goal_cut (l f) (g : Config (Graupel.scheme F T N)) :
    Release.goal F T N l f { g with log := (rule F T N).cut g.log } = Release.goal F T N l f g := by
  have a := agree_cut (M := Graupel.model F T N) (W := rule F T N) (w := g.log)
  have r : Release.Released F T N l ((rule F T N).cut g.log) = Release.Released F T N l g.log := by
    funext y z c r; simp only [Release.Released, cut_finished, a.started]
  simp only [Release.goal, Model.forged, cut_valid, a.new, r]
/-- From any first states on, the game on request and the relay in Graupel's game give the same verdict. -/
theorem Record.relay {ent ent'} (h : Record (F := F) (T := T) (N := N) ent ent') (C : Finset Party) (A : Player F T N (Forgery types)) (pub)
    (st : Party → State E) : Prog.Same
    ((A (pub, fun i => if i ∈ C then some (st i, (rule F T N).empty) else none)).serve (noting F T N ent')
      (⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, (rule F T N).empty), ()⟩, []) >>= fun r => Release.goal F T N r.2.2 r.1 (seen F T N r.2.1))
    ((relay F T N A (pub, fun i => if i ∈ C then some (st i) else none)).serve (Rule.noted (Graupel.model F T N) ent)
      (⟨⟨pub, C.toList.map .corrupt⟩, st, ()⟩, []) >>= fun r => Release.goal F T N r.2.2 r.1 r.2.1) := by
  have run : (rule F T N).relay.run A (pub, fun i => if i ∈ C then some (st i) else none) = Prod.fst <$>
      (A (pub, fun i => if i ∈ C then some (st i, (rule F T N).empty) else none)).serve (rule F T N).host
        fun i => if i ∈ C then none else some (rule F T N).empty := by
    refine congrArg₂ (fun x y => Prod.fst <$> (A (pub, x)).serve (rule F T N).host y) (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases m : i ∈ C <;> simp [m] <;> exact ⟨_, rfl, rfl⟩
  rw [OnRequest.relay, run, serve_map, serve_serve_pair, bind_map_left, bind_map_left]
  refine InStep.serve (I := fun s u => (rule F T N).Tied s.1 (u.1, u.2.1) ∧ s.2 = u.2.2) (fun x s ⟨k, g, l⟩ κ κ' ⟨t, e⟩ u => ?_) _
    ⟨⟨rfl, Rule.matches_start _, fun _ => rfl, rfl, fun i => if_congr (by simp [Log.Corrupt]) rfl rfl⟩, rfl⟩
    fun a s ⟨k, g, l⟩ ⟨t, e⟩ => .of_eq ?_
  · dsimp only at t e ⊢
    rw [← goal_cut l a g, e, seen, t.log, funext t.state, t.shared]
  · dsimp only at t e ⊢
    rw [h.host, noting, bind_map_left, bind_map_left, bind_map_left]
    have := Rule.inStep (W := rule F T N) (M := Graupel.model F T N) cut_allows (fun _ => rfl) x s.1 (k, g)
      (fun r => κ (r.1, r.2, ent' (seen F T N s.1) x r.1 ++ s.2)) (fun r => κ' (r.1, r.2.1, r.2.2, ent' g x r.1 ++ l)) t
      fun r _ _ tied => u r _ _ ⟨tied, by rw [e, h.state (g := seen F T N s.1) (g' := g) (funext t.state)]⟩
    rwa [Rule.joined, bind_map_left] at this
theorem pass_relay (C A) : forgePass F T N C A = Release.forge F T N C (relay F T N A) := by
  refine Prog.Same.pr ?_ _
  unfold Release.play
  simp only [LawfulMonad.bind_assoc, bind_map_left]
  exact .right _ fun d => record.relay C A d.1 d.2.1
theorem atPass : AtPass := ⟨fun _ _ _ _ => pass_relay, fun E F T N C ε A qH M a b c e r u =>
  (pass_relay C A).trans_le (unforgeable_at_release E F T N C ε _ qH M a b c e r u.relay), fun E F T N C ε _ q d h M a b c e r u m =>
  ((pass_relay C _).trans (Prog.Same.pr (.left (.right _ fun _ => .serve (.of_alike (alike_relay u _)) _ _) _) _)).trans_le
    (quantum_unforgeable_at_release E F T N C ε _ q d h M a b c e r (caps_relay u) (sends_relay u m))⟩
theorem clear_relay (C A) : forgeClear F T N C A = Release.forgeClear F T N C (relay F T N A) := by
  refine Prog.Same.pr (.right _ fun κ => ?_) _
  unfold Release.fromKeys dealing
  simp only [LawfulMonad.bind_assoc, pure_bind]
  exact .right _ fun a => .right _ fun K => (clear_record κ).relay C A _ _
theorem pass_with (C A) : forgePass F T N C A = forgeWith F T N (fun _ => entries F T N) C A := by
  simp only [forgePass, forgeWith, dealing, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind]
  rfl
theorem inClear : InClear := ⟨fun E F T N C A => ⟨pass_with C A, clear_relay C A, fun ε a b c => by
  rw [clear_relay, pass_relay]; exact (release_in_clear E F T N C _).2 ε a b c⟩, fun E F T N C ε A qH M a b c e r u =>
  (clear_relay C A).trans_le ((unforgeable_in_clear E F T N C ε M a b c e r).1 _ qH u.relay), fun E F T N C ε _ q d h M a b c e r u m =>
  ((clear_relay C _).trans (Prog.Same.pr (.right _ fun _ => .right _ fun _ => .right _ fun _ =>
    .left (.serve (.of_alike (alike_relay u _)) _ _) _) _)).trans_le
    ((unforgeable_in_clear E F T N C ε M a b c e r).2 _ q d h (caps_relay u) (sends_relay u m))⟩
theorem clear_le (C : Finset Party) (A) {ε : ℝ} (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε) :
    forgeClear F T N C A ≤ forgePass F T N C A + ε :=
  sub_le_iff_le_add'.1 (abs_le.1 ((inClear.1 E F T N C A).2.2 ε (by omega) pos right)).2
theorem fromStandard : PassFromStandard := fun x hx =>
  have one {y} (h : Release.UnforgeableWith x y) : PassWith x y := fun E F T N C ε A qH M a b c e r u =>
    have := (pass_relay C A).trans_le (h E F T N C ε _ qH M a b c e r u.relay)
    ⟨this, (clear_le C A c e r).trans ((add_le_add this le_rfl).trans_eq (by unfold bound; ring))⟩
  ⟨fun y hy => ⟨one ((release_from_standard x hx).1 y hy).1, fun E F T N C ε B q d h M a b c e r u m =>
    have := ((pass_relay C _).trans (Prog.Same.pr (.left (.right _ fun _ => .serve (.of_alike (alike_relay u _)) _ _) _) _)).trans_le
      (((release_from_standard x hx).1 y hy).2 E F T N C ε _ q d h M a b c e r (caps_relay u) (sends_relay u m))
    ⟨this, (clear_le C _ c e r).trans ((add_le_add this le_rfl).trans (Release.quantum_step _ _ _ _ _ (by unfold calls; positivity) e))⟩⟩,
    fun n pre S a b => one ((release_from_standard x hx).2 n pre S a b)⟩
section
variable (V : (rule F T N).Recall) {J : Store → Store → Prop} {f : Output → Output} (j : J (rule F T N).empty (rule F T N).empty)
  (h : ∀ run x y e s, J e s → let l := V.asks run (sent y) e
    V.join (sent y) ((rule F T N).serveAll l (keep run x y s)).1 = f y ∧
    J ((rule F T N).serveAll l (keep run x (f y) e)).2 ((rule F T N).serveAll l (keep run x y s)).2)
include j h
/-- The relay around a way V to ask shows the adversary Graupel's game, with each message changed by f. -/
theorem recalled {ent} (h0 : ∀ g i run x, ent g (.step i run x) none = []) (h1 : ∀ g i, ent g (.corrupt i) none = []) (C : Finset Party)
    (A : Adversary F T N) (pub) (st : Party → State E) : Prog.Same
    ((relay F T N (V.atOnce.run A) (pub, fun i => if i ∈ C then some (st i) else none)).serve (Rule.noted (Graupel.model F T N) ent)
      (⟨⟨pub, C.toList.map .corrupt⟩, st, ()⟩, []) >>= fun r => Release.goal F T N r.2.2 r.1 r.2.1)
    (((A (pub, fun i => if i ∈ C then some (st i) else none)).via (Rule.through f)).serve (Rule.noted (Graupel.model F T N) ent)
      (⟨⟨pub, C.toList.map .corrupt⟩, st, ()⟩, []) >>= fun r => Release.goal F T N r.2.2 r.1 r.2.1) := by
  have run : relay F T N (V.atOnce.run A) (pub, fun i => if i ∈ C then some (st i) else none) = Prod.fst <$>
      (Prod.fst <$> (A (pub, fun i => if i ∈ C then some (st i) else none)).serve V.host fun _ => (rule F T N).empty).serve (rule F T N).host
        fun i => if i ∈ C then none else some (rule F T N).empty := by
    refine congrArg₂ (fun x y => Prod.fst <$> (Prod.fst <$> (A (pub, x)).serve V.host fun _ => (rule F T N).empty).serve (rule F T N).host y)
      (funext fun i => ?_) (funext fun i => ?_) <;> by_cases m : i ∈ C <;> simp only [m, if_true, if_false] <;> rfl
  rw [run, serve_map, serve_map, serve_map, serve_serve_pair, serve_serve_pair, serve_via]
  simp only [bind_map_left]
  refine (V.inStepNoted (M := Graupel.model F T N) h ent h0 h1).serve _ ⟨rfl, fun i => ?_⟩ fun a u g t => .of_eq ?_
  · by_cases m : i ∈ C <;> simp [Log.Corrupt, m, j]
  · rw [← t.1]
theorem pass_recalled (C A) : forgePass F T N C (V.atOnce.run A) = Release.forge F T N C fun y => (A y).via (Rule.through f) := by
  rw [pass_relay]
  refine Prog.Same.pr ?_ _
  unfold Release.play
  simp only [LawfulMonad.bind_assoc]
  exact .right _ fun d => recalled V j h (ent := Release.entries F T N)
    (fun g i run x => by rcases x with c | (_ | _ | _ | _ | _ | _ | _) <;> rfl) (fun _ _ => rfl) C A d.1 d.2.1
theorem clear_recalled (C A) : forgeClear F T N C (V.atOnce.run A) = Release.forgeClear F T N C fun y => (A y).via (Rule.through f) := by
  rw [clear_relay]
  exact Prog.Same.pr (.right _ fun κ => .right _ fun a => .right _ fun K => recalled V j h (ent := Release.clearEntries F T N κ)
    (fun g i run x => by rcases x with c | (_ | _ | _ | _ | _ | _ | _) <;> rfl) (fun _ _ => rfl) C A _ _) _
end
theorem passConverse : PassConverse := fun _ F T N C A =>
  have same : (fun y => (A y).via (Rule.through (S := Graupel.scheme F T N) id)) = A := by
    simp only [Rule.through_id, Common.via_self]
  ⟨(pass_recalled (askAll F T N) (J := Eq) (f := id) rfl (by rintro run x y e _ rfl; exact ⟨askAll_whole .., rfl⟩) C A).trans
    (congrArg _ same), (clear_recalled (askAll F T N) (J := Eq) (f := id) rfl
      (by rintro run x y e _ rfl; exact ⟨askAll_whole .., rfl⟩) C A).trans (congrArg _ same)⟩
end Graupel.OnRequest
