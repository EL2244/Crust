import Graupel.Turns.Request.Proof.Relay
/-! # The converse: an adversary that asks at once -/
noncomputable section
namespace Graupel.OnRequest
namespace Rule
open Classical Function Common Common.Threshold
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO} {W : Rule S} {M : Model S} (V : W.Recall)

/-- The answers of the code that asks at once. -/
def Recall.host (x : Move S) (e : τ.Id → W.Store) : Prog (Move W.scheme) Move.Reply (x.Reply × (τ.Id → W.Store)) :=
  (V.atOnce (α := Unit)).host x e
/-- One move of the game on request. -/
abbrev stepping (i : τ.Id) (run : ℕ) (x : Command τ ⊕ (S.In ⊕ W.Ask)) :
    Prog (Move W.scheme) Move.Reply (Option (W.Out × List (Note τ))) := call (Move.step (S := W.scheme) i run x)
theorem Recall.host_step (i run x e) : V.host (.step i run x) e =
    stepping i run (x.map id .inl) >>= fun y => y.elim (pure (none, e)) fun y =>
      (V.asks run y.1 (e i)).mapM (fun a => stepping i run (.inr (.inr a))) >>= fun r =>
        pure (some (V.join y.1 (r.filterMap (Option.map (·.1))), y.2), update e i (W.serveAll (V.asks run y.1 (e i))
          (W.keep run x (V.join y.1 (r.filterMap (Option.map (·.1)))) (e i))).2) := rfl
theorem Recall.host_corrupt (i e) : V.host (.corrupt i) e =
    (fun y => (y.map (·.1), e)) <$> call (Move.corrupt (S := W.scheme) i) := rfl
theorem Recall.host_ideal (c x e) : V.host (.ideal c x) e = (·, e) <$> call (Move.ideal (S := W.scheme) c x) := rfl
theorem Recall.calls {c : Move W.scheme → Bool} {b k : ℕ} (hb : ∀ i run x, (c (.step i run x)).toNat ≤ b)
    (hk : ∀ run y s, (V.asks run y s).length * b ≤ k) (i run x e) : Law.Calls c (V.host (.step i run x) e) (k + b) := by
  rw [V.host_step]
  refine Hop.calls_le (m := k) (Hop.calls_call _ (hb ..)) (fun y => ?_) (by omega)
  rcases y with _ | y
  · trivial
  · have := calls_mapM (c := c) (f := fun a => stepping i run (.inr (.inr a)))
      (fun a => Hop.calls_call _ (hb i run (.inr (.inr a)))) (V.asks run y.1 (e i))
    exact Hop.calls_le (m := 0) this (fun _ => trivial) (hk run y.1 (e i))
theorem Recall.passes : Passes (V.atOnce (α := α)) := by
  refine ⟨fun _ => ⟨_, rfl⟩, rfl, fun _ _ => rfl, fun x k hx => ?_⟩
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · cases hx
  · exact V.calls (b := 0) (k := 0) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) ..
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem Recall.few {n : ℕ} (h : ∀ run y s, (V.asks run y s).length ≤ n) (x) (k) (hx : x.isOracle = false) :
    Law.Calls (!Move.isOracle ·) ((V.atOnce (α := α)).host x k) (n + 1) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · cases hx
  · exact V.calls (b := 1) (fun _ _ _ => le_rfl) (fun _ _ _ => (mul_one _).trans_le (h ..)) ..
  · exact ⟨Nat.le_add_left 1 n, fun _ => trivial⟩
  · exact ⟨Nat.le_add_left 1 n, fun _ => trivial⟩

/-- The relay answers a list of new inputs from its store, with no move of the whole game. -/
theorem joined_asks (i run) (l : List W.Ask) {k : τ.Id → Option W.Store} {s} (e : k i = some s) (g : Config S) :
    ∃ r : List (Option (W.Out × List (Note τ))), (l.mapM fun a => stepping i run (.inr (.inr a))).serve (W.joined M) (k, g) =
      pure (r, update k i (some (W.serveAll l s).2), g) ∧ r.filterMap (Option.map (·.1)) = (W.serveAll l s).1 := by
  induction l generalizing k s with
  | nil => exact ⟨[], by simp [serveAll, ← e], rfl⟩
  | cons a l ih =>
    obtain ⟨r, u, v⟩ := ih (k := update k i (some (W.serve a s).2)) (update_self ..)
    refine ⟨some ((W.serve a s).1, []) :: r, ?_, congrArg (List.cons _) v⟩
    rw [List.mapM_cons, serve_seq, serve_call, joined, host_ask e]
    simp only [serve_pure, map_pure, pure_bind, serve_seq, u, update_idem]
    rfl
/-- The moves of the whole game, with each message changed by f. -/
def through (f : S.Out → S.Out) : (x : Move S) → Prog (Move S) Move.Reply x.Reply
  | .step i run x => Option.map (Prod.map f id) <$> call (Move.step i run x)
  | x => call x
theorem through_id : through (S := S) id = call := by
  funext x
  cases x <;> simp [through]
variable (M) in
/-- The code that asks at once, over the relay, over the whole game. -/
def Recall.joined (x : Move S) (u : (τ.Id → W.Store) × (τ.Id → Option W.Store) × Config S) :
    Prog O RO (x.Reply × (τ.Id → W.Store) × (τ.Id → Option W.Store) × Config S) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (V.host x u.1).serve (W.joined M) u.2
/-- The relay holds a store for the honest parties alone, and J relates it to the store that the code follows. -/
def Follows (J : W.Store → W.Store → Prop) (u : (τ.Id → W.Store) × (τ.Id → Option W.Store) × Config S) (g : Config S) : Prop :=
  u.2.2 = g ∧ ∀ i, if g.log.Corrupt i then u.2.1 i = none else ∃ s, u.2.1 i = some s ∧ J (u.1 i) s
variable {J : W.Store → W.Store → Prop} {f : S.Out → S.Out}
theorem Recall.inStep (h : ∀ run x y e s, J e s → let l := V.asks run (W.sent y) e
      V.join (W.sent y) (W.serveAll l (W.keep run x y s)).1 = f y ∧
      J (W.serveAll l (W.keep run x (f y) e)).2 (W.serveAll l (W.keep run x y s)).2) :
    InStep (V.joined M) (fun x g => (through f x).serve M.answer g) β (Follows J) := by
  rintro x ⟨e, k, g⟩ _ κ κ' ⟨rfl, t⟩ u
  unfold Recall.joined
  dsimp only at t ⊢
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact .right (call z) fun r => u r _ _ ⟨rfl, t⟩
  · have ti := t i
    rw [V.host_step, serve_seq, serve_call, through, serve_map, serve_call, bind_map_left, bind_map_left, Rule.joined]
    split_ifs at ti with bad
    · rw [host_bad ti, Model.answer, if_neg fun c => c.1 bad]
      exact u none _ _ ⟨rfl, t⟩
    obtain ⟨s, ek, j⟩ := ti
    rw [host_whole ek, serve_map, serve_call, bind_map_left, bind_map_left, LawfulMonad.bind_assoc, Model.answer]
    by_cases c : ¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)
    · simp only [if_pos c, LawfulMonad.bind_assoc]
      refine .right _ fun v => .right _ fun y => ?_
      obtain ⟨r, er, ej⟩ := joined_asks (M := M) i run (V.asks run (W.sent y.1.1.1) (e i))
        (k := update k i (some (W.keep run x y.1.1.1 s))) (update_self ..)
        ⟨g.log.add (.step i run x y.1.1.1 y.1.1.2), update g.state i y.1.2, y.2⟩
      obtain ⟨h₁, h₂⟩ := h run x y.1.1.1 (e i) s j
      simp only [pure_bind, Option.map_some, Option.elim, serve_seq, er, serve_pure, ej, h₁, update_idem]
      refine u _ _ _ ⟨rfl, fun i' => ?_⟩
      by_cases m : i' = i
      · subst m
        rw [if_neg (mt corrupt_add.1 bad)]
        simpa using h₂
      · simpa only [corrupt_add, update_of_ne m] using t i'
    · rw [if_neg c]
      refine u none _ _ ⟨rfl, ?_⟩
      simpa [← ek] using t
  · have ti := t i
    rw [V.host_corrupt, serve_map, serve_call, through, serve_call, Rule.joined]
    swap; · nofun
    split_ifs at ti with bad
    · rw [host_bad' ti, Model.answer, if_neg fun c => c.2 bad]
      exact u none _ _ ⟨rfl, t⟩
    obtain ⟨s, ek, j⟩ := ti
    rw [Rule.host_corrupt ek, serve_map, serve_call, Model.answer]
    split_ifs with c
    · refine u (some (g.state i)) (e, update k i none, _) _ ⟨rfl, fun i' => ?_⟩
      by_cases m : i' = i
      · subst m; simp [Log.Corrupt, Log.add]
      · have : (g.log.add (.corrupt i)).Corrupt i' ↔ g.log.Corrupt i' := by simp [Log.Corrupt, Log.add, m]
        simpa only [this, update_of_ne m] using t i'
    · exact u none _ _ ⟨rfl, t⟩
  · rw [V.host_ideal, serve_map, serve_call, through, serve_call, Rule.joined, Rule.host_ideal, serve_map, serve_call,
      bind_map_left, bind_map_left, bind_map_left, bind_map_left, Model.answer]
    swap; · nofun
    split_ifs
    · rw [bind_map_left, bind_map_left]
      exact .right _ fun r => u _ _ _ ⟨rfl, t⟩
    · exact u none _ _ ⟨rfl, t⟩
/-- The relay around the code that asks at once shows the adversary the whole game, with each message changed by f. -/
theorem Recall.recalled (j : J W.empty W.empty) (h : ∀ run x y e s, J e s → let l := V.asks run (W.sent y) e
      V.join (W.sent y) (W.serveAll l (W.keep run x y s)).1 = f y ∧
      J (W.serveAll l (W.keep run x (f y) e)).2 (W.serveAll l (W.keep run x y s)).2) (win : Goal S α) (E C A) :
    M.adv E C win (W.relay.run (V.atOnce.run A)) = M.adv E C win fun y => (A y).via (through f) := by
  refine Prog.Same.pr ?_ E
  unfold Model.game Model.play
  simp only [LawfulMonad.bind_assoc]
  refine .right _ fun d => ?_
  have run : W.relay.run (V.atOnce.run A) (d.1, fun i => if i ∈ C then some (d.2.1 i) else none) = Prod.fst <$>
      (Prod.fst <$> (A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)).serve V.host fun _ => W.empty).serve W.host
        fun i => if i ∈ C then none else some W.empty := by
    refine congrArg₂ (fun x y => Prod.fst <$> (Prod.fst <$> (A (d.1, x)).serve V.host fun _ => W.empty).serve W.host y)
      (funext fun i => ?_) (funext fun i => ?_) <;> by_cases m : i ∈ C <;> simp [m]
  rw [run, serve_map, serve_map, serve_map, serve_serve_pair, serve_serve_pair, serve_via]
  simp only [bind_map_left]
  refine (V.inStep h).serve _ ⟨rfl, fun i => ?_⟩ fun a u g t => .of_eq (congrArg (win a) t.1)
  by_cases m : i ∈ C <;> simp [Log.Corrupt, m, j]
end Rule
theorem recalls_hold : Recalls := fun τ O α RO S W V =>
  ⟨fun M win E C A b w => ((relays_hold τ O α RO S W).1 M win E C _ b).trans <|
    (V.recalled (J := Eq) (f := id) rfl (by rintro run x y e _ rfl; exact ⟨w .., rfl⟩) win E C A).trans <| by
      simp only [Rule.through_id, Common.via_self],
    fun _ h => V.passes.counts (V.few h), V.passes.lifts⟩
end Graupel.OnRequest
