import Common.Threshold.Proof.Rounds.Keys.ControlsNoKey
/-! # The toy of keys: one party beside the carrier -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G α β : Type} [Field F] [AddCommGroup G] [Module F G] {Φ : Setting F G 1} {φ : Flaw} {g : Hash G → F}
  {drop : Input (scheme Φ φ) → Prop} {aside : History F G 1 → List (Input (scheme Φ φ))} {rule : History F G 1 → Task (types F G 1)}
  {t : Task (types F G 1)} {l : List (Record (scheme Φ φ))}

theorem all_of_mem {P : Finset (Fin 1)} (h : 0 ∈ P) : P = univ := eq_univ_of_forall fun x => Subsingleton.elim 0 x ▸ h
theorem list_one : (univ : Finset (Fin 1)).toList = [0] := by rw [univ_unique]; exact toList_singleton _
theorem fun_one {γ : Type} {f : Fin 1 → γ} {v : γ} (h : f 0 = v) : f = fun _ => v := funext fun x => Subsingleton.elim 0 x ▸ h
variable (g drop aside rule t l) in
/-- Runs beside the carrier. -/
abbrev Goes (p : Code Φ φ α) (z : Place (scheme Φ φ)) (Q : α → Place (scheme Φ φ) → Prop) : Prop :=
  Runs g (coordinator Φ φ) (model Φ φ) t l (carrier φ drop aside rule) p () z fun a _ z => Q a z
/-- One round beside the carrier. -/
theorem goes_ask {P run x} {k : (Fin 1 → Option (Out F G 1)) → Code Φ φ α} {u rs} {c : Config (scheme Φ φ)} {Q} (hP : 0 ∈ P)
    (fit : (coordinator Φ φ).Fits 0 t (rs.flatten ++ l.flatMap (·.frames)) 0 (run, x)) (hc : ¬ c.log.Corrupt 0)
    (fresh : x.isLeft → ∀ y, ¬ c.log.Started 0 run y)
    (go : ¬ drop (run, x) → ∀ a y, y = result Φ φ g 0 run x a (c.state 0) c.shared.2 → Goes g drop aside rule t l
      (k fun _ => some y.1.1) (fun _ => none, [⟨0, (run, x), some (some y.1), some y.1.1⟩] :: rs, stepped c 0 run x y) Q)
    (stop : drop (run, x) → Goes g drop aside rule t l (k fun _ => none)
      (fun _ => some ((run, x), none), [⟨0, (run, x), none, none⟩] :: rs, c) Q) :
    Goes g drop aside rule t l (ask P run x >>= k) (u, rs, c) Q := by
  intro y hy
  let q : Fin 1 → Option (Input (scheme Φ φ)) := fun c => if c ∈ P then some (run, x) else none
  have e : sent (coordinator Φ φ) 0 t l q rs 0 = some (run, x) := sent_some.2 ⟨if_pos hP, fit⟩
  have o : opened (coordinator Φ φ) 0 t l q rs u 0 = some ((run, x), none) := opened_sent e
  have fr : ∀ w said v, w 0 = some ((run, x), v) → heard (coordinator Φ φ) 0 t l q rs w said = (fun _ => said 0) ∧
      framesOf (coordinator Φ φ) 0 t l q rs w said = [⟨0, (run, x), v, said 0⟩] ∧
      closed (coordinator Φ φ) 0 t l q rs w said = fun _ => if (said 0).isSome then none else some ((run, x), v) := by
    intro w said v hw
    have : heard (coordinator Φ φ) 0 t l q rs w said 0 = said 0 := by simp [heard, due_sent e, hw]
    refine ⟨fun_one this, ?_, fun_one (by simp only [closed, this, hw])⟩
    rw [framesOf, all_of_mem fit.1, list_one]
    simp [due_sent e, hw]
  have ans : (carrier φ drop aside rule).answer (sent (coordinator Φ φ) 0 t l q rs) () = if drop (run, x) then pure (fun _ => none, ())
      else (fun o => (fun _ => Option.map (·.1) o, ())) <$> call (Move.step (S := scheme Φ φ) 0 run x) := by
    unfold carrier; dsimp only; rw [e]
  change y ∈ (guarded g _ 0 _ _ ((carrier φ drop aside rule).answer (sent (coordinator Φ φ) 0 t l q rs) ())
    (opened (coordinator Φ φ) 0 t l q rs u) c).support at hy
  rw [ans] at hy
  change Runs g _ _ t l _ (k (heard (coordinator Φ φ) 0 t l q rs y.1.2 y.1.1.1)) y.1.1.2
    (closed (coordinator Φ φ) 0 t l q rs y.1.2 y.1.1.1, framesOf (coordinator Φ φ) 0 t l q rs y.1.2 y.1.1.1 :: rs, y.2) _
  split_ifs at hy with hd
  · obtain rfl := (guarded_pure _ _ _).1 hy
    obtain ⟨a, b, d⟩ := fr _ (fun _ => none) _ o
    dsimp only
    rw [a, b, d]; exact stop hd
  · obtain ⟨r, hr, rfl⟩ := (guarded_map _ _ _ _).1 hy
    obtain ⟨v, ev, st⟩ := guarded_carry (x := (run, x)) fit.2.1 o hc trivial fresh hr
    obtain ⟨-, -, a, rfl, ec⟩ := steps_result st
    obtain ⟨a₁, a₂, a₃⟩ := fr r.1.2 (fun _ => Option.map (·.1) r.1.1) (some (some (result Φ φ g 0 run x a (c.state 0) c.shared.2).1))
      (by rw [ev]; simp)
    dsimp only
    rw [a₁, a₂, a₃, ec, ev]
    exact go hd a _ rfl
theorem goes_bind {p : Code Φ φ α} {f : α → Code Φ φ β} {z Q}
    (h : Goes g drop aside rule t l p z fun a z => Goes g drop aside rule t l (f a) z Q) : Goes g drop aside rule t l (p >>= f) z Q :=
  (runs_bind _ _ _ _ _).2 h
theorem goes_flush {k : Unit → Code Φ φ α} {u rs} {c : Config (scheme Φ φ)} {Q}
    (h : Goes g drop aside rule t l (k ()) (u, [] :: rs, { c with shared := ([], c.shared.2 ++ c.shared.1) }) Q) :
    Goes g drop aside rule t l (flush true >>= k) (u, rs, c) Q := by
  show Runs g _ _ t l _ (.ask (.net .flush) fun _ => k ()) _ _ _
  simp only [Runs, if_pos blind_flush]
  intro r hr
  obtain rfl : r = ((), [], c.shared.2 ++ c.shared.1) := by
    have : r ∈ (fixed g (Prog.ret ((), [], c.shared.2 ++ c.shared.1) : Prog (Hash G) (fun _ => F) _)).support := hr
    simpa using this
  exact h

/-! ## Replies of the one party -/
theorem deals_ok {run y c k C v a e} {s : Store F G 1} (hj : s.job run = some y) (hp : plan y = some (univ, c, k))
    (hc : c.parties = univ) (hv : s.view run = none) (hk : ∀ X ∈ k, C 0 0 = X) (hi : (0, .share run v) ∈ s.inbox)
    (hg : v • Φ.b = valueAt c.T (C 0) (Φ.point 0)) : ∃ z, react Φ φ 0 run (.inr (.deals C)) a e s =
      ((.ok, []), { s with view := update s.view run (some (C 0)), value := update s.value run (some z) }, [(0, .echo run (C 0))]) := by
  simp only [react, hj, hp, hc, hv, list_one]
  rw [if_neg (by simpa using hk), dif_neg (by simpa using ⟨v, hi, hg⟩)]
  exact ⟨_, by simp; rfl⟩
theorem finish_ok {run y c k C z a e} {s : Store F G 1} (hφ : φ ≠ .mute) (hj : s.job run = some y) (hp : plan y = some (univ, c, k))
    (hc : c.parties = univ) (hv : s.view run = some C) (hz : s.value run = some z) (hi : (0, .echo run C) ∈ s.inbox) :
    react Φ φ 0 run (.inr .finish) a e s = ((.ok, [.key (C 0), .token run]),
      if φ = .forgetful then s.erase run else { s with held := update s.held run (some ⟨C 0, c⟩) }, [(0, .receipt y)]) := by
  simp only [react, hj, hp, hc, hv, hz, list_one]
  rw [dif_neg (by simpa using hi), if_neg hφ]; rfl
theorem faults_ok {P D : Finset (Fin 1)} : ¬ faults (F := F) (G := G) P D (fun _ => some .ok) ≠ [] := by simp [faults, silent]

theorem made_one {w : Log (scheme Φ φ)} {rs v X} (hv : v.key = some (X, univ))
    (took : Record.Took w ⟨.keygen (alone 0) univ, rs, v⟩ ⟨X, alone 0⟩ 0) :
    Record.Made w ⟨.keygen (alone 0) univ, rs, v⟩ ⟨X, alone 0⟩ univ := by
  refine ⟨⟨univ, .inl rfl, subset_rfl⟩, hv, nofun, subset_rfl, ?_⟩
  exact card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, fun _ => took⟩⟩
/-- What holds after the first key generation, and stays until the session that signs. -/
structure Kept (h : Holding (types F G 1)) (l : List (Record (scheme Φ φ))) (c : Config (scheme Φ φ)) : Prop where
  com : h.com = alone 0
  first : firstKey (l.map fun r => (r.task, r.verdict)) = h
  clean : ¬ c.log.Corrupt 0
  born : c.log.Born h
  moves : ∀ run x a v, c.log.Started 0 run (.reshare x a v) → x = h ∧ a = alone 1 ∧ ∀ X, ¬ c.log.Noted 0 run (.key X)
  holds : ∀ w : Log (scheme Φ φ), c.log.events <:+ w.events → Holds w l h 0
  links : ∀ f ∈ l.flatMap (·.frames), f.Kept ∨ f.heard = none
/-- The first session makes a key. -/
theorem goes_keygen (hφ : φ ≠ .mute) (hd : ∀ x, ¬ drop (Nat.pair 0 0, x)) (k : Book F G 1) :
    Goes g drop aside rule (.keygen (alone 0) univ) [] (session true (Nat.pair 0 0) k (.keygen (alone 0) univ))
      (fun _ => none, [], ⟨⟨(), []⟩, fun _ => {}, [], []⟩) fun x z =>
        z.2.2.log.Noted 0 (Nat.pair 0 0) (.token (Nat.pair 0 0)) ∧ ∃ h C, Kept h (closing (.keygen (alone 0) univ) [] x.1 z) z.2.2 ∧
        x.2.count = k.count ∧ x.2.entry h = some (Nat.pair 0 0, C, univ) ∧ (∀ f ∈ z.2.1.flatten, f.input.1 = Nat.pair 0 0) ∧
        (∀ run x o n, .step 0 run x o n ∈ z.2.2.log.events → run = Nat.pair 0 0) ∧
        if φ = .forgetful then (z.2.2.state 0).held (Nat.pair 0 0) = none else
          (z.2.2.state 0).held (Nat.pair 0 0) = some h ∧ ((z.2.2.state 0).value (Nat.pair 0 0)).isSome := by
  have msg : ∀ past (x : In G 1), (coordinator Φ φ).Fits 0 (.keygen (alone 0) univ) past 0 (Nat.pair 0 0, .inr x) :=
    fun _ _ => ⟨by simp [Task.parties, Task.new], by simp, nofun⟩
  rw [session, if_neg (by simp [alone])]
  refine goes_bind ?_
  unfold move
  refine goes_ask (by simp) ⟨by simp [Task.parties, Task.new], by simp, fun y e => ?_⟩
    (by simp [Log.Corrupt]) (by simp [Log.Started]) (fun _ a y e => ?_) fun q => (hd _ q).elim
  · cases e; exact ⟨rfl, nofun⟩
  obtain rfl : y = ((.deal fun k => a k • Φ.b, []), { job := update (fun _ => none) (Nat.pair 0 0) (some (.keygen (alone 0) (0, ∅))) },
      [(0, .share (Nat.pair 0 0) (valueAt 1 a (Φ.point 0)))]) := by
    rw [e]; simp [result, react, dealing, alone, arrived]
  dsimp only
  rw [if_neg (by simp [silent, guilty, dealt])]
  refine goes_flush (goes_ask (by simp [alone]) (msg _ _) (by simp [Log.Corrupt, stepped, afterStep, Log.add]) nofun
    (fun _ a' y e => ?_) fun q => (hd _ q).elim)
  obtain ⟨z, ez⟩ := deals_ok (Φ := Φ) (φ := φ) (run := Nat.pair 0 0) (y := .keygen (alone 0) (0, ∅)) (k := none) (c := alone 0) (C := fun _ k => a k • Φ.b) (a := a') (e := 0)
    (s := { job := update (fun _ => none) (Nat.pair 0 0) (some (.keygen (alone 0) (0, ∅))),
            inbox := [(0, .share (Nat.pair 0 0) (valueAt 1 a (Φ.point 0)))] })
    (by simp) rfl rfl rfl nofun (List.mem_singleton_self _) (valueAt_smul ..)
  replace e := e.trans (Eq.trans (by simp [result, stepped, afterStep, arrived, others, dealt, hashOf]) ez)
  subst e
  dsimp only
  rw [if_neg faults_ok]
  refine goes_flush (goes_ask (by simp [alone]) (msg _ _) (by simp [Log.Corrupt, stepped, afterStep, Log.add]) nofun
    (fun _ a'' y e => ?_) fun q => (hd _ q).elim)
  have ef := finish_ok (Φ := Φ) (φ := φ) (run := Nat.pair 0 0) (y := .keygen (alone 0) (0, ∅)) (k := none) (c := alone 0) (C := fun k => a k • Φ.b) (z := z) (a := a'') (e := 0)
    (s := { job := update (fun _ => none) (Nat.pair 0 0) (some (.keygen (alone 0) (0, ∅))),
            inbox := [(0, .share (Nat.pair 0 0) (valueAt 1 a (Φ.point 0))), (0, .echo (Nat.pair 0 0) fun k => a k • Φ.b)],
            view := update (fun _ => none) (Nat.pair 0 0) (some fun k => a k • Φ.b), value := update (fun _ => none) (Nat.pair 0 0) (some z) })
    hφ (by simp) rfl rfl (by simp) (by simp) (by simp)
  replace e := e.trans (Eq.trans (by simp [result, stepped, afterStep, arrived, others, hashOf]) ef)
  subst e
  show Runs g _ _ _ _ _ (if faults (alone 0).parties (alone 0).parties (fun _ => some .ok) ≠ [] then _ else _) _ _ _
  rw [if_neg faults_ok]
  refine ⟨⟨_, _, _, List.mem_cons_self, by simp⟩, ⟨a 0 • Φ.b, alone 0⟩, fun k => a k • Φ.b, ⟨rfl, by simp [firstKey, dealt], by simp [Log.Corrupt, stepped, afterStep, Log.add],
    .inr ⟨0, by simp [alone], 0, rfl, Nat.pair 0 0, (0, ∅), by simp [Log.Started, stepped, afterStep, Log.add],
      _, _, _, List.mem_cons_self, List.mem_cons_self⟩, by simp [Log.Started, stepped, afterStep, Log.add], fun w hw => .inl ⟨univ, ?_, mem_univ _⟩,
    by simp [Record.frames, Frame.Kept]⟩, rfl, by simp [dealt], by simp,
    by simp +contextual [stepped, afterStep, Log.add, or_imp], ?_⟩
  · exact made_one (by simp [dealt]) ⟨0, rfl, Nat.pair 0 0, .keygen (alone 0) (0, ∅), ⟨_, .inl rfl⟩, ⟨_, _, hw.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩,
      ⟨_, _, _, hw.subset List.mem_cons_self, by simp⟩, rfl, _, List.mem_cons_self, rfl, rfl⟩
  · split_ifs <;> simp [stepped, afterStep, Store.erase]
end Common.Threshold.Rounds.Keys
