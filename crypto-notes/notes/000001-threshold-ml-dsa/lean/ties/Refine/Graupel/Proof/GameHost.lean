import Refine.Graupel.Proof.GameStep
/-! # The two games at a fixed table: their hosts, and the link of their states -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe Finset Function

theorem fixed_serve {Q Z σ α : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z)
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    Common.fixed g (p.serve h s) = lawWith (fun x s => Common.fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih =>
    show Common.fixed g ((h x s).bind fun r => (k r.1).serve h r.2) = _
    rw [Common.Threshold.Witness.fixed_bind']
    exact congrArg _ (funext fun r => ih r.1 r.2)

@[simp] theorem fixed_pure {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) (a : α) :
    Common.fixed g (pure a : Prog Q R α) = PMF.pure a := rfl

namespace Deployment
variable (D : Deployment) (O : Table')

/-- The commands of a log, newest first. -/
def commandsOf {S : Scheme types Oracle Oracle.Ans} (w : Log S) : List (Command types) :=
  w.events.filterMap fun | .step _ _ (.inl c) .. => some c | _ => none
/-- The command that the relay passes in place of a request that the crate does not take. -/
def dummy : Command types := .other (.inr (0, ∅))
abbrev codeStep := D.step (D.X O)

/-- The states of the two games and the relay's record. -/
structure Link (gC : Config (D.schemeWith (D.codeStep O))) (w : Record) (gM : Config (scheme D.F D.T D.N)) : Prop where
  pub : gC.log.pub = gM.log.pub
  corruptC : ∀ i, gC.log.Corrupt i ↔ w.corrupt i
  corruptM : ∀ i, gM.log.Corrupt i ↔ w.corrupt i
  commands : w.commands = commandsOf gC.log
  capped : Capped w.commands
  modelCommands : List.Forall₂ (fun c c' => c' = c ∨ c' = dummy) (commandsOf gC.log) (commandsOf gM.log)
  started : ∀ i r, (∃ c, gC.log.Started i r c) ↔ (∃ c, gM.log.Started i r c)
  startedM : ∀ i r c, gM.log.Started i r c → gC.log.Started i r c ∨ c = dummy
  startedC : ∀ i r c, gC.log.Started i r c → gM.log.Started i r c ∨ ∀ y, ¬ gC.log.Noted i r y
  noted : ∀ i r y, gC.log.Noted i r y ↔ gM.log.Noted i r y
  notedStarted : ∀ i r y, gC.log.Noted i r y → ∃ c, gC.log.Started i r c
  parties : ∀ i, ¬ w.corrupt i → D.PartyRel O (gM.state i).secrets (gC.state i) (gM.state i) (w.run i) (w.ready i)
    fun r => ∃ c, gC.log.Started i r c
  second : ∀ i r o y, .step i r (.inr (.openers o)) (.valueShares y) [] ∈ gM.log.events →
    ∃ m, .step i r (.inr (some (byParty o))) (some m) [] ∈ gC.log.events
  last : ∀ i r v y, .step i r (.inr (.values v)) (.responseShares y) [] ∈ gM.log.events →
    w.run i r = .idle ∧ ∃ c, gC.log.Started i r c
  both : ∀ i r o y v y', .step i r (.inr (.openers o)) (.valueShares y) [] ∈ gM.log.events →
    .step i r (.inr (.values v)) (.responseShares y') [] ∈ gM.log.events → ∃ m m', List.Sublist
      [.step i r (.inr (some (valuesBytes v))) (some m') [], .step i r (.inr (some (byParty o))) (some m) []] gC.log.events
  file : ∀ i, w.file = D.file (gM.state i).secrets.table

/-- The host of the game on the crate's calls, at the table O. -/
def hostC : (x : D.Moves) → Config (D.schemeWith (D.codeStep O)) → PMF (x.Reply × Config (D.schemeWith (D.codeStep O))) :=
  fun x g => Common.fixed O (((D.pass (D.codeStep O) x).serve (D.modelWith (D.codeStep O)).answer g))
/-- The relay and the model's game together, at the table O. -/
def hostM : (x : D.Moves) → Record × Config (scheme D.F D.T D.N) → PMF (x.Reply × (Record × Config (scheme D.F D.T D.N))) :=
  fun x u => Common.fixed O ((fun r => (r.1.1, r.1.2, r.2)) <$> (D.host x u.1).serve (model D.F D.T D.N).answer u.2)

theorem hostC_oracle (z : Oracle) (g : Config (D.schemeWith (D.codeStep O))) :
    D.hostC O (.oracle z) g = .pure (O z, g) := rfl
theorem hostM_oracle (z : Oracle) (u : Record × Config (scheme D.F D.T D.N)) :
    D.hostM O (.oracle z) u = .pure (O z, u) := rfl
theorem hostC_corrupt (i : Party) (g : Config (D.schemeWith (D.codeStep O))) :
    D.hostC O (.corrupt i) g = .pure (none, g) := by
  simp [hostC, pass, Model.answer, modelWith]
theorem hostM_corrupt (i : Party) (u : Record × Config (scheme D.F D.T D.N)) :
    D.hostM O (.corrupt i) u = .pure (none, u) := rfl
set_option maxRecDepth 8000 in
/-- The machine's step in the game on the crate's calls. -/
theorem hostC_step (i : Party) (r : ℕ) (x : Command types ⊕ Option Bytes) (g : Config (D.schemeWith (D.codeStep O))) :
    D.hostC O (.step i r x) g =
      if ¬ g.log.Corrupt i ∧ (D.modelWith (D.codeStep O)).allows g.log i r x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i r t)
      then (unif Seed).map fun seed => let y := D.codeStep O r x seed (g.state i)
        (some y.1, ⟨g.log.add (.step i r x y.1.1 y.1.2), update g.state i y.2, g.shared⟩)
      else .pure (none, g) := by
  unfold hostC pass
  simp only [serve_call, Model.answer]
  split_ifs with hg
  · show (unif Seed).bind _ = _
    rw [PMF.map]
    exact congrArg (PMF.bind (unif Seed)) (funext fun seed => by
      dsimp only [Function.comp]
      simp only [Prog.bind, serve_pure, Common.Threshold.Witness.fixed_bind, fixed_pure, PMF.pure_bind]
      congr
      exact Subsingleton.elim _ _)
  · rfl

/-- The model's step in its game. -/
theorem answerM_pos (i : Party) (r : ℕ) (x : Command types ⊕ Input) (g : Config (scheme D.F D.T D.N))
    (hg : ¬ g.log.Corrupt i ∧ (model D.F D.T D.N).allows g.log i r x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i r t)) :
    Common.fixed O ((model D.F D.T D.N).answer (.step i r x) g) =
      (unif Seed).map fun seed => let y := D.modelStep O (g.state i) r x seed
        (some y.1, ⟨g.log.add (.step i r x y.1.1 y.1.2), update g.state i y.2, g.shared⟩) := by
  simp only [Model.answer]
  split_ifs with h1
  · show (PMF.pure ()).bind _ = _
    refine (PMF.pure_bind _ _).trans ?_
    refine (Common.Threshold.Witness.fixed_bind O _ _).trans ?_
    refine (PMF.pure_bind _ _).trans ?_
    refine (Common.Threshold.Witness.fixed_bind O _ _).trans ?_
    erw [D.fixed_scheme_step O _ i r x]
    refine (PMF.bind_map _ _ _).trans ?_
    refine congrArg (PMF.bind (unif Seed)) (funext fun seed => ?_)
    show PMF.pure _ = PMF.pure _
    congr
    exact Subsingleton.elim _ _
  · exact absurd hg h1
theorem answerM_neg (i : Party) (r : ℕ) (x : Command types ⊕ Input) (g : Config (scheme D.F D.T D.N))
    (hg : ¬ (¬ g.log.Corrupt i ∧ (model D.F D.T D.N).allows g.log i r x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i r t))) :
    Common.fixed O ((model D.F D.T D.N).answer (.step i r x) g) = .pure (none, g) := by
  simp only [Model.answer]
  split_ifs with h1
  · exact absurd h1 hg
  · rfl

/-! ## Logs -/
section
variable {S : Scheme types Oracle Oracle.Ans} (w : Log S) (i : Party) (r : ℕ) (x : Command types ⊕ S.In) (o : S.Out)
  (n : List (Note types))
theorem corrupt_add (j : Party) : (w.add (.step i r x o n)).Corrupt j ↔ w.Corrupt j := by simp [Log.Corrupt, Log.add]
theorem started_add (j : Party) (q : ℕ) (c : Command types) :
    (w.add (.step i r x o n)).Started j q c ↔ (j = i ∧ q = r ∧ x = .inl c) ∨ w.Started j q c := by
  simp only [Log.Started, Log.add, List.mem_cons, Event.step.injEq]
  constructor
  · rintro ⟨o', n', ⟨rfl, rfl, rfl, -, -⟩ | h⟩
    exacts [.inl ⟨rfl, rfl, rfl⟩, .inr ⟨o', n', h⟩]
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨o', n', h⟩)
    exacts [⟨o, n, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, ⟨o', n', .inr h⟩]
theorem noted_add (j : Party) (q : ℕ) (y : Note types) :
    (w.add (.step i r x o n)).Noted j q y ↔ (j = i ∧ q = r ∧ y ∈ n) ∨ w.Noted j q y := by
  simp only [Log.Noted, Log.add, List.mem_cons, Event.step.injEq]
  constructor
  · rintro ⟨x', o', n', ⟨rfl, rfl, -, -, rfl⟩ | h, hy⟩
    exacts [.inl ⟨rfl, rfl, hy⟩, .inr ⟨x', o', n', h, hy⟩]
  · rintro (⟨rfl, rfl, hy⟩ | ⟨x', o', n', h, hy⟩)
    exacts [⟨x, o, n, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩, hy⟩, ⟨x', o', n', .inr h, hy⟩]
theorem commandsOf_add : commandsOf (w.add (.step i r x o n)) = x.getLeft?.toList ++ commandsOf w := by
  cases x <;> simp [commandsOf, Log.add]
theorem mem_commandsOf (c : Command types) : c ∈ commandsOf w ↔ ∃ j q, w.Started j q c := by
  simp only [commandsOf, List.mem_filterMap, Log.Started]
  constructor
  · rintro ⟨e, he, h⟩
    rcases e with ⟨j, q, c' | y, o', n'⟩ | j <;> simp at h
    exact ⟨j, q, o', n', h ▸ he⟩
  · rintro ⟨j, q, o', n', he⟩
    exact ⟨_, he, rfl⟩
end

/-! ## The caps -/
theorem capped_of {l l' : List (Command types)} (h : List.Forall₂ (fun c c' => c' = c ∨ c' = dummy) l l') (hc : Capped l) :
    Capped l' := by
  refine ⟨le_trans ?_ hc.1, le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) hc.2⟩
  · clear hc
    induction h with
    | nil => rfl
    | cons e _ ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Nat.add_le_add ?_ ih
      rcases e with rfl | rfl
      exacts [le_rfl, Nat.zero_le _]
  · rintro x ⟨q, I, hq, rest⟩
    refine ⟨q, I, ?_, rest⟩
    clear hc
    induction h with
    | nil => exact hq
    | cons e _ ih =>
      rcases List.mem_cons.1 hq with hq | hq
      · rcases e with rfl | rfl
        · exact List.mem_cons.2 (.inl hq)
        · simp [dummy] at hq
      · exact List.mem_cons_of_mem _ (ih hq)
theorem allows_of (w : Log (scheme D.F D.T D.N)) (i : Party) (r : ℕ) (x : Command types ⊕ Input)
    (h : Capped (x.getLeft?.toList ++ commandsOf w)) : (model D.F D.T D.N).allows w i r x := by
  replace h : Capped (commandsOf (w.add (.step i r x Output.refused []))) :=
    (commandsOf_add (S := scheme D.F D.T D.N) w i r x Output.refused []).symm ▸ h
  show blocks D.F D.T D.N _ ≤ _ ∧ (attempts D.F D.T D.N _).ncard ≤ _
  generalize w.add (.step i r x Output.refused []) = v at h
  refine ⟨le_trans (le_of_eq ?_) h.1, le_trans (le_of_eq (congrArg _ ?_)) h.2⟩
  · unfold blocks commandsOf
    induction v.events with
    | nil => rfl
    | cons e l ih =>
      rcases e with ⟨j, q, (c | y), o, n⟩ | j
      · rcases c with _ | _ | _ | _ | (_ | _) <;> simp [ih]
      · simpa using ih
      · simpa using ih
  · ext y
    simp only [attempts, Set.mem_ofPred_eq, mem_commandsOf]
    exact ⟨fun ⟨j, q, a, I, h1, h2⟩ => ⟨a, I, ⟨j, q, h1⟩, h2⟩, fun ⟨a, I, ⟨j, q, h1⟩, h2⟩ => ⟨j, q, a, I, h1, h2⟩⟩

/-! ## The record -/
section
variable (w : Record) (i : Party) (r : ℕ) (x : Command types ⊕ Input) (y : Output)
theorem next_frame : (w.next i r x y).corrupt = w.corrupt ∧ (w.next i r x y).commands = w.commands ∧
    ∀ j ≠ i, (w.next i r x y).run j = w.run j ∧ (w.next i r x y).ready j = w.ready j := by
  unfold Record.next
  split <;> try (first | exact ⟨rfl, rfl, fun j hj => ⟨rfl, rfl⟩⟩ | exact ⟨rfl, rfl, fun j hj => by simp [hj]⟩)
  cases w.ready i _ <;> exact ⟨rfl, rfl, fun j hj => by simp [hj]⟩
theorem next_file : (w.next i r x y).file = w.file := by
  unfold Record.next
  split <;> try rfl
  cases w.ready i _ <;> rfl
theorem next_other (q : ℕ) (hq : q ≠ r) : (w.next i r x y).run i q = w.run i q := by
  unfold Record.next
  split <;> try (first | rfl | simp [hq])
  cases w.ready i _ <;> simp [hq]
end
/-- The model answers openers only if they have the shape that the run asks for. -/
theorem on_of_valueShares {s : State D.E} {r : ℕ} {o y seed t rid view μ x kept} (hr : s.run r = .opened t rid view μ x kept)
    (h : (D.modelStep O s r (.inr (.openers o)) seed).1.1 = .valueShares y) :
    ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) := by
  by_contra hn
  have : ¬ ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧ ∀ v ∈ kept a, o a s.secrets.id = some v.opener :=
    fun e => hn fun a => (e a).1
  simp only [modelStep, input, _root_.Graupel.step, hr, this, not_false_eq_true, if_true] at h
  split at h <;> cases h
theorem on_of_responseShares {s : State D.E} {r : ℕ} {v y seed t rid view live} (hr : s.run r = .told t rid view live)
    (h : (D.modelStep O s r (.inr (.values v)) seed).1.1 = .responseShares y) : On (fun a => (live a).isSome) v := by
  by_contra hn
  simp only [modelStep, input, _root_.Graupel.step, hr, hn, not_false_eq_true, if_true] at h
  split at h <;> cases h
/-- The openers that the model answers are those that the bytes encode. -/
theorem decode_openers {p m s ph rd started} (hp : D.PartyRel O p m s ph rd started) {r x o y seed}
    (e : decode (ph r) x = .openers o) (h : (D.modelStep O s r (.inr (.openers o)) seed).1.1 = .valueShares y) :
    x = byParty o := by
  cases hph : ph r <;> rw [hph] at e <;> simp only [decode, reduceCtorEq, Input.openers.injEq] at e
  rename_i t rid I
  unfold choose at e
  split at e
  · rename_i hx; exact e ▸ hx.choose_spec.2
  have hi : p.id.val < D.N := by_contra fun hi => by simpa [hph] using ((hp.outside (by omega)).1 r).2
  have hr := hp.runs r hi
  rw [hph] at hr
  cases hm : m.run r <;> rw [hm] at hr <;> simp only [HeldRel] at hr
  obtain ⟨view, μ, bodies, taken, hrun, -, -, hq⟩ := hr
  have hon := D.on_of_valueShares O hrun h
  rw [hrun] at hq
  rcases hb : s.batch rid with _ | (_ | _ | _) <;> rw [hb] at hq <;> simp only [Setting.Requested] at hq
  obtain ⟨rfl, -, string, hbatch, -, -, -, ⟨a, ha⟩, -⟩ := hq
  have := (hon a p.id).2 ⟨hbatch.1.2.1, (mem_filter.1 ha).2⟩
  simp [← e] at this
/-- The values that the model answers are those that the bytes encode, and the run is then over. -/
theorem decode_values {p m s ph rd started} (hp : D.PartyRel O p m s ph rd started) {r x v y seed}
    (e : decode (ph r) x = .values v) (h : (D.modelStep O s r (.inr (.values v)) seed).1.1 = .responseShares y) :
    x = valuesBytes v ∧ ∃ t rid I, ph r = .told t rid I := by
  cases hph : ph r <;> rw [hph] at e <;> simp only [decode, reduceCtorEq, Input.values.injEq] at e
  rename_i t rid I
  refine ⟨?_, _, _, _, rfl⟩
  unfold choose at e
  split at e
  · rename_i hx; exact e ▸ hx.choose_spec.2
  have hi : p.id.val < D.N := by_contra fun hi => by simpa [hph] using ((hp.outside (by omega)).1 r).2
  have hr := hp.runs r hi
  rw [hph] at hr
  cases hm : m.run r <;> rw [hm] at hr <;> simp only [HeldRel] at hr
  obtain ⟨view, live, hrun, hI, -⟩ := hr
  have hon := D.on_of_responseShares O hrun h
  by_cases h0 : I = ∅
  · have := (hon 0).1 (by simp [← e, h0])
    have : (0 : Attempt) ∈ I := by rw [← hI]; simpa [support] using this
    simp [h0] at this
  · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 h0
    have := (hon a).2 (by rw [← hI] at ha; simpa [support] using ha)
    simp [← e, h0] at this
/-- A message leaves no note. -/
theorem step_message_notes (X : Ext) (r : ℕ) (x : Option Bytes) (seed : Seed) (m : D.Machine) :
    (D.step X r (.inr x) seed m).1.2 = [] := by
  unfold step
  simp only [after]
  repeat' split
  all_goals first | rfl | simp_all
end Deployment
end Refine.Graupel
