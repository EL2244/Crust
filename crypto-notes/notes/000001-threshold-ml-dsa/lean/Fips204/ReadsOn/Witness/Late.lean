import Fips204.ReadsOn.Main
/-! # A stream that ends late, and controls for the step -/
noncomputable section
namespace ReadsOn.Witness
open Common Fips204.LongBall

/-- 256 bytes that SampleInBall rejects, and then zeros. -/
def late (i : ℕ) : Fin 256 := if i < 256 then 255 else 0
/-- On this stream SampleInBall runs out at 256 bytes and ends at 305, and reading on changes the games' challenge. -/
def EndsLate : Prop := cut late ∈ short ∧ (ball late 305).isSome ∧ sampleInBall (onward late) ≠ sampleInBall (cut late)
/-- The run that calls H once and loses. -/
def loses : P Prop := .ask [] fun _ => .ret False
/-- The term of the step is needed: the run has chance 0, and a run that agrees with it up to a short answer has more. -/
def Needed : Prop := Pr loses = 0 ∧ ¬ Within alone loses 0
/-- A run that wins on an answer that is not short does not agree with it. -/
def Refuses : Prop := ¬ Until alone.short (fun a b => b → a) loses (.ask [] fun _ => .ret True)
/-- The step prices this run at one call. -/
def Priced : Prop := Within alone loses (1 / 2 ^ 425) ∧
  WithinHosted Env.closed alone (.ask (.inr []) fun _ => .ret False) (1 / 2 ^ 425)
/-- A game that calls H once, in its first step, at the move 1 or in its last step, and is lost. The move 0 is an oracle call. -/
def once (i : Fin 3) : Game Unit (fun _ : Fin 2 => Unit) Unit := .on (V := fun _ : Bytes => Out) (σ := Bool) (fun _ => unif Out)
  (if i = 0 then .ask [] fun _ => .ret ((), false) else .ret ((), false))
  (fun x s => if x = 1 ∧ i = 1 then .ask [] fun _ => .ret ((), s) else .ret ((), s))
  fun _ s => if i = 2 then .ask [] fun _ => .ret s else .ret s
/-- The term is needed at each of the three places, and in an environment with a state. -/
def NeededEach : Prop := (∀ i, (once i).chance (fun _ => call 1) = 0 ∧ ¬ WithinGames (once i) alone (· = 0) (fun _ => call 1) 0) ∧
  ¬ WithinHosted Env.closed alone (.ask (.inr []) fun _ => .ret False) 0
/-- A game with no state that calls H in its first step and is lost. -/
def forgets : Game Unit (fun _ : Fin 2 => Unit) Unit := .on (V := fun _ : Bytes => Out) (σ := Unit) (fun _ => unif Out)
  (.ask [] fun _ => .ret ((), ())) (fun _ s => .ret ((), s)) fun _ _ => .ret false
/-- A game that follows it may keep a short answer in a state of its own and be won later. -/
def Remembers : Prop := forgets.chance (fun _ => call 1) = 0 ∧ ¬ WithinGames forgets alone (· = 0) (fun _ => call 1) 0
/-- Hashes with this stream at each input. -/
def lateAll : Fips204.Xof := ⟨fun _ => late, fun _ => late⟩
/-- There each string of 48 bytes runs out and reading on changes its challenge. At other lengths it changes nothing, though the answer is short. -/
def Lengths : Prop := ∀ x : Bytes, lateAll.out x ∈ short ∧ (RunsOut lateAll.out x ↔ x.length = 48) ∧
  (sampleInBall (whole lateAll x) ≠ sampleInBall (lateAll.out x) ↔ x.length = 48)

theorem late_short : cut late ∈ short := by
  show (ball (Fips204.stream (cut late)) 256) = none
  decide +kernel
theorem endsLate : EndsLate := by
  have h : (ball late 305).map (·.get 255) = some (-1) := by decide +kernel
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.1 h
  refine ⟨late_short, by rw [hc]; rfl, fun x => ?_⟩
  have z : sampleInBall (cut late) 255 = 0 := by decide +kernel
  rw [← x, ((Main.onward late).2 305 c hc).2, e] at z
  cases z
theorem needed : Needed := by
  refine ⟨by simp [Pr, loses, law, PMF.bind_const], fun h => ?_⟩
  have := h (.ask [] fun o => .ret (o ∈ short)) (.ask _ fun v hv => .ret fun e => hv ⟨rfl, e⟩)
  rw [Env.Pr, Env.law_random] at this
  refine absurd (ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)) this.not_gt
  rw [← PMF.mem_support_iff]
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨cut late, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_pure_iff _ _).2 (eq_true late_short).symm⟩
theorem refuses : Refuses := fun h => by
  have z : (ball (Fips204.stream fun _ : Fin 256 => 0) 256).isSome := by decide +kernel
  generalize e : loses = p at h
  generalize e' : (Prog.ask [] fun _ => .ret True : P Prop) = p' at h
  cases h with
  | ret => cases e
  | draw => cases e
  | ask x k =>
    cases e; cases e'
    cases k (fun _ => 0) (fun s => by rw [show ball (Fips204.stream fun _ : Fin 256 => 0) 256 = none from s.2] at z; cases z) with
    | ret r => exact r trivial
theorem priced : Priced := by
  constructor
  · simpa [World.rom_pr, needed.1, show (Env.random fun _ : Bytes => unif Out).Pr loses = Pr loses from World.rom_pr _] using
      (Main.lifts _ _ _ alone loses 1 ⟨le_rfl, fun _ => trivial⟩).1
  · have := Main.liftsHosted _ _ _ _ _ Env.closed alone (.ask (.inr []) fun _ => .ret False) 1 ⟨le_rfl, fun _ => trivial⟩
    rw [← pr_opened, Env.Pr, Env.law_random] at this
    simpa [opened, Env.closed, Env.fixed, sample, bind, Law.map_eq, Prog.bind, Prog.serve, inside, call, lazy, PMF.bind_const] using this
def hit (o : Out) : Bool := @decide (o ∈ short) (Classical.propDecidable _)
theorem some_short : (lazy (V := fun _ : Bytes => Out) (fun _ => unif Out) (.ask [] fun o => .ret (hit o)) (fun _ => none) true).toReal ≠ 0 := by
  refine (ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)).ne'
  rw [← PMF.mem_support_iff]
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨cut late, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_pure_iff _ _).2 (@decide_eq_true _ (Classical.propDecidable _) late_short).symm⟩
open Classical Hop in
theorem neededEach : NeededEach := by
  have no {o : Out} (h : o ∉ alone.short []) : hit o = false := @decide_eq_false _ (Classical.propDecidable _) fun e => h ⟨rfl, e⟩
  refine ⟨fun i => ⟨?_, fun h => some_short (le_antisymm ?_ ENNReal.toReal_nonneg)⟩, fun h => ?_⟩
  · rw [once, (@fixes _ _ _ _ _ _ _ _ _ _ _ _).2.1]
    fin_cases i <;> simp [play, call, bind, Prog.bind, Prog.serve, lazy, PMF.bind_const]
  · have go (f h' l) (a : Until alone.short Eq (raise ((once i).first ())) f) (b : ∀ s, Until (fun _ => ∅) Eq (raise ((once i).host 0 s)) (h' 0 s))
        (c : ∀ s, Until alone.short Eq (raise ((once i).host 1 s)) (h' 1 s))
        (d : ∀ s, Until alone.short (fun b b' => b' = true → b = true) (raise ((once i).last () s)) (l () s)) :=
      (@fixes _ _ _ _ _ _ _ _ _ _ _ _).2.1.ge.trans (h ⟨Bool, Eq, f, h', l, a.pair, fun x s _ e t => by fin_cases x; exacts [t ▸ (b s).pair, nomatch e],
        fun x s _ e t => by fin_cases x; exacts [(e rfl).elim, t ▸ (c s).pair], fun _ s _ t => t ▸ d s⟩)
    fin_cases i
    · exact go (.ask [] fun o => .ret ((), hit o)) (fun _ s => .ret ((), s)) (fun _ s => .ret s)
        (.ask _ fun _ e => .ret (congrArg (Prod.mk ()) (no e).symm)) (fun _ => .ret rfl) (fun _ => .ret rfl) fun _ => .ret id
    · exact go (.ret ((), false)) (fun x s => if x = 1 then .ask [] fun o => .ret ((), s || hit o) else .ret ((), s)) (fun _ s => .ret s) (.ret rfl) (fun _ => .ret rfl)
        (fun s => .ask _ fun _ e => .ret (congrArg (Prod.mk ()) ((Bool.or_false s).symm.trans (congrArg (s || ·) (no e).symm)))) fun _ => .ret id
    · exact go (.ret ((), false)) (fun _ s => .ret ((), s)) (fun _ s => .ask [] fun o => .ret (s || hit o)) (.ret rfl) (fun _ => .ret rfl) (fun _ => .ret rfl)
        fun s => .ask _ fun _ e => .ret fun t => (Bool.or_false s).symm.trans ((congrArg (s || ·) (no e).symm).trans t)
  · have := h (.ask (.inr []) fun o => .ret (o ∈ short)) (.ask _ fun v hv => .ret fun e => hv ⟨rfl, e⟩)
    rw [← pr_opened, Env.Pr, Env.law_random] at this
    refine absurd (ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)) this.not_gt
    rw [← PMF.mem_support_iff]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨(), (PMF.mem_support_pure_iff _ _).2 rfl, (PMF.mem_support_bind_iff _ _ _).2 ⟨cut late,
      PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 (eq_true late_short).symm⟩⟩
open Classical Hop in
theorem remembers : Remembers := by
  have no {o : Out} (h : o ∉ alone.short []) : hit o = false := @decide_eq_false _ (Classical.propDecidable _) fun e => h ⟨rfl, e⟩
  refine ⟨?_, fun h => some_short (le_antisymm ?_ ENNReal.toReal_nonneg)⟩
  · rw [forgets, (@fixes _ _ _ _ _ _ _ _ _ _ _ _).2.1]
    simp [play, call, bind, Prog.bind, Prog.serve, lazy, PMF.bind_const]
  · exact (@fixes _ _ _ _ _ _ _ _ _ _ _ _).2.1.ge.trans (h ⟨Bool, fun _ b => b = false, .ask [] fun o => .ret ((), hit o), fun _ s => .ret ((), s),
      fun _ s => .ret s, .ask _ fun _ e => .ret ⟨rfl, no e⟩, fun _ _ _ _ t => .ret ⟨rfl, t⟩, fun _ _ _ _ t => .ret ⟨rfl, t⟩,
      fun _ _ _ t => .ret fun e => t.symm.trans e⟩)
theorem lengths : Lengths := fun x => ⟨late_short, and_iff_left late_short, fun h => by_contra fun n => h (by rw [whole, if_neg n]),
  fun h => by rw [whole, if_pos h]; exact endsLate.2.2⟩
end ReadsOn.Witness
