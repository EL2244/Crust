import LowerBounds.Signer.Proof.Restart
/-! # Witnesses for the bounds on restarts

Four parties, of which one may be corrupt, compute modulo 5. Two dealers share a nonce, and two parties answer in
public. With the nonce at degree 0 the premises on restarts hold, the object is spent, and one party gets the key, as it
would with no restart. At degree 1 the same premises stall the signer. There each of these lets it spend a nonce and
hides the key from every single party: one restart fewer, points on disk, a timely network
before the restart, messages that outlive their sender, an end of the silence, a nonce dealt after the restart, and a
party that holds pads alone. The attack also runs with a record on a chain, and at 25 parties on vectors of ML-DSA-65,
where one party draws the nonce.
A second toy signs the first proposal that it hears. It signs twice after a restart, unless its files keep a mark, a
restarted process signs nothing or nothing older than its start, or the chain fixes the statement. -/
namespace LowerBounds.Signer.Restart.Witness
open Finset

section Objects

abbrev F := ZMod 5

/-- The place of party `p`. -/
def x (p : Fin 4) : F := p.val + 1

/-- What a step is asked to do: deal its coin, take what arrives, pass the sum of its points to all, send pads to
parties 0 and 1, or send a padded value to party 2. -/
inductive Task | deal | take | pass | pads | mask

/-- A state keeps all that the party has received and dealt. A dealing has degree 1 if `line` is set, and degree 0 if
not. The files keep the state if `keeps` is set. -/
abbrev toy (line keeps : Bool) : Design (Fin 4) where
  State := List F × List (F × F)
  Files := List F × List (F × F)
  Msg := F
  Shown := Task
  Coin := F × F
  step _ s inbox task coin :=
    let got := s.1 ++ inbox 0 ++ inbox 1 ++ inbox 2 ++ inbox 3
    match task with
    | .deal => ((got, s.2 ++ [coin]), fun d => [coin.1 + if line then coin.2 * x d else 0], [])
    | .take => ((got, s.2), fun _ => [], [])
    | .pass => ((got, s.2), fun _ => [got.sum], [])
    | .pads => ((got ++ [coin.1, coin.2], s.2), ![[coin.1], [coin.2], [], []], [])
    | .mask => ((got, s.2 ++ [coin]), ![[], [], [got.sum + coin.1], []], [])
  files := id
  boot _ φ := if keeps then φ else ([], [])

variable {line keeps : Bool}

/-- The parties `d` and `d'` deal, and the parties of `T` take their points. -/
def dealing (d d' : Fin 4) (T : List (Fin 4)) : List (Event (toy line keeps)) :=
  .step d (fun _ => 0) .deal :: .step d' (fun _ => 0) .deal ::
    T.map fun p => .step p (fun q => if q = d ∨ q = d' then 1 else 0) .take

/-- A world: the line that shares the key, and the coins. -/
abbrev World := (F × F) × (ℕ → F × F)

/-- The coins of a world. -/
def coins (ω : World) : ℕ → F × F := ω.2

/-- The weights that open a line from parties 2 and 3, or from parties 1 and 2. -/
def weight (high : Bool) : Fin 4 → F := if high then ![0, 0, 4, 2] else ![0, 3, 3, 0]

/-- The spending with challenge 2, answered by parties 2 and 3 or by parties 1 and 2. The key terms are weighted
shares, and party `p` adds `w p` times the sum of its points. -/
def spend (R : Finset (Fin 4)) (early later : List (Event (toy line keeps))) (high : Bool) (w : Fin 4 → F) :
    Spending (toy line keeps) World Unit F where
  pub _ := ()
  moment ω := restart R (run early (coins ω) (launch fun _ => ([], [])))
  later _ := later
  tape := coins
  answer _ := if high then {2, 3} else {1, 2}
  keyTerm ω p := 2 * (weight high p * (ω.1.1 + ω.1.2 * x p))
  term _ p s := w p * s.1.sum

theorem keyPart (R : Finset (Fin 4)) (early later : List (Event (toy line keeps))) (high : Bool) (w : Fin 4 → F)
    (ω : World) : (spend R early later high w).keyPart ω = (2 : F) • ω.1.1 := by
  obtain ⟨⟨s, t⟩, _⟩ := ω
  simp only [Spending.keyPart, spend]
  revert s t high
  decide +kernel

/-- Each start gives the same state, whatever the files hold. -/
def Blank (line keeps : Bool) : Prop := ∀ p φ, (toy line keeps).boot p φ = ([], [])

theorem blank : Blank line false := fun _ _ => rfl

theorem late : Apart {3} (dealing (line := line) (keeps := keeps) 0 1 [0, 1, 2]) := by
  simp [Apart, dealing]

/-- Degree 0: party 0 is silent and party 1 restarts. Party 2 then passes the nonce on, and party 3 adds it. -/
def flat : Spending (toy false false) World Unit F :=
  spend {1} (dealing 0 1 [0, 1, 2]) [.step 2 (fun _ => 0) .pass, .step 3 (fun q => if q = 2 then 1 else 0) .take]
    true ![0, 0, 0, 1]

theorem flat_part (ω : World) (tape : ℕ → F × F) : flat.part () tape (flat.moment ω) = (ω.2 0).1 + (ω.2 1).1 := by
  simp [flat, spend, Spending.part, Spending.final, dealing, run, act, restart, launch, coins]

/-- The premises on restarts hold at degree 0, and the nonce is the sum of two fresh values. -/
theorem flat_premises : Blank false false ∧ Apart {3} (dealing (line := false) (keeps := false) 0 1 [0, 1, 2]) ∧
    flat.Silent {0} ∧ ∀ ω, flat.Prepared ω ∧ flat.response ω = 2 * ω.1.1 + ((ω.2 0).1 + (ω.2 1).1) := by
  refine ⟨blank, late, fun _ => ⟨by simp [Apart, flat, spend], by simp [flat, spend]⟩, fun ω => ⟨fun tape => ?_, ?_⟩⟩
  · exact (flat_part ω tape).trans (flat_part ω _).symm
  · rw [Spending.response, sum_add_distrib]
    exact congrArg₂ _ (keyPart _ _ _ _ _ ω) (flat_part ω _)

/-- So the attack on party 2 alone returns the key in every world. -/
theorem flat_loses (ω : World) (tape : ℕ → F × F) :
    Ring.inverse (2 : F) • (flat.response ω - flat.guess {2} (fun _ _ => ⟨([], []), fun _ => []⟩) tape ω) = ω.1.1 := by
  have h := ((Proof.restarts (Fin 4) 1 ∅ {3} {0} {1} _ _ _ _ flat (fun _ => dealing 0 1 [0, 1, 2]) (fun _ _ => ([], []))
    (fun _ _ => ⟨([], []), fun _ => []⟩) (by simp) (by simp) (by simp) (by simp) (fun _ => late)
    flat_premises.2.2.1).2.2 ω (fun _ => ([], [])) (coins ω) rfl (fun _ _ => rfl) (fun _ _ => rfl) (by simp)).2
    (flat_premises.2.2.2 ω).1
  rw [show (∅ ∪ {3} ∪ {0} ∪ {1} : Finset (Fin 4))ᶜ = {2} by decide] at h
  simp only [ite_self] at h
  exact Proof.keyUnit _ _ _ _ F F flat _ _ ω 2 _ h (keyPart _ _ _ _ _ ω) (by decide) tape

/-- The state of party `j`, with the messages under way from it and to it. -/
def near (c : Cfg (toy line keeps)) (j : Fin 4) : (List F × List (F × F)) × (Fin 4 → List F) × (Fin 4 → List F) :=
  ((c.slot j).state, (c.slot j).sent, fun q => (c.slot q).sent j)

/-- All that party `j` learns: its state and messages before the restarts and at the end, its share of the key, and each
answer. -/
def view (early : List (Event (toy line keeps))) (σ : Spending (toy line keeps) World Unit F) (j : Fin 4) (ω : World) :=
  (near (run early (coins ω) (launch fun _ => ([], []))) j, near (run (σ.later ()) (σ.tape ω) (σ.moment ω)) j,
    ω.1.1 + ω.1.2 * x j,
    fun p => if p ∈ σ.answer () then σ.keyTerm ω p + σ.term () p (σ.final () (σ.tape ω) (σ.moment ω) p) else 0)

/-- In each world the view of each single party fits every key. -/
def Hides (early : List (Event (toy line keeps))) (σ : Spending (toy line keeps) World Unit F) : Prop :=
  ∀ j ω k, ∃ ω' : World, ω'.1.1 = k ∧ view early σ j ω' = view early σ j ω

/-- A shift of the world that moves the key by 1 and that party `j` does not see. The dealing of `j` itself stays. -/
def other (d j : Fin 4) : World :=
  let u : F := x j ^ 3
  ((1, -u), fun n => if n = (if j = d then 1 else 0) then (-2, 2 * u) else (0, 0))

theorem hides {early : List (Event (toy line keeps))} {σ : Spending (toy line keeps) World Unit F} (o : Fin 4 → World)
    (h1 : ∀ j, (o j).1.1 = 1) (h : ∀ j ω (t : F), view early σ j (ω + t • o j) = view early σ j ω) : Hides early σ :=
  fun j ω k => ⟨_, by simp [h1], h j ω (k - ω.1.1)⟩

/-- Control on the last definition: the signer at degree 0 does not hide the key. -/
theorem flat_shows : ¬ Hides (dealing 0 1 [0, 1, 2]) flat := fun h => by
  obtain ⟨⟨⟨s, t⟩, r⟩, rfl, e⟩ := h 2 0 1
  simp [view, near, flat, spend, weight, Spending.final, dealing, run, act, restart, launch, coins, funext_iff,
    Fin.forall_fin_succ, x] at e
  grind

/-- The nonce on a line, spent by parties 1 and 2 after the restarts `R`. -/
def lined (keeps : Bool) (R : Finset (Fin 4)) : Spending (toy true keeps) World Unit F :=
  spend R (dealing 0 1 [0, 1, 2]) [] false ![0, 3, 3, 0]

theorem quiet (keeps : Bool) (R : Finset (Fin 4)) : (lined keeps R).Silent {0} ∧ ∀ ω, (lined keeps R).Prepared ω :=
  ⟨fun _ => ⟨by simp [Apart, lined, spend], by simp [lined, spend]⟩, fun _ _ => rfl⟩

theorem weights (a b a' b' : F) :
    3 * (a + b * x 1 + (a' + b' * x 1)) + 3 * (a + b * x 2 + (a' + b' * x 2)) = a + a' := by
  revert a b a' b'
  decide +kernel

/-- The nonce of a world: the sum of the two values that are dealt first. -/
def nonce (ω : World) : F := (ω.2 0).1 + (ω.2 1).1

/-- Degree 1: party 3 is cut off, party 0 is silent and party 1 restarts. Whatever events, answers and terms follow,
each world is one of five with the five nonces, and the response is correct in one of these at most. -/
theorem line_stalls (σ : Spending (toy true false) World Unit F) (hS : σ.Silent {0}) (hP : ∀ ω, σ.Prepared ω)
    (hm : ∀ ω, σ.moment ω = restart {1} (run (dealing 0 1 [0, 1, 2]) (coins ω) (launch fun _ => ([], [])))) (ω : World) :
    ∃ w : F → World, w (nonce ω) = ω ∧ (∀ y, nonce (w y) = y) ∧
      ∀ y y', σ.Correct nonce (w y) → σ.Correct nonce (w y') → y = y' := by
  have held := fun ω => ((Proof.restarts (Fin 4) 1 ∅ {3} {0} {1} _ _ _ _ σ (fun _ => dealing 0 1 [0, 1, 2])
    (fun _ _ => ([], [])) (fun _ _ => ⟨([], []), fun _ => []⟩) (by simp) (by simp) (by simp) (by simp) (fun _ => late)
    hS).2.2 ω (fun _ => ([], [])) (coins ω) (hm ω) (fun _ _ => rfl) (fun _ _ => rfl) (by simp)).1
  have val : ∀ y, nonce (ω + (2 * (y - nonce ω)) • other 0 2) = y := fun y => by
    simp [nonce, other]
    grind
  refine ⟨fun y => ω + (2 * (y - nonce ω)) • other 0 2, by simp, val, fun y y' h h' => ?_⟩
  rw [← val y, ← val y']
  refine Proof.stall _ _ _ _ _ σ _ _ _ nonce _ _ hS (held _) (held _) (hP _) rfl (fun p hp => ?_) h h'
  obtain rfl : p = 2 := by revert p; decide
  simp [hm, other, dealing, run, act, restart, launch, coins, x]
  grind

/-- The signer on a line meets these premises, so it fails after the restart. -/
theorem lined_fails : ¬ ∀ ω, (lined false {1}).Correct nonce ω := fun h => by
  obtain ⟨w, -, -, hw⟩ := line_stalls _ (quiet false {1}).1 (quiet false {1}).2 (fun _ => rfl) 0
  exact absurd (hw 0 1 (h _) (h _)) (by decide)

/-- Control: with one party silent and no restart, two holders spend the nonce, all other premises hold, and no single
party gets the key. -/
theorem one_restart_less : Blank true false ∧ (lined false ∅).Silent {0} ∧
    (∀ ω, (lined false ∅).Prepared ω ∧ (lined false ∅).response ω = 2 * ω.1.1 + ((ω.2 0).1 + (ω.2 1).1)) ∧
    Hides (dealing 0 1 [0, 1, 2]) (lined false ∅) := by
  refine ⟨blank, (quiet _ _).1, fun ω => ⟨(quiet _ _).2 ω, ?_⟩, hides (other 0) (by decide) fun j ω t => by
      fin_cases j <;> simp [view, near, other, lined, spend, weight, Spending.final, dealing, run, act, restart, launch,
        coins, x, funext_iff, Fin.forall_fin_succ] <;> (repeat' constructor) <;> grind⟩
  rw [Spending.response, sum_add_distrib]
  refine congrArg₂ _ (keyPart _ _ _ _ _ ω) ?_
  simpa [lined, spend, Spending.final, dealing, run, act, restart, launch, coins] using weights _ _ _ _

/-- Control: if the files keep the points, the restarted state is not public, the nonce is spent after the restart, and
no single party gets the key. -/
theorem points_on_disk : (¬ ∃ s, ∀ ω, (((lined true {1}).moment ω).slot 1).state = s) ∧ (lined true {1}).Silent {0} ∧
    (∀ ω, (lined true {1}).Prepared ω ∧ (lined true {1}).response ω = 2 * ω.1.1 + ((ω.2 0).1 + (ω.2 1).1)) ∧
    Hides (dealing 0 1 [0, 1, 2]) (lined true {1}) := by
  refine ⟨fun ⟨s, h⟩ => absurd ((h 0).trans (h (0, fun _ => (1, 0))).symm) (by decide +kernel), (quiet _ _).1, fun ω => ⟨(quiet _ _).2 ω, ?_⟩,
    hides (other 0) (by decide) fun j ω t => by
      fin_cases j <;> simp [view, near, other, lined, spend, weight, Spending.final, dealing, run, act, restart, launch,
        coins, x, funext_iff, Fin.forall_fin_succ] <;> (repeat' constructor) <;> grind⟩
  rw [Spending.response, sum_add_distrib]
  refine congrArg₂ _ (keyPart _ _ _ _ _ ω) ?_
  simpa [lined, spend, Spending.final, dealing, run, act, restart, launch, coins] using weights _ _ _ _

/-- The nonce on a line reaches party 3 before party 1 restarts, and parties 2 and 3 spend it. -/
def timely : Spending (toy true false) World Unit F := spend {1} (dealing 0 1 [0, 1, 2, 3]) [] true ![0, 0, 4, 2]

theorem weights' (a b a' b' : F) :
    4 * (a + b * x 2 + (a' + b' * x 2)) + 2 * (a + b * x 3 + (a' + b' * x 3)) = a + a' := by
  revert a b a' b'
  decide +kernel

/-- Control: if the network is timely before the restart, the nonce is spent after it, and no single party gets the
key. -/
theorem timely_before : Blank true false ∧ timely.Silent {0} ∧
    (∀ ω, timely.Prepared ω ∧ timely.response ω = 2 * ω.1.1 + ((ω.2 0).1 + (ω.2 1).1)) ∧
    Hides (dealing 0 1 [0, 1, 2, 3]) timely := by
  refine ⟨blank, fun _ => ⟨by simp [Apart, timely, spend], by simp [timely, spend]⟩, fun ω => ⟨fun _ => rfl, ?_⟩,
    hides (other 0) (by decide) fun j ω t => by
      fin_cases j <;> simp [view, near, other, timely, spend, weight, Spending.final, dealing, run, act, restart, launch,
        coins, x, funext_iff, Fin.forall_fin_succ] <;> (repeat' constructor) <;> grind⟩
  rw [Spending.response, sum_add_distrib]
  refine congrArg₂ _ (keyPart _ _ _ _ _ ω) ?_
  simpa [timely, spend, Spending.final, dealing, run, act, restart, launch, coins] using weights' _ _ _ _

/-- Parties 1 and 2 deal, and the network keeps what party 1 had sent when it restarts. Party 3 then takes its
points. -/
def kept : Spending (toy true false) World Unit F :=
  { spend ∅ [] [.step 3 (fun q => if q = 1 ∨ q = 2 then 1 else 0) .take] true ![0, 0, 4, 2] with
    moment := fun ω =>
      let c := run (dealing 1 2 [0, 1, 2]) (coins ω) (launch fun _ => ([], []))
      ⟨fun p => ⟨((restart {1} c).slot p).state, (c.slot p).sent⟩, c.posts⟩ }

theorem kept_part (ω : World) (tape : ℕ → F × F) : kept.part () tape (kept.moment ω) = (ω.2 0).1 + (ω.2 1).1 := by
  simpa [kept, spend, Spending.part, Spending.final, dealing, run, act, restart, launch, coins] using weights' _ _ _ _

/-- Control: if the messages of a restarted sender still arrive, the nonce is spent after the restart, and no single
party gets the key. -/
theorem messages_kept : Blank true false ∧ Apart {3} (dealing (line := true) (keeps := false) 1 2 [0, 1, 2]) ∧
    kept.Silent {0} ∧ (∀ ω, kept.Prepared ω ∧ kept.response ω = 2 * ω.1.1 + ((ω.2 0).1 + (ω.2 1).1)) ∧
    Hides (dealing 1 2 [0, 1, 2]) kept := by
  refine ⟨blank, by simp [Apart, dealing], fun _ => ⟨by simp [Apart, kept, spend], by simp [kept, spend]⟩,
    fun ω => ⟨fun tape => (kept_part ω tape).trans (kept_part ω _).symm, ?_⟩, hides (other 1) (by decide) fun j ω t => by
      fin_cases j <;> simp [view, near, other, kept, spend, weight, Spending.final, dealing, run, act, restart, launch,
        coins, x, funext_iff, Fin.forall_fin_succ] <;> (repeat' constructor) <;> grind⟩
  rw [Spending.response, sum_add_distrib]
  exact congrArg₂ _ (keyPart ∅ [] [] true 0 ω (line := true) (keeps := false)) (kept_part ω _)

/-- Parties 0 and 2 deal. After the restart of party 1, their messages reach party 3. -/
def back : Spending (toy true false) World Unit F :=
  spend {1} (dealing 0 2 [0, 1, 2]) [.step 3 (fun q => if q = 0 ∨ q = 2 then 1 else 0) .take] true ![0, 0, 4, 2]

theorem back_part (ω : World) (tape : ℕ → F × F) : back.part () tape (back.moment ω) = (ω.2 0).1 + (ω.2 1).1 := by
  simpa [back, spend, Spending.part, Spending.final, dealing, run, act, restart, launch, coins] using weights' _ _ _ _

/-- Control: if a message of the silent party arrives after all, the old nonce is spent, and no single party gets the
key. -/
theorem silence_ends : Blank true false ∧ Apart {3} (dealing (line := true) (keeps := false) 0 2 [0, 1, 2]) ∧
    ¬ back.Silent {0} ∧ (∀ ω, back.Prepared ω ∧ back.response ω = 2 * ω.1.1 + ((ω.2 0).1 + (ω.2 1).1)) ∧
    Hides (dealing 0 2 [0, 1, 2]) back := by
  refine ⟨blank, by simp [Apart, dealing], fun h => by simpa [Apart, back, spend] using (h ()).1,
    fun ω => ⟨fun tape => (back_part ω tape).trans (back_part ω _).symm, ?_⟩, hides (other 0) (by decide) fun j ω t => by
      fin_cases j <;> simp [view, near, other, back, spend, weight, Spending.final, dealing, run, act, restart, launch,
        coins, x, funext_iff, Fin.forall_fin_succ] <;> (repeat' constructor) <;> grind⟩
  rw [Spending.response, sum_add_distrib]
  exact congrArg₂ _ (keyPart _ _ _ _ _ ω) (back_part ω _)

/-- A nonce that parties 1 and 2 deal after the restart. -/
def fresh : Spending (toy true false) World Unit F := spend {1} [] (dealing 1 2 [1, 2, 3]) false ![0, 3, 3, 0]

theorem fresh_part (ω : World) (tape : ℕ → F × F) : fresh.part () tape (fresh.moment ω) = (tape 0).1 + (tape 1).1 := by
  simpa [fresh, spend, Spending.part, Spending.final, dealing, run, act, restart, launch] using weights _ _ _ _

/-- Control: new stock is spent after the restart, and no single party gets the key. -/
theorem new_stock : Blank true false ∧ fresh.Silent {0} ∧
    (∀ ω, ¬ fresh.Prepared ω ∧ fresh.response ω = 2 * ω.1.1 + ((ω.2 0).1 + (ω.2 1).1)) ∧ Hides [] fresh := by
  refine ⟨blank, fun _ => ⟨by simp [Apart, fresh, spend, dealing], by simp [fresh, spend]⟩, fun ω => ⟨fun h => ?_, ?_⟩,
    hides (other 1) (by decide) fun j ω t => by
      fin_cases j <;> simp [view, near, other, fresh, spend, weight, Spending.final, dealing, run, act, restart, launch,
        coins, x, funext_iff, Fin.forall_fin_succ] <;> (repeat' constructor) <;> grind⟩
  · have := (h fun _ => (0, 0)).trans (h fun _ => (1, 0)).symm
    rw [fresh_part, fresh_part] at this
    exact absurd this (by decide)
  · rw [Spending.response, sum_add_distrib]
    exact congrArg₂ _ (keyPart _ _ _ _ _ ω) (fresh_part ω _)

/-- Party 3 sends pads to parties 0 and 1. Each of them draws a value and sends it to party 2 under its pad. -/
def padding : List (Event (toy true false)) :=
  [.step 3 (fun _ => 0) .pads, .step 0 (fun _ => 1) .mask, .step 1 (fun _ => 1) .mask, .step 2 (fun _ => 1) .take]

/-- Party 2 adds the padded values, and party 3 takes its pads away. -/
def padded : Spending (toy true false) World Unit F := spend {1} padding [] true ![0, 0, 1, -1]

/-- A shift of the world that moves the key by 1, one pad and one value, and that party `j` does not see. -/
def shift (j : Fin 4) : World :=
  let u : F := x j ^ 3
  let a : F := 4 * (1 - u * x 3)
  ((1, -u), fun n => if n = 0 then (if j = 0 then (0, a) else (a, 0)) else
    if n = (if j = 0 then 2 else 1) then (-3 * (1 - u * x 2) - a, 0) else (0, 0))

/-- Control on the word *holds*. Among the parties that answer, only the state of party 2 depends on the coins that make
the nonce. Yet the nonce is spent and no single party gets the key. So party 3, whose pads enter the object's part, must
count as a holder. -/
theorem pads_count : padded.Silent {0} ∧
    (∀ ω, padded.Prepared ω ∧ padded.response ω = 2 * ω.1.1 + ((ω.2 1).1 + (ω.2 2).1)) ∧
    (∀ ω ω', ω.2 0 = ω'.2 0 → ∀ p ∈ ({1, 3} : Finset (Fin 4)), (padded.moment ω).slot p = (padded.moment ω').slot p) ∧
    Hides padding padded := by
  refine ⟨fun _ => ⟨by simp [Apart, padded, spend], by simp [padded, spend]⟩, fun ω => ⟨fun _ => rfl, ?_⟩,
    fun ω ω' h => ?_, hides shift (by decide) fun j ω t => by
      fin_cases j <;> simp [view, near, padded, shift, spend, weight, Spending.final, padding, run, act, restart, launch,
        coins, x, funext_iff, Fin.forall_fin_succ] <;> (repeat' constructor) <;> grind⟩
  · rw [Spending.response, sum_add_distrib]
    refine congrArg₂ _ (keyPart _ _ _ _ _ ω) ?_
    simp [padded, spend, Spending.final, padding, run, act, restart, launch, coins]
    ring
  · simp [padded, spend, padding, run, act, restart, launch, coins, h]

/-- Five parties, of which party 4 stands for the chain. A dealer posts its nonce under a pad and sends the pad to the
others. The chain passes records on. -/
abbrev relay : Design (Fin 5) where
  State := List F
  Files := Unit
  Msg := F
  Shown := Bool
  Coin := F × F
  step p s inbox deal coin :=
    let got := s ++ inbox 0 ++ inbox 4
    (got, fun d => if deal then [if d = 4 then coin.1 + coin.2 else coin.2] else if p = 4 then got else [], [])
  files _ := ()
  boot _ _ := []

/-- Party 0 deals, and the chain and parties 1 and 2 take its messages. -/
def posting : List (Event relay) :=
  .step 0 (fun _ => 0) true :: [4, 1, 2].map fun p => .step p (fun q => if q = 0 then 1 else 0) false

/-- After the restart of party 1, party 2 reads the record and takes the pad away. -/
def posted (k : Fin 5 → F) : Spending relay (F × F) F F where
  pub ω := ω.1 + ω.2
  moment ω := restart {1} (run posting (fun _ => ω) (launch fun _ => ()))
  later _ := [.step 2 (fun q => if q = 4 then 1 else 0) false]
  tape _ _ := 0
  answer _ := {2, 3}
  keyTerm _ := k
  term _ _ s := s.getD 1 0 - s.getD 0 0

/-- With a record on the chain the premises on restarts hold. The record alone fits every nonce, and party 2 alone opens
the response. -/
theorem on_chain (k : Fin 5 → F) (ω : F × F) : (posted k).response ω = k 2 + k 3 + ω.1 ∧
    (∀ y, ∃ ω', (posted k).pub ω' = (posted k).pub ω ∧ ω'.1 = y) ∧
    (posted k).Opens {2} (fun π p => if p ∈ ({4} : Finset (Fin 5)) then ⟨[π], fun _ => [π]⟩ else ⟨[], fun _ => []⟩) ω := by
  refine ⟨?_, fun y => ⟨(y, ω.1 + ω.2 - y), by simp [posted], rfl⟩, ?_⟩
  · simp [posted, posting, Spending.response, Spending.final, run, act, restart, launch]
    ring
  · have h := ((Proof.restarts (Fin 5) 1 {4} {3} {0} {1} _ _ _ _ (posted k) (fun _ => posting) (fun _ _ => [])
      (fun π _ => ⟨[π], fun _ => [π]⟩) (by simp) (by simp) (by simp) (by simp) (fun _ => by simp [Apart, posting])
      fun _ => ⟨by simp [Apart, posted], by simp [posted]⟩).2.2 ω (fun _ => ()) (fun _ => ω) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) (by simp [posted, posting, run, act, launch])).2 fun _ => by
        simp [posted, posting, Spending.part, Spending.final, run, act, restart, launch]
    rwa [show ({4} ∪ {3} ∪ {0} ∪ {1} : Finset (Fin 5))ᶜ = {2} by decide] at h

end Objects

section Sizes
open Common LowerBounds.Copies

/-- A party adds its coin to its state and sends nothing. -/
abbrev keeper : Design (Fin 25) where
  State := Vec 5 Fq
  Files := Unit
  Msg := Unit
  Shown := Unit
  Coin := Vec 5 Fq
  step _ s _ _ coin := (s + coin, fun _ => [], [])
  files _ := ()
  boot _ _ := 0

/-- Party 16 draws the nonce `y`. Parties 0 to 7 fall silent, party 8 restarts, and the 17 parties from 8 on answer with
the key terms `k`. -/
def large (k : Fin 25 → Vec 5 Fq) : Spending keeper (Vec 5 Fq) Unit (Vec 5 Fq) where
  pub _ := ()
  moment y := restart {8} (run [.step 16 (fun _ => 0) ()] (fun _ => y) (launch fun _ => ()))
  later _ := []
  tape _ _ := 0
  answer _ := Ici 8
  keyTerm _ := k
  term _ _ s := s

/-- At 25 parties, with 8 silent and one restart, the 8 parties from 9 to 16 get a short key from the response
`c s + y`, for each nonce `y` and each challenge. -/
theorem at_25 (k : Fin 25 → Vec 5 Fq) (c : Fin 256 → ℤ) (s : Vec 5 ℤ) (hk : ∑ p ∈ Ici 8, k p = scale c (modq s))
    (hc : c ≠ 0) (h49 : ∑ i, |c i| ≤ 49) (hs : size s ≤ 42757) (y : Vec 5 Fq) (tape : ℕ → Vec 5 Fq) :
    #(Icc 9 16 : Finset (Fin 25)) = 8 ∧ (large k).response y = scale c (modq s) + y ∧
    extractMod c 0 ((large k).response y) ((large k).guess (Icc 9 16) (fun _ _ => ⟨0, fun _ => []⟩) tape y) =
      fun i => (s i : ℚ) := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [Spending.response, sum_add_distrib]
    refine congrArg₂ _ hk ?_
    rw [sum_eq_single_of_mem (16 : Fin 25) (by simp [large]) fun p _ hp => ?_] <;>
      simp [large, Spending.final, run, act, restart, launch, *]
  · have h := ((Proof.restarts (Fin 25) 8 ∅ (Ici 17) (Iic 7) {8} _ _ _ _ (large k) (fun _ => [.step 16 (fun _ => 0) ()])
      (fun _ _ => 0) (fun _ _ => ⟨0, fun _ => []⟩) (by simp) (by decide) (by decide) (by decide)
      (fun _ => by simp [Apart]) fun _ => ⟨by simp [Apart, large],
        (by decide : Disjoint (Ici 8 : Finset (Fin 25)) (Iic 7))⟩).2.2
      y (fun _ => ()) (fun _ => y) rfl (fun _ _ => rfl) (fun _ _ => rfl) (by simp)).2 fun _ => rfl
    rw [show (∅ ∪ Ici 17 ∪ Iic 7 ∪ {8} : Finset (Fin 25))ᶜ = Icc 9 16 by decide] at h
    simp only [ite_self] at h
    exact Proof.keyShort _ _ _ _ 5 (large k) _ _ y c s h hk hc h49 hs tape

/-- The signer at 25 parties shows sizes alone. One party draws its nonce, and opens the response with no silent party
and no restart. -/
theorem one_party_opens (k : Fin 25 → Vec 5 Fq) (y : Vec 5 Fq) :
    Spending.Opens { large k with moment := fun y => run [.step 16 (fun _ => 0) ()] (fun _ => y) (launch fun _ => ()) }
      {16} (fun _ _ => ⟨0, fun _ => []⟩) y := by
  refine Proof.holders _ _ _ _ _ _ {16} ∅ _ y (fun _ => ⟨by simp [Apart, large], by simp⟩) (fun p hp _ => ?_) fun _ => rfl
  have : p ≠ 16 := by simpa using hp
  simp [run, act, launch, this, keeper]

end Sizes

section Statements

/-- What a restart does to the right to sign: it returns, the files keep it, or it is gone. -/
inductive Mode | forget | keep | refuse

/-- Party 0 proposes the statement that it is shown. A party that may still sign signs the first proposal that it
hears. -/
abbrev once (mode : Mode) : Design (Fin 4) where
  State := Bool
  Files := Bool
  Msg := Bool
  Shown := Option Bool
  Coin := Unit
  step p may inbox shown _ :=
    (may && (inbox 0).isEmpty, fun _ => if p = 0 then shown.toList else [], if may then (inbox 0).take 1 else [])
  files := id
  boot _ φ := match mode with | .forget => true | .keep => φ | .refuse => false

variable {mode : Mode}

/-- Party 0 proposes `b` and the parties of `T` hear it. All of them are shown the same public input. -/
def propose (b : Bool) (T : List (Fin 4)) : List (Event (once mode)) :=
  .step 0 (fun _ => 0) (some b) :: T.map fun p => .step p (fun q => if q = 0 then 1 else 0) none

/-- All parties may sign. -/
def start : Cfg (once mode) := ⟨fun _ => ⟨true, fun _ => []⟩, []⟩

/-- With no mark on disk, each of two statements gets three signers of four, and the honest party 1 signs both. All
honest parties are shown the same input throughout, and the corrupt party 0 makes up its two proposals. -/
theorem signs_twice :
    let both := twice (D := once .forget) {0} 1 (propose false [0, 1, 2]) (propose true [0, 1, 3]) default default start
    (shown (D := once .forget) {0} (propose false [0, 1, 2] ++ propose true [0, 1, 3])).Pairwise Eq ∧
    3 ≤ #(signers both false) ∧ 3 ≤ #(signers both true) ∧ 1 ∈ signers both false ∧ 1 ∈ signers both true := by
  have h := Proof.twice (Fin 4) 1 {0} {2} {3} {0} 1 (once .forget) Eq start (propose false [0, 1, 2])
    (propose true [0, 1, 3]) default default false true (by simp) (by simp) (by simp) (by simp) (by decide) rfl
    (by simp [Apart, propose]) (by simp [Apart, propose]) (by decide +kernel) (by decide +kernel)
    (by simp [shown, propose]) (by simp [shown, propose]) (by simp [shown, propose]) rfl
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

theorem not_both {D : Design (Fin 4)} [DecidableEq D.Msg] {c : Cfg D} {a b : D.Msg}
    (h : ∀ p, p ≠ 0 → ¬ ((p, a) ∈ c.posts ∧ (p, b) ∈ c.posts)) : ¬ (3 ≤ #(signers c a) ∧ 3 ≤ #(signers c b)) := by
  intro ⟨h0, h1⟩
  have meet : signers c a ∩ signers c b ⊆ {0} := fun p hp => by
    by_contra hn
    simp only [signers, mem_inter, mem_filter, mem_univ, true_and] at hp
    exact h p (by simpa using hn) hp
  have := card_union_add_card_inter (signers c a) (signers c b)
  have := card_le_card meet
  have := card_le_univ (signers c a ∪ signers c b)
  simp only [card_singleton, Fintype.card_fin] at *
  omega

/-- No party but 0 has signed both statements, and one that has signed may sign no more. -/
def Once (c : Cfg (once mode)) : Prop :=
  ∀ p, p ≠ 0 → (∀ b, (p, b) ∈ c.posts → (c.slot p).state = false) ∧ ¬ ((p, false) ∈ c.posts ∧ (p, true) ∈ c.posts)

theorem once_restart (hm : mode ≠ .forget) (R : Finset (Fin 4)) {c : Cfg (once mode)} (h : Once c) :
    Once (restart R c) := fun p hp => ⟨fun b hb => by
      have := (h p hp).1 b hb
      cases mode <;> by_cases hR : p ∈ R <;> simp_all [restart], (h p hp).2⟩

theorem once_run (hm : mode ≠ .forget) (es : List (Event (once mode))) (tape : ℕ → Unit) {c : Cfg (once mode)}
    (h : Once c) : Once (run es tape c) := by
  induction es generalizing tape c with
  | nil => exact h
  | cons e es ih =>
    refine ih _ ?_
    cases e with
    | restart p => exact once_restart hm _ h
    | step p pick shown =>
      intro q hq
      have := h q hq
      by_cases e : q = p
      · subst e
        generalize hi : ((c.slot 0).sent q).take (pick 0) = i
        simp only [act, hi, if_true]
        clear hi
        cases hs : (c.slot q).state <;> rcases i with _ | ⟨_ | _, _⟩ <;> simp_all
      · simpa [act, e, Ne.symm e] using this

/-- Control: if the files keep the mark, or a restarted process signs nothing, no two schedules give both statements
three signers. -/
theorem signs_once (hm : mode ≠ .forget) (es es' : List (Event (once mode))) (tape tape' : ℕ → Unit) :
    let both := twice {0} 1 es es' tape tape' start
    ¬ (3 ≤ #(signers both false) ∧ 3 ≤ #(signers both true)) := by
  intro both
  have h : Once both := once_run hm es' tape' fun p hp => by
    simpa [rewind, hp] using once_restart hm {1} (once_run hm es tape (c := start) fun _ _ => by simp [start]) p hp
  exact not_both fun p hp => (h p hp).2

/-- A party echoes, once in each process, the block that its chain shows as final. -/
abbrev echo : Design (Fin 4) where
  State := Bool
  Files := Unit
  Msg := Bool
  Shown := Option Bool
  Coin := Unit
  step _ may _ final _ := (may && final.isNone, fun _ => [], if may then final.toList else [])
  files _ := ()
  boot _ _ := true

theorem echo_run (v : Bool) (es : List (Event echo)) (h : ∀ s ∈ shown {0} es, s = none ∨ s = some v) (tape : ℕ → Unit)
    {c : Cfg echo} (hc : ∀ p, p ≠ 0 → (p, !v) ∉ c.posts) : ∀ p, p ≠ 0 → (p, !v) ∉ (run es tape c).posts := by
  induction es generalizing tape c with
  | nil => exact hc
  | cons e es ih =>
    refine ih (fun s hs => h s ((List.sublist_cons_self e es).filterMap _ |>.subset hs)) _ fun q hq => ?_
    cases e with
    | restart p => exact hc q hq
    | step p pick s =>
      have := hc q hq
      by_cases e : q = p
      · subst e
        rcases h s (by simp [shown, hq]) with rfl | rfl <;> simp [act, this]
      · simp [act, this, Ne.symm e]

/-- Control: a restarted echo forgets and signs again. Yet if a block that was shown as final stays final, no two
schedules give both statements three signers. -/
theorem echo_once : (∀ v, (run (D := echo) [.step 1 (fun _ => 0) (some v), .restart 1, .step 1 (fun _ => 0) (some v)]
      default (launch default)).posts = [(1, v), (1, v)]) ∧
    ∀ (es es' : List (Event echo)) (tape tape' : ℕ → Unit),
      (shown {0} (es ++ es')).Pairwise (fun s s' => s = none ∨ s' = s) →
      let both := twice {0} 1 es es' tape tape' (launch default)
      ¬ (3 ≤ #(signers both false) ∧ 3 ≤ #(signers both true)) := by
  refine ⟨by decide +kernel, fun es es' tape tape' h => ?_⟩
  intro both
  obtain ⟨v, hv⟩ : ∃ v, ∀ s ∈ shown {0} (es ++ es'), s = none ∨ s = some v := by
    generalize shown {0} (es ++ es') = l at h
    induction l with
    | nil => exact ⟨true, by simp⟩
    | cons s l ih =>
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
      rcases s with _ | v
      · obtain ⟨v, hv⟩ := ih h2
        exact ⟨v, by simpa using hv⟩
      · exact ⟨v, List.forall_mem_cons.2 ⟨.inr rfl, fun s hs => .inr ((h1 s hs).resolve_left (by simp))⟩⟩
  simp only [shown, List.filterMap_append, List.mem_append] at hv
  have := echo_run v es' (fun s hs => hv s (.inr hs)) tape' (c := rewind {0} (launch default) (restart {1}
    (run es tape (launch default)))) (echo_run v es (fun s hs => hv s (.inl hs)) tape (by simp [launch]))
  refine not_both (c := both) (a := false) (b := true) fun p hp hb => this p hp ?_
  cases v
  exacts [hb.2, hb.1]

/-- Party 0 proposes. A process notes the clock at its first step. It signs the first proposal that it hears from clock
1 on, if it started at clock 0. -/
abbrev dated : Design (Fin 4) where
  State := Option ℕ × Bool
  Files := Unit
  Msg := Bool
  Shown := Option Bool × ℕ
  Coin := Unit
  step p s inbox input _ :=
    let out := if s.2 ∧ s.1.getD input.2 = 0 ∧ 1 ≤ input.2 then (inbox 0).take 1 else []
    ((some (s.1.getD input.2), s.2 && out.isEmpty), fun _ => if p = 0 then input.1.toList else [], out)
  files _ := ()
  boot _ _ := (none, true)

/-- Party 0 proposes `b`. The parties of `T` step at clock 0, and hear the proposal at clock 1. -/
def dates (b : Bool) (T : List (Fin 4)) : List (Event dated) :=
  .step 0 (fun _ => 0) (some b, 0) :: (T.map fun p => .step p (fun _ => 0) (none, 0)) ++
    T.map fun p => .step p (fun q => if q = 0 then 1 else 0) (none, 1)

/-- An honest party that has signed signs no more while the clocks of the events `es` are at least 1. -/
def Done (c : Cfg dated) (es : List (Event dated)) : Prop :=
  ∀ p, p ≠ 0 → (∀ b, (p, b) ∈ c.posts → ((c.slot p).state.2 = false ∨ (c.slot p).state.1 ≠ some 0) ∧
    ∀ s ∈ shown {0} es, 1 ≤ s.2) ∧ ¬ ((p, false) ∈ c.posts ∧ (p, true) ∈ c.posts)

theorem done_run (es rest : List (Event dated)) (ho : (shown {0} (es ++ rest)).Pairwise fun s s' => s.2 ≤ s'.2)
    (tape : ℕ → Unit) {c : Cfg dated} (h : Done c (es ++ rest)) : Done (run es tape c) rest := by
  induction es generalizing tape c with
  | nil => exact h
  | cons e es ih =>
    have sub : (shown {0} (es ++ rest)).Sublist (shown {0} (e :: es ++ rest)) :=
      (List.sublist_cons_self e (es ++ rest)).filterMap _
    refine ih (ho.sublist sub) _ fun q hq => ?_
    have h1 := fun b hb => And.imp_right (fun h s hs => h s (sub.subset hs)) ((h q hq).1 b hb)
    have h2 := (h q hq).2
    cases e with
    | restart p =>
      refine ⟨fun b hb => ⟨?_, (h1 b hb).2⟩, h2⟩
      have := (h1 b hb).1
      by_cases e : q = p <;> simp_all [act, restart]
    | step p pick s =>
      by_cases e : q = p
      · subst e
        have now : (∃ b, (q, b) ∈ c.posts) → 1 ≤ s.2 := fun ⟨b, hb⟩ => ((h q hq).1 b hb).2 s (by simp [shown, hq])
        have next : ∀ s' ∈ shown {0} (es ++ rest), s.2 ≤ s'.2 := by
          have e : shown {0} (Event.step q pick s :: es ++ rest) = s :: shown {0} (es ++ rest) := by simp [shown, hq]
          exact (List.pairwise_cons.1 (e ▸ ho)).1
        by_cases old : ∃ b, (q, b) ∈ c.posts
        · obtain ⟨b₀, hb₀⟩ := old
          have t1 := now ⟨b₀, hb₀⟩
          have quiet : ¬ ((c.slot q).state.2 = true ∧ (c.slot q).state.1.getD s.2 = 0 ∧ 1 ≤ s.2) := by
            rcases (h1 b₀ hb₀).1 with h3 | h3
            · simp [h3]
            · rcases hs : (c.slot q).state.1 with _ | n <;> (simp_all; try omega)
          simp only [act, if_true, quiet, if_false, List.map_nil, List.append_nil]
          refine ⟨fun b hb => ⟨?_, (h1 b hb).2⟩, h2⟩
          rcases (h1 b₀ hb₀).1 with h3 | h3
          · simp [h3]
          · rcases hs : (c.slot q).state.1 with _ | n <;> (simp_all; try omega)
        · push Not at old
          generalize hi : ((c.slot 0).sent q).take (pick 0) = i
          simp only [act, hi, if_true]
          split_ifs with h3
          · refine ⟨fun b hb => ⟨?_, fun s' hs' => h3.2.2.trans (next s' hs')⟩, ?_⟩
            · rcases i with _ | ⟨_, _⟩
              · exact absurd (by simpa using hb) (old b)
              · simp
            · rcases i with _ | ⟨_ | _, _⟩ <;> simp [old]
          · simp [old]
      · simpa [act, e, Ne.symm e] using And.intro h1 h2

/-- Control: a process that signs nothing older than its start signs twice if its clock is turned back. If clocks never
fall, no two schedules give both statements three signers. -/
theorem dated_once :
    (let both := twice {0} 1 (dates false [0, 1, 2]) (dates true [0, 1, 3]) default default (launch default);
      1 ∈ signers both false ∧ 1 ∈ signers both true) ∧
    ∀ (es es' : List (Event dated)) (tape tape' : ℕ → Unit),
      (shown {0} (es ++ es')).Pairwise (fun s s' => s.2 ≤ s'.2) →
      let both := twice {0} 1 es es' tape tape' (launch default)
      ¬ (3 ≤ #(signers both false) ∧ 3 ≤ #(signers both true)) := by
  refine ⟨by decide +kernel, fun es es' tape tape' h => ?_⟩
  intro both
  have h1 := done_run es es' h tape (c := launch default) fun p _ => by simp [launch]
  have h2 : Done both [] := done_run es' [] (by
    rw [List.append_nil]; exact h.sublist ((List.sublist_append_right es es').filterMap _)) tape' fun p hp => by
      rw [List.append_nil]
      refine ⟨fun b hb => ⟨?_, ((h1 p hp).1 b hb).2⟩, (h1 p hp).2⟩
      have := ((h1 p hp).1 b hb).1
      by_cases e : p = 1 <;> simp_all [rewind, restart]
  exact not_both fun p hp => (h2 p hp).2

end Statements

end LowerBounds.Signer.Restart.Witness
