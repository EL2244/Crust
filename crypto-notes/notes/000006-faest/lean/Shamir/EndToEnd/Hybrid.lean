import Shamir.EndToEnd.HybridCount
import Shamir.EndToEnd.HybridStreams
import Rep3.EndToEnd.Hybrid
/-! Each instance is replaced by the box and its simulator at the moment when the last honest member joins it. -/
namespace Faest.Shamir.E2E.Hybrid
open Prog hiding pure bind
open Rep3 (Output Program)
open Rep3.E2E.Hybrid (findSome_congr avg_le_add expect_le_add_on expect_le_add)
variable {α : Type} {n : Nat}

/-! ## One instance -/

abbrev Final (n : Nat) := List (Action n) → Bool

noncomputable def play (Z : Env n) (w : World n) (φ : Final n) (h : List (Action n)) : Rat :=
  (Z.simulate (S := Acts n) (S' := Sig.empty) (fun a h => .pure (w (h ++ [a]), h ++ [a])) h).expect fun r => ind ((r.1 && φ r.2) = true)

/-- f w φ h is the chance that some environment accepts and φ holds at the end, if it goes on from the history h. -/
def IsEnv (f : World n → Final n → List (Action n) → Rat) : Prop := ∃ Z, ∀ w φ h, play Z w φ h = f w φ h

theorem IsEnv.avg {m} {f : Fin (m + 1) → World n → Final n → List (Action n) → Rat} (e : ∀ i, IsEnv (f i)) :
    IsEnv fun w φ h => avg (f · w φ h) := by
  obtain ⟨Z, e⟩ := Classical.axiomOfChoice e
  exact ⟨.unif m Z, fun w φ h => (expect_unif ..).trans (avg_congr fun i => e i w φ h)⟩

theorem IsEnv.expect {f : α → World n → Final n → List (Action n) → Rat} (e : ∀ a, IsEnv (f a)) (p : Prog Sig.empty α) :
    IsEnv fun w φ h => p.expect (f · w φ h) := by
  induction p with
  | pure a => exact e a
  | unif n k ih => simp only [expect_unif]; exact .avg ih
  | query q => nomatch q

theorem IsEnv.act {f : View n Output → World n → Final n → List (Action n) → Rat} (e : ∀ v, IsEnv (f v)) (a) :
    IsEnv fun w φ h => f (w (h ++ [a])) w φ (h ++ [a]) := by
  obtain ⟨Z, e⟩ := Classical.axiomOfChoice e
  exact ⟨.query a Z, fun w φ h => e _ w φ _⟩

theorem IsEnv.replay {f : World n → Final n → List (Action n) → Rat} (e : IsEnv f) (l) : IsEnv fun w φ h => f w φ (h ++ l) := by
  induction l with
  | nil => simpa using e
  | cons a l ih => simpa using IsEnv.act (fun _ => ih) a

def clean (Φ : Frame n) (c : Members n) (P : Program) (coins : BitVec P.coins) (S : Simulator n) : Final n := fun h =>
  !Φ.collides (S.pair (h.map Action.hide) ((boxOutput c Φ.roles P coins S h).map (Φ.roles.only c)))

theorem IsEnv.close {f : World n → Final n → List (Action n) → Rat} {Φ : Frame n} {π P sim ε} (e : IsEnv f) (R : Φ.Realises π P sim ε)
    (E : Setting n) (few : E.corrupt.size ≤ Φ.d) (h) :
    Faest.avg (fun σ : BitVec (Φ.ids.length * Φ.length) => Faest.avg fun coins =>
      f (ideal E.corrupt Φ.roles P coins (sim E (cut Φ.ids Φ.length σ))) (clean Φ E.corrupt P coins (sim E (cut Φ.ids Φ.length σ))) h) ≤
      Faest.avg (fun σ : BitVec (Φ.ids.length * Φ.length) => f (E.real π Φ.ids (cut Φ.ids Φ.length σ)) (fun _ => true) h) + ε := by
  obtain ⟨Z, e⟩ := e.replay h
  have e (w φ) := e w φ []
  simp only [play, List.nil_append] at e
  have := R.unlessCollision E Z few
  simp only [Frame.realProb, Frame.idealRun, interact, prob_eq, bind_eq, pure_eq, expect_bind, expect_bits, expect_pure] at this
  simpa only [← e, clean, Bool.and_true] using this

theorem boxOutput_none {c R P coins} {S : Simulator n} {h} (e : allJoined c h = false) : boxOutput c R P coins S h = none :=
  List.findSome?_eq_none_iff.2 fun n _ => ite_eq_right fun x => by simpa [e] using allJoined_append (h.drop n) x

theorem boxOutput_snoc {c R P coins} {S : Simulator n} {h a} (e : allJoined c (h ++ [a]) = true) : boxOutput c R P coins S (h ++ [a]) =
    (boxOutput c R P coins S h).or ((S.supply ((h ++ [a]).map Action.hide)).map fun x =>
      P.run (R.inputs P fun i => if c i then x else inputOf (h ++ [a]) i) coins) := by
  rw [boxOutput, List.range_succ, List.findSome?_append, List.findSome?_singleton, List.take_length, ite_eq_left e, List.length_append]
  congr 1
  exact findSome_congr fun n hn => by rw [List.take_append_of_le_length (Nat.le_of_lt_succ (List.mem_range.1 hn))]

theorem ideal_eq (c R P coins) (S : Simulator n) (h) : ideal c R P coins S h =
    Scenario.released (S.view (h.map Action.hide) ((boxOutput c R P coins S h).map (R.only c)))
      fun i => (boxOutput c R P coins S h).map (R.only (· = i)) := by
  simp only [ideal, Scenario.released]
  congr 1; funext i
  generalize View.status _ i = x
  cases x <;> cases boxOutput c R P coins S h <;> rfl

theorem real_congr (E : Setting n) {π π' : Protocol n} (e : ∀ i, E.corrupt i = false → π i = π' i) (ids σ) :
    E.real π ids σ = E.real π' ids σ := by
  funext h
  unfold Setting.real viewAfter
  congr 2; funext N a
  cases a with
  | join i x y =>
    cases c : E.corrupt i
    · simp only [Net.act, Protocol.start, e i c]
    · simp [Net.act, c]
  | _ => rfl

/-! ## Worlds in which some instances are ideal -/
variable (D : Scenario) (M : Simulation D.G)

def realView (job : Job D.G) (I : Instance D.G) : View D.G.n Output :=
  I.streams.elim (D.setUpView job I) fun σ => (D.setting job I).real (fun i => D.protocol job (I.pk i) i) D.ids σ I.history

def idealView (job : Job D.G) (I : Instance D.G) (out : Option Output) : View D.G.n Output :=
  (D.simulatorOf M job I).elim (D.setUpView job I) fun sim =>
    Scenario.released (sim.view (I.history.map Action.hide) (out.map ((D.roles job).only D.corrupted)))
      fun i => out.map ((D.roles job).only (· = i))

def box (job : Job D.G) (I : Instance D.G) : Option Output → Prog Sig.empty (Option Output)
  | some o => .pure (some o)
  | none => ((D.simulatorOf M job I).bind (·.supply (I.history.map Action.hide))).elim (.pure none) fun x =>
    (D.runProgram job (I.pk D.lead) fun i => if i ∈ D.corrupt then x else inputOf I.history i).bind fun o => .pure (some o)

def answer (isIdeal : Bool) (job : Job D.G) (I : Instance D.G) (out : Option Output) : Prog Sig.empty (View D.G.n Output × Option Output) :=
  if isIdeal then (box D M job I out).bind fun out => .pure (idealView D M job I out, out) else .pure (realView D job I, out)

def draw (isIdeal : Bool) (job : Job D.G) : Prog Sig.empty (Streams D.G.n) :=
  if isIdeal then D.simulatorCoins job else (D.askStreams job).lift (S := Rep3.E2E.Streams) bits

/-- The expected payoff if the instances in T are ideal. -/
noncomputable def value (T : Job D.G → Bool) (F : Bool → Scenario.Boxed D.G → Rat) : Prog (Boxes D.G) Bool → Scenario.Boxed D.G → Rat
  | .pure b, s => F b s
  | .unif _ k, s => avg fun i => value T F (k i) s
  | .query m k, s => (D.record (draw D (T m.job)) m (s m.job).1).expect fun I => (answer D M (T m.job) m.job I (s m.job).2).expect fun r =>
    value T F (k r.1) (update s m.job (I, r.2))

def NoColl (T : Job D.G → Bool) (s : Scenario.Boxed D.G) : Prop :=
  ∀ j x, T j = true → D.pairOf M s j = some x → (D.frame .keyGen).collides x = false

noncomputable def lose (T : Job D.G → Bool) (b : Bool) (s : Scenario.Boxed D.G) : Rat := ind (b = false ∧ NoColl D M T s)
noncomputable def loseAll (b : Bool) (s : Scenario.Boxed D.G) : Rat := ind (¬ (b = true ∨ D.Clash s) ∧ NoColl D M (fun _ => true) s)

theorem value_ideal (F X s) : (X.simulate (D.idealBoxes M D.runProgram) s).expect (fun r => F r.1 r.2) = value D M (fun _ => true) F X s := by
  induction X generalizing s with
  | pure => rfl
  | unif n k ih => simp only [simulate_unif, expect_unif, ih, value]
  | query m k ih =>
    have e : draw D true = D.simulatorCoins := rfl
    simp only [simulate_query, Scenario.idealBoxes, expect_bind, expect_pure, ih, value, answer, ite_true, e]
    congr 1; funext I; congr 1
    cases (s m.job).2 with
    | some => rfl
    | none => simp only [box]; cases (D.simulatorOf M m.job I).bind _ <;> rfl

theorem lift_drawStrings {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (ids : List (StreamId n)) :
    (drawStrings ids).lift g = drawStrings ids := by
  simp only [drawStrings, bind_eq, pure_eq, lift_bind, lift_pure, lift_mapList, lift_bits]

theorem record_lift (m I) :
    (D.record D.askStreams m I).lift (S := Rep3.E2E.Streams) (S' := Sig.empty) bits = D.record (draw D false) m I := by
  obtain ⟨job, a, pk⟩ := m
  cases a <;> simp only [Scenario.record, apply_ite (lift _), bind_eq, pure_eq, lift_bind, lift_pure, lift_drawStrings]
  rfl

theorem fst_update {β} (s : Job D.G → α × β) (job a b) : (fun j => (update s job (a, b) j).1) = update (fun j => (s j).1) job a := by
  funext j; unfold update; split <;> rfl

theorem value_real (X) (s : Scenario.Boxed D.G) :
    ((X.simulate D.givenStreams fun j => (s j).1).lift (S := Rep3.E2E.Streams) bits).expect (fun r => ind (r.1 = false)) =
      value D M (fun _ => false) (lose D M fun _ => false) X s := by
  induction X generalizing s with
  | pure => exact ind_congr ⟨fun e => ⟨e, nofun⟩, And.left⟩
  | unif n k ih => simp only [simulate_unif, lift_unif, expect_unif, ih, value]
  | query m k ih =>
    simp only [value, ← ih, fst_update, simulate_query]
    rw [Scenario.givenStreams]
    simp only [bind_eq, lift_bind, expect_bind, record_lift]
    rfl

theorem value_nonneg (T T' X s) : 0 ≤ value D M T (lose D M T') X s := by
  induction X generalizing s with
  | pure => exact ind_nonneg _
  | unif n k ih => exact avg_nonneg fun i => ih i s
  | query m k ih => exact expect_nonneg _ fun _ => expect_nonneg _ fun _ => ih _ _

theorem record_full (dr) (m : Move D.G) (I : Instance D.G) (e : allJoined D.corrupted I.history = true) :
    D.record (S := Sig.empty) dr m I = .pure { I with history := I.history ++ [m.action] } :=
  record_old D _ m I fun i _ _ _ hi => allJoined_iff.1 e i (by simpa [Scenario.corrupted] using hi)

def Bad (job : Job D.G) (I : Instance D.G) : Prop := ¬ job.Proper ∨ ∃ i, i ∉ D.corrupt ∧ I.pk i ≠ I.pk D.lead

theorem value_clash (T X job) (s : Scenario.Boxed D.G)
    (h : allJoined D.corrupted (s job).1.history = true ∧ (s job).1.streams.isSome = true ∧ Bad D job (s job).1) :
    value D M T (loseAll D M) X s = 0 := by
  induction X generalizing s with
  | pure => exact ind_false fun x => x.1 (.inr ⟨job, h.2⟩)
  | unif n k ih => simp only [value, ih _ s h, avg_const]
  | query m k ih =>
    by_cases e : job = m.job
    · subst e
      have this (v o) := ih v (update s m.job ({ (s m.job).1 with history := (s m.job).1.history ++ [m.action] }, o))
        (by rw [update_same]; exact ⟨allJoined_append _ h.1, h.2⟩)
      simp only [value, record_full D _ m _ h.1, expect_pure, this, expect_const]
    · have this (v x) := ih v (update s m.job x) (by rwa [update_other _ _ e])
      simp only [value, this, expect_const]

/-! ## Replacing one instance -/
section
variable (T : Job D.G → Bool) (job : Job D.G)

/-- The caller and the other instances, as an environment for job. -/
noncomputable def around : Prog (Boxes D.G) Bool → Scenario.Boxed D.G → World D.G.n → Final D.G.n → List (Action D.G.n) → Rat
  | .pure b, s, _, φ, h => ind ((b = false ∧ NoColl D M T s) ∧ φ h = true)
  | .unif _ k, s, w, φ, h => avg fun i => around (k i) s w φ h
  | .query m k, s, w, φ, h => if m.job = job then around (k (w (h ++ [m.action]))) s w φ (h ++ [m.action]) else
    (D.record (draw D (T m.job)) m (s m.job).1).expect fun I => (answer D M (T m.job) m.job I (s m.job).2).expect fun r =>
      around (k r.1) (update s m.job (I, r.2)) w φ h

open Classical in
theorem around_env (X s) : IsEnv fun w φ h => around D M T job X s w φ h := by
  induction X generalizing s with
  | pure b => exact ⟨.pure (decide (b = false ∧ NoColl D M T s)), fun _ _ _ => ind_congr (by simp)⟩
  | unif n k ih => exact .avg fun i => ih i s
  | query m k ih =>
    by_cases e : m.job = job
    · simp only [around, ite_eq_left e]; exact IsEnv.act (fun v => ih v s) _
    · simp only [around, ite_eq_right e]; exact IsEnv.expect (fun _ => IsEnv.expect (fun _ => ih _ _) _) _

theorem update_twice (s : Job D.G → α) (j a b) : update (update s j a) j b = update s j b := by
  funext x; unfold update; split <;> rfl

theorem update_comm (s : Job D.G → α) {j j'} (e : j' ≠ j) (a b) : update (update s j a) j' b = update (update s j' b) j a := by
  funext x; unfold update; grind

variable (fresh : D.G.Party → StreamId D.G.n → Seed) (pk : D.G.Party → PK D.C.P) (σ : Streams D.G.n) {T' : Job D.G → Bool}
  (same : ∀ j, j ≠ job → T' j = T j) (was : T job = false)
include same was

theorem noColl_update (s x) : NoColl D M T' (update s job x) ↔ NoColl D M T s ∧
    (T' job = true → ∀ y, D.pairOf M (update s job x) job = some y → (D.frame .keyGen).collides y = false) := by
  have other (j) (e : j ≠ job) : D.pairOf M (update s job x) j = D.pairOf M s j := by simp only [Scenario.pairOf, update_other _ _ e]
  refine ⟨fun h => ⟨fun j y t p => ?_, fun t y => h job y t⟩, fun h j y t p => ?_⟩
  · have e : j ≠ job := fun e => by rw [e, was] at t; cases t
    exact h j y (same j e ▸ t) (other j e ▸ p)
  · by_cases e : j = job
    · subst e; exact h.2 t y p
    · exact h.1 j y (same j e ▸ t) (other j e ▸ p)

/-- An instance that draws no more coins. -/
theorem value_fixed (w : World D.G.n) (φ : Final D.G.n) (out : Option Output) (Q : List (Action D.G.n) → Prop)
    (step : ∀ h a, allJoined D.corrupted h = true → Q h → Q (h ++ [a]) ∧
      answer D M (T' job) job ⟨h ++ [a], fresh, pk, some σ⟩ out = .pure (w (h ++ [a]), out))
    (pay : ∀ s h, Q h → ((T' job = true → ∀ y, D.pairOf M (update s job (⟨h, fresh, pk, some σ⟩, out)) job = some y →
      (D.frame .keyGen).collides y = false) ↔ φ h = true))
    (X s h) (all : allJoined D.corrupted h = true) (q : Q h) :
    value D M T' (lose D M T') X (update s job (⟨h, fresh, pk, some σ⟩, out)) = around D M T job X s w φ h := by
  induction X generalizing s h with
  | pure => exact ind_congr (by rw [noColl_update D M T job same was, pay s h q, and_assoc])
  | unif n k ih => exact avg_congr fun i => ih i s h all q
  | query m k ih =>
    by_cases e : m.job = job
    · have ⟨q, a⟩ := step h m.action all q
      simp only [value, around, e, ite_true, update_same, record_full D _ m ⟨h, fresh, pk, some σ⟩ all, expect_pure, a, update_twice]
      exact ih _ _ _ (allJoined_append _ all) q
    · simp only [value, around, ite_eq_right e, update_other _ _ e, same _ e, update_comm _ _ e, ih _ _ h all q]

abbrev env : Setting D.G.n := ⟨D.corrupted, fresh, fun _ => ctrStream D.counter⟩
abbrev prog : Program := D.program job (pk D.lead)
abbrev sim : Simulator D.G.n := M job (pk D.lead) (env D fresh) σ
abbrev outAt (coins : BitVec (prog D job pk).coins) (h : List (Action D.G.n)) : Option Output :=
  boxOutput D.corrupted (D.roles job) (prog D job pk) coins (sim D M job fresh pk σ) h
abbrev world (coins : BitVec (prog D job pk).coins) : World D.G.n :=
  ideal D.corrupted (D.roles job) (prog D job pk) coins (sim D M job fresh pk σ)
abbrev fine (coins : BitVec (prog D job pk).coins) : Final D.G.n :=
  clean (D.frame job) D.corrupted (prog D job pk) coins (sim D M job fresh pk σ)

omit same was in
theorem world_eq {coins h out} (e : outAt D M job fresh pk σ coins h = out) :
    idealView D M job ⟨h, fresh, pk, some σ⟩ out = world D M job fresh pk σ coins h := by
  subst e; exact (ideal_eq ..).symm

omit same was in
theorem pay_eq {coins h out} (e : outAt D M job fresh pk σ coins h = out) (s) :
    (∀ y, D.pairOf M (update s job (⟨h, fresh, pk, some σ⟩, out)) job = some y → (D.frame .keyGen).collides y = false) ↔
      fine D M job fresh pk σ coins h = true := by
  subst e
  simp only [Scenario.pairOf, update_same, Scenario.simulatorOf, Option.map_some, Option.some.injEq, forall_eq', clean, Bool.not_eq_true']
  rfl

variable (here : T' job = true)
include here

theorem value_ran {coins o} (X s h) (all : allJoined D.corrupted h = true) (q : outAt D M job fresh pk σ coins h = some o) :
    value D M T' (lose D M T') X (update s job (⟨h, fresh, pk, some σ⟩, some o)) =
      around D M T job X s (world D M job fresh pk σ coins) (fine D M job fresh pk σ coins) h := by
  refine value_fixed D M T job fresh pk σ same was _ _ _ (fun h => outAt D M job fresh pk σ coins h = some o) (fun h a all q => ?_)
    (fun s h q => by rw [← pay_eq D M job fresh pk σ q s]; simp only [here, true_imp_iff]) X s h all q
  have : outAt D M job fresh pk σ coins (h ++ [a]) = some o := by
    unfold outAt at q ⊢; rw [boxOutput_snoc (allJoined_append _ all), q]; rfl
  exact ⟨this, by rw [here, ← world_eq D M job fresh pk σ this]; rfl⟩

/-- Until the box has run, its coins may as well have been drawn. -/
def Deferred (T' : Job D.G → Bool) (X : Prog (Boxes D.G) Bool) : Prop :=
  ∀ s h, allJoined D.corrupted h = true → (∀ coins, outAt D M job fresh pk σ coins h = none) →
    value D M T' (lose D M T') X (update s job (⟨h, fresh, pk, some σ⟩, none)) =
      avg fun coins => around D M T job X s (world D M job fresh pk σ coins) (fine D M job fresh pk σ coins) h

theorem answer_waiting {k : View D.G.n Output → Prog (Boxes D.G) Bool} (ih : ∀ v, Deferred D M T job fresh pk σ T' (k v)) (s) {h a}
    (all : allJoined D.corrupted (h ++ [a]) = true) (q : ∀ coins, outAt D M job fresh pk σ coins h = none) :
    (answer D M true job ⟨h ++ [a], fresh, pk, some σ⟩ none).expect
        (fun r => value D M T' (lose D M T') (k r.1) (update s job (⟨h ++ [a], fresh, pk, some σ⟩, r.2))) =
      avg fun coins => around D M T job (k (world D M job fresh pk σ coins (h ++ [a]))) s (world D M job fresh pk σ coins)
        (fine D M job fresh pk σ coins) (h ++ [a]) := by
  have next (coins) : outAt D M job fresh pk σ coins (h ++ [a]) = _ := boxOutput_snoc all
  have sm : D.simulatorOf M job ⟨h ++ [a], fresh, pk, some σ⟩ = some (sim D M job fresh pk σ) := rfl
  unfold outAt at q
  simp only [q, Option.none_or, Scenario.corrupted, decide_eq_true_eq] at next
  simp only [answer, ite_true, box, sm, Option.bind_some, expect_bind, expect_pure]
  generalize (sim D M job fresh pk σ).supply _ = x at next
  cases x with
  | none =>
    refine (ih _ s _ all next).trans (avg_congr fun coins => ?_)
    rw [← world_eq D M job fresh pk σ (next coins)]; rfl
  | some x =>
    simp only [Option.elim, Scenario.runProgram, expect_bind, expect_pure, expect_bits]
    refine avg_congr fun coins => ?_
    rw [← world_eq D M job fresh pk σ (next coins)]
    exact value_ran D M T job fresh pk σ same was here _ s _ all (next coins)

theorem deferred (X) : Deferred D M T job fresh pk σ T' X := by
  induction X with intro s h all q
  | pure =>
    simp only [value, around, lose, noColl_update D M T job same was, here, true_imp_iff]
    rw [← avg_const (α := BitVec (prog D job pk).coins) (ind _)]
    exact avg_congr fun coins => ind_congr (by rw [pay_eq D M job fresh pk σ (q coins), and_assoc])
  | unif n k ih => simp only [value, around, ih _ s h all q]; exact avg_comm _
  | query m k ih =>
    by_cases e : m.job = job
    · simp only [value, around, e, ite_true, update_same, record_full D _ m ⟨h, fresh, pk, some σ⟩ all, expect_pure, update_twice, here]
      exact answer_waiting D M T job fresh pk σ same was here ih s (allJoined_append _ all) q
    · simp only [value, around, ite_eq_right e, update_other _ _ e, same _ e, update_comm _ _ e, ih _ _ h all q, expect_avg_comm]

theorem swap {ε} (nd : D.ids.Nodup) (few : D.corrupted.size ≤ D.d) (R : D.Realised M ε) {h a} (last : Last D.corrupted h a)
    (good : ¬ Bad D job ⟨h, fresh, pk, none⟩) (k : View D.G.n Output → Prog (Boxes D.G) Bool) (s) :
    ((draw D true job).expect fun σ => (answer D M true job ⟨h ++ [a], fresh, pk, some σ⟩ none).expect
      fun r => value D M T' (lose D M T') (k r.1) (update s job (⟨h ++ [a], fresh, pk, some σ⟩, r.2))) ≤
    ((draw D false job).expect fun σ => (answer D M false job ⟨h ++ [a], fresh, pk, some σ⟩ none).expect
      fun r => value D M T (lose D M T) (k r.1) (update s job (⟨h ++ [a], fresh, pk, some σ⟩, r.2))) + ε := by
  have view (σ h) : answer D M false job ⟨h, fresh, pk, some σ⟩ none =
      .pure ((env D fresh).real (D.protocol job (pk D.lead)) D.ids σ h, none) := by
    rw [← real_congr (env D fresh) (π := fun i => D.protocol job (pk i) i) fun i hi =>
      congrArg (D.protocol job · i) (Classical.not_not.1 fun n => good (.inr ⟨i, by simpa [Scenario.corrupted] using hi, n⟩) :
        pk i = pk D.lead)]
    rfl
  have real (σ X) := value_fixed D M T job fresh pk σ (T' := T) (fun _ _ => rfl) was
    ((env D fresh).real (D.protocol job (pk D.lead)) D.ids σ) (fun _ => true) none (fun _ => True)
    (fun h a _ _ => ⟨trivial, by rw [was, view]⟩) (fun _ _ _ => by simp [was]) X s _ last.2 trivial
  have ideal (σ) := answer_waiting D M T job fresh pk σ same was here (k := k)
    (fun _ => deferred D M T job fresh pk σ same was here _) s last.2 fun _ => boxOutput_none last.1
  simp only [ideal, view, expect_pure, real]
  let g (σ : Streams D.G.n) : Rat :=
    let w := (env D fresh).real (D.protocol job (pk D.lead)) D.ids σ
    around D M T job (k (w (h ++ [a]))) s w (fun _ => true) (h ++ [a])
  have clipped (σ) : g (clip D.corrupted σ) = g σ := by
    have := real_clip (env D fresh) (D.protocol job (pk D.lead)) D.ids σ
    simp only [g]; rw [this]
  have law := streams_law D nd job g
  simp only [clipped] at law
  have := (IsEnv.act (fun v => around_env D M T job (k v) s) a).close (R job (pk D.lead) (Classical.not_not.1 (good ∘ .inl)))
    (env D fresh) few h
  simp only [draw, ite_true, Scenario.simulatorCoins, expect_bind, expect_bits, expect_pure, Bool.false_eq_true, ite_false]
  exact Rat.le_trans this (Rat.add_le_add_right.2 (Std.le_of_eq law.symm))

end

/-! ## Replacing all of them -/

theorem answer_early (b job) {I : Instance D.G} (e : I.streams = none) : answer D M b job I none = .pure (D.setUpView job I, none) := by
  cases b <;> simp [answer, box, realView, idealView, Scenario.simulatorOf, e]

theorem replace_all {ε N} (hD : D.Standard) (few' : D.corrupted.size ≤ D.d) (ε0 : 0 ≤ ε) (R : D.Realised M ε) (X : Prog (Boxes D.G) Bool)
    {s : Scenario.Boxed D.G} {L full} (inv : Inv D N (fun j => (s j).1) L full) (few : Few (Starts D) N X L)
    (early : ∀ j, j ∉ full → (s j).1.streams = none ∧ (s j).2 = none) :
    value D M (fun _ => true) (loseAll D M) X s ≤ value D M (· ∈ full) (lose D M (· ∈ full)) X s + ((N - full.length : Nat) : Rat) * ε := by
  have more {a b : Rat} (n : Nat) (h : a ≤ b) : a ≤ b + n * ε :=
    (by grind : ∀ a b c : Rat, a ≤ b → 0 ≤ c → a ≤ b + c) _ _ _ h (Rat.mul_nonneg Rat.natCast_nonneg ε0)
  induction X generalizing s L full with
  | pure => exact more _ (ind_mono fun x => ⟨by simpa using (not_or.1 x.1).1, fun j y _ => x.2 j y rfl⟩)
  | unif n k ih => exact avg_le_add fun i => ih i inv (few i) early
  | query m k ih =>
    obtain ⟨L', sub, len, st, few⟩ := few
    obtain ⟨p, all, -, e⟩ := record_eq D (S := Sig.empty) m (s m.job).1
    have step (J o) (e : J.history = (s m.job).1.history ++ [m.action]) : Inv D N (fun j => (update s m.job (J, o) j).1) L' _ :=
      fst_update D s m.job J o ▸ InvOf.step hD inv sub len st J e
    simp only [value]
    rw [e, e]
    split <;> rename_i last <;> simp only [last, ite_true, ite_false] at step
    · have new : m.job ∉ full := by simp [← inv.all, last.1]
      simp only [expect_bind, expect_pure, (early _ new).2, new, decide_false]
      refine expect_le_add_on all ?_
      rintro ⟨h, fresh, pk, _⟩ ⟨rfl, -⟩
      dsimp only
      by_cases bad : Bad D m.job ⟨(s m.job).1.history, fresh, pk, none⟩
      · have this (σ X o) := value_clash D M (fun _ => true) X m.job
          (update s m.job (⟨(s m.job).1.history ++ [m.action], fresh, pk, some σ⟩, o)) (by rw [update_same]; exact ⟨last.2, rfl, bad⟩)
        simp only [this, expect_const]
        exact more _ (expect_nonneg _ fun _ => expect_nonneg _ fun _ => value_nonneg ..)
      have sw := swap D M (· ∈ full) m.job fresh pk (T' := (· ∈ m.job :: full)) (fun j n => by simp [n]) (decide_eq_false new) (by simp)
        hD.2.2.2.2.2.2 few' R last bad k s
      have room := (step ⟨_, fresh, pk, none⟩ none rfl).le
      rw [show N - full.length = N - (m.job :: full).length + 1 by simp only [List.length_cons] at room ⊢; omega,
        Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
      refine (by grind : ∀ a b c d e : Rat, b ≤ c + e → a ≤ b + d → a ≤ c + (d + e)) _ _ _ _ _ sw ?_
      refine expect_le_add fun σ => expect_le_add fun r => ih _ (step _ _ rfl) (few _) fun j n => ?_
      rw [update_other _ _ (List.ne_of_not_mem_cons n)]; exact early j (List.not_mem_of_not_mem_cons n)
    refine expect_le_add_on all fun J hJ => ?_
    by_cases old : m.job ∈ full
    · rw [decide_eq_true old]
      refine expect_le_add fun r => ih _ (step _ _ hJ.1) (few _) fun j n => ?_
      rw [update_other _ _ fun e : j = m.job => n (e ▸ old)]; exact early j n
    · have z := hJ.2.trans (early _ old).1
      simp only [(early _ old).2, answer_early D M _ _ z, expect_pure]
      refine ih _ (step _ _ hJ.1) (few _) fun j n => ?_
      unfold update; split
      · exact ⟨z, rfl⟩
      · exact early j n

end Faest.Shamir.E2E.Hybrid
