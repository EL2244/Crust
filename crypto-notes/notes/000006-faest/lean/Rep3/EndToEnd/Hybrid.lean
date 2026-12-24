import Rep3.EndToEnd.HybridCount
/-! Each instance is replaced by the box and its simulator at the moment when the last honest party joins it. -/
namespace Faest.Rep3.E2E.Hybrid
open Prog hiding pure bind
variable {α : Type}

/-! ## One instance -/

noncomputable def play (Z : Env) (w : World) (h : List Action) : Rat :=
  (Z.simulate (S := Acts) (S' := Sig.empty) (fun a h => .pure (w (h ++ [a]), h ++ [a])) h).expect fun r => ind (r.1 = true)

/-- `f w h` is the chance that some environment accepts, if it goes on from the history `h`. -/
def IsEnv (f : World → List Action → Rat) : Prop := ∃ Z, ∀ w h, play Z w h = f w h

theorem IsEnv.avg {n} {f : Fin (n + 1) → World → List Action → Rat} (e : ∀ i, IsEnv (f i)) : IsEnv fun w h => avg (f · w h) := by
  obtain ⟨Z, e⟩ := Classical.axiomOfChoice e
  exact ⟨.unif n Z, fun w h => (expect_unif ..).trans (avg_congr fun i => e i w h)⟩

theorem IsEnv.expect {f : α → World → List Action → Rat} (e : ∀ a, IsEnv (f a)) (p : Prog Sig.empty α) :
    IsEnv fun w h => p.expect (f · w h) := by
  induction p with
  | pure a => exact e a
  | unif n k ih => simp only [expect_unif]; exact .avg ih
  | query q => nomatch q

theorem IsEnv.act {f : View Result → World → List Action → Rat} (e : ∀ v, IsEnv (f v)) (a) :
    IsEnv fun w h => f (w (h ++ [a])) w (h ++ [a]) := by
  obtain ⟨Z, e⟩ := Classical.axiomOfChoice e
  exact ⟨.query a Z, fun w h => e _ w _⟩

theorem IsEnv.replay {f} (e : IsEnv f) (l) : IsEnv fun w h => f w (h ++ l) := by
  induction l with
  | nil => simpa using e
  | cons a l ih => simpa using IsEnv.act (fun _ => ih) a

theorem IsEnv.close {f π P sim B ε} (e : IsEnv f) (R : Realises π P sim B ε) (E : Setting) (h) :
    Faest.avg (fun σ : BitVec B => f (E.real π σ.getLsbD) h) ≤
      Faest.avg (fun σ : BitVec B => Faest.avg fun coins => f (ideal E.corrupt P coins (sim E σ.getLsbD)) h) + ε := by
  obtain ⟨Z, e⟩ := e.replay h
  have e (w) := e w []
  simp only [play, List.nil_append] at e
  simpa only [realProb, idealProb, interact, prob_eq, bind_eq, expect_bind, expect_bits, expect_pure, e] using (R.close E Z).1

theorem boxOutput_none {c P coins S h} (e : allJoined c h = false) : boxOutput c P coins S h = none :=
  List.findSome?_eq_none_iff.2 fun n _ => ite_eq_right fun x => by simpa [e] using allJoined_append (h.drop n) x

theorem findSome_congr {β} {f g : α → Option β} {l : List α} (e : ∀ a ∈ l, f a = g a) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih => have ⟨x, y⟩ := List.forall_mem_cons.1 e; simp only [List.findSome?_cons, x, ih y]

theorem boxOutput_snoc {c P coins S h a} (e : allJoined c (h ++ [a]) = true) : boxOutput c P coins S (h ++ [a]) =
    (boxOutput c P coins S h).or ((S.supply ((h ++ [a]).map Action.hide)).map fun x =>
      P.run (fun i => ofBits _ (if c = some i then x else ((joined (h ++ [a]) i).getD ([], [])).2)) coins) := by
  rw [boxOutput, List.range_succ, List.findSome?_append, List.findSome?_singleton, List.take_length, ite_eq_left e, List.length_append]
  congr 1
  exact findSome_congr fun n hn => by rw [List.take_append_of_le_length (Nat.le_of_lt_succ (List.mem_range.1 hn))]

theorem ideal_eq (c P coins) (S : Simulator) (h) : ideal c P coins S h =
    Scenario.released (S.view (h.map Action.hide) ((boxOutput c P coins S h).map (·.leak c)))
      fun i => (boxOutput c P coins S h).map (·.to i) := by
  simp only [ideal, Scenario.released]
  congr 1; funext i
  generalize View.status _ i = x
  cases x <;> cases boxOutput c P coins S h <;> rfl

theorem real_congr (E : Setting) {π π' : Protocol} (e : ∀ i, E.corrupt ≠ some i → π i = π' i) (σ) : E.real π σ = E.real π' σ := by
  funext h
  unfold Setting.real netAfter
  congr 2; funext N a
  cases a with
  | join i x y =>
    by_cases c : E.corrupt = some i
    · simp [Net.join, c]
    · simp only [Protocol.start, e i c]
  | _ => rfl

/-! ## Worlds in which some instances are ideal -/
variable (D : Scenario) (M : Simulation D.C)

def realView (job : Job) (I : Instance D.C) : View Result :=
  I.stream.elim (D.setUpView I) fun σ => (D.setting I).real (fun i => D.protocol job (I.pk i) i) σ I.history

def idealView (job : Job) (I : Instance D.C) (out : Option Output) : View Result :=
  (D.simulatorOf M job I).elim (D.setUpView I) fun sim =>
    Scenario.released (sim.view (I.history.map Action.hide) (out.map (·.leak D.corrupt))) fun i => out.map (·.to i)

def box (job : Job) (I : Instance D.C) : Option Output → Prog Sig.empty (Option Output)
  | some o => .pure (some o)
  | none => ((D.simulatorOf M job I).bind (·.supply (I.history.map Action.hide))).elim (.pure none) fun x =>
    (D.runProgram job (I.pk (D.setting I).hidden) fun i => if D.corrupt = some i then x else ((joined I.history i).getD ([], [])).2).bind
      fun o => .pure (some o)

def answer (isIdeal : Bool) (job : Job) (I : Instance D.C) (out : Option Output) : Prog Sig.empty (View Result × Option Output) :=
  if isIdeal then (box D M job I out).bind fun out => .pure (idealView D M job I out, out) else .pure (realView D job I, out)

/-- The expected payoff if the instances in `T` are ideal. -/
noncomputable def value (T : Job → Bool) (F : Bool → Boxed D.C → Rat) : Prog (Boxes D.C) Bool → Boxed D.C → Rat
  | .pure b, s => F b s
  | .unif _ k, s => avg fun i => value T F (k i) s
  | .query m k, s => (D.record M bits m (s m.job).1).expect fun I => (answer D M (T m.job) m.job I (s m.job).2).expect fun r =>
    value T F (k r.1) (update s m.job (I, r.2))

noncomputable def win (b : Bool) (_ : Boxed D.C) : Rat := ind (b = true)
noncomputable def winOrClash (b : Bool) (s : Boxed D.C) : Rat := ind (b = true ∨ D.Clash s)

theorem value_ideal (F X s) : (X.simulate (D.idealBoxes M D.runProgram) s).expect (fun r => F r.1 r.2) = value D M (fun _ => true) F X s := by
  induction X generalizing s with
  | pure => rfl
  | unif n k ih => simp only [simulate_unif, expect_unif, ih, value]
  | query m k ih =>
    simp only [simulate_query, Scenario.idealBoxes, expect_bind, expect_pure, ih, value, answer, ite_true]
    congr 1; funext I; congr 1
    cases (s m.job).2 with
    | some => rfl
    | none => simp only [box]; cases (D.simulatorOf M m.job I).bind _ <;> rfl

theorem record_lift (m I) : (D.record M (ask (S := Streams)) m I).lift (S := Streams) (S' := Sig.empty) bits = D.record M bits m I := by
  obtain ⟨job, a, pk⟩ := m
  cases a <;> simp only [Scenario.record, apply_ite (lift _), bind_eq, pure_eq, lift_bind, lift_pure, lift_bits]
  rfl

theorem fst_update {β} (s : Job → α × β) (job a b) : (fun j => (update s job (a, b) j).1) = update (fun j => (s j).1) job a := by
  funext j; unfold update; split <;> rfl

theorem value_real (X) (s : Boxed D.C) :
    ((X.simulate (D.givenStreams M) fun j => (s j).1).lift (S := Streams) bits).expect (fun r => ind (r.1 = true)) =
      value D M (fun _ => false) (win D) X s := by
  induction X generalizing s with
  | pure => rfl
  | unif n k ih => simp only [simulate_unif, lift_unif, expect_unif, ih, value]
  | query m k ih =>
    simp only [value, ← ih, fst_update, simulate_query]
    rw [Scenario.givenStreams]
    simp only [bind_eq, lift_bind, expect_bind, record_lift]
    rfl

theorem value_le_one (T X s) : value D M T (win D) X s ≤ 1 := by
  induction X generalizing s with
  | pure => exact ind_le_one _
  | unif n k ih => exact Rat.le_trans (avg_mono fun i => ih i s) (by rw [avg_const]; exact Rat.le_refl)
  | query m k ih => exact expect_le _ fun _ => expect_le _ fun _ => ih _ _

theorem record_full (m : Move D.C) (I : Instance D.C) (e : allJoined D.corrupt I.history = true) :
    D.record M (S := Sig.empty) bits m I = .pure { I with history := I.history ++ [m.action] } :=
  record_old D M _ m I fun i _ _ _ => allJoined_iff.1 e i

def Bad (job : Job) (I : Instance D.C) : Prop := ¬ job.Proper ∨ ∃ i, D.corrupt ≠ some i ∧ I.pk i ≠ I.pk (D.setting I).hidden

theorem value_clash (T X job) (s : Boxed D.C)
    (h : allJoined D.corrupt (s job).1.history = true ∧ (s job).1.stream.isSome = true ∧ Bad D job (s job).1) :
    value D M T (winOrClash D) X s = 1 := by
  induction X generalizing s with
  | pure => exact ind_true (.inr ⟨job, h.2⟩)
  | unif n k ih => simp only [value, ih _ s h, avg_const]
  | query m k ih =>
    by_cases e : job = m.job
    · subst e
      have this (v o) := ih v (update s m.job ({ (s m.job).1 with history := (s m.job).1.history ++ [m.action] }, o))
        (by rw [update_same]; exact ⟨allJoined_append _ h.1, h.2⟩)
      simp only [value, record_full D M m _ h.1, expect_pure, this, expect_const]
    · have this (v x) := ih v (update s m.job x) (by rwa [update_other _ _ e])
      simp only [value, this, expect_const]

/-! ## Replacing one instance -/
section
variable (T : Job → Bool) (job : Job)

/-- The caller and the other instances, as an environment for `job`. -/
noncomputable def around : Prog (Boxes D.C) Bool → Boxed D.C → World → List Action → Rat
  | .pure b, _, _, _ => ind (b = true)
  | .unif _ k, s, w, h => avg fun i => around (k i) s w h
  | .query m k, s, w, h => if m.job = job then around (k (w (h ++ [m.action]))) s w (h ++ [m.action]) else
    (D.record M bits m (s m.job).1).expect fun I => (answer D M (T m.job) m.job I (s m.job).2).expect fun r =>
      around (k r.1) (update s m.job (I, r.2)) w h

theorem around_env (X s) : IsEnv fun w h => around D M T job X s w h := by
  induction X generalizing s with
  | pure b => exact ⟨.pure b, fun _ _ => rfl⟩
  | unif n k ih => exact .avg fun i => ih i s
  | query m k ih =>
    by_cases e : m.job = job
    · simp only [around, ite_eq_left e]; exact IsEnv.act (fun v => ih v s) _
    · simp only [around, ite_eq_right e]; exact IsEnv.expect (fun _ => IsEnv.expect (fun _ => ih _ _) _) _

theorem update_twice (s : Job → α) (j a b) : update (update s j a) j b = update s j b := by
  funext x; unfold update; split <;> rfl

theorem update_comm (s : Job → α) {j j'} (e : j' ≠ j) (a b) : update (update s j a) j' b = update (update s j' b) j a := by
  funext x; unfold update; grind

variable (fresh : Party → Seed × Seed) (pk : Party → PK D.C.P) (σ : Stream) {T' : Job → Bool} (same : ∀ j, j ≠ job → T' j = T j)
include same

/-- An instance that draws no more coins. -/
theorem value_fixed (w : World) (out : Option Output) (Q : List Action → Prop)
    (step : ∀ h a, allJoined D.corrupt h = true → Q h → Q (h ++ [a]) ∧
      answer D M (T' job) job ⟨h ++ [a], fresh, pk, some σ⟩ out = .pure (w (h ++ [a]), out))
    (X s h) (all : allJoined D.corrupt h = true) (q : Q h) :
    value D M T' (win D) X (update s job (⟨h, fresh, pk, some σ⟩, out)) = around D M T job X s w h := by
  induction X generalizing s h with
  | pure => rfl
  | unif n k ih => exact avg_congr fun i => ih i s h all q
  | query m k ih =>
    by_cases e : m.job = job
    · have ⟨q, a⟩ := step h m.action all q
      simp only [value, around, e, ite_true, update_same, record_full D M m ⟨h, fresh, pk, some σ⟩ all, expect_pure, a, update_twice]
      exact ih _ _ _ (allJoined_append _ all) q
    · simp only [value, around, ite_eq_right e, update_other _ _ e, same _ e, update_comm _ e, ih _ _ h all q]

abbrev env : Setting := ⟨D.corrupt, fresh, fun _ => ctrStream D.counter⟩
abbrev prog : Program := D.program job (pk (env D fresh).hidden)
abbrev sim : Simulator := M.simulator job (pk (env D fresh).hidden) (env D fresh) σ
abbrev outAt (coins : BitVec (prog D job fresh pk).coins) (h : List Action) : Option Output :=
  boxOutput D.corrupt (prog D job fresh pk) coins (sim D M job fresh pk σ) h
abbrev world (coins : BitVec (prog D job fresh pk).coins) : World := ideal D.corrupt (prog D job fresh pk) coins (sim D M job fresh pk σ)

omit same in
theorem world_eq {coins h out} (e : outAt D M job fresh pk σ coins h = out) :
    idealView D M job ⟨h, fresh, pk, some σ⟩ out = world D M job fresh pk σ coins h := by
  subst e; exact (ideal_eq ..).symm

variable (here : T' job = true)
include here

theorem value_ran {coins o} (X s h) (all : allJoined D.corrupt h = true) (q : outAt D M job fresh pk σ coins h = some o) :
    value D M T' (win D) X (update s job (⟨h, fresh, pk, some σ⟩, some o)) = around D M T job X s (world D M job fresh pk σ coins) h := by
  refine value_fixed D M T job fresh pk σ same _ _ (fun h => outAt D M job fresh pk σ coins h = some o) (fun h a all q => ?_) X s h all q
  have : outAt D M job fresh pk σ coins (h ++ [a]) = some o := by
    unfold outAt at q ⊢; rw [boxOutput_snoc (allJoined_append _ all), q]; rfl
  exact ⟨this, by rw [here, ← world_eq D M job fresh pk σ this]; rfl⟩

/-- Until the box has run, its coins may as well have been drawn. -/
def Deferred (T' : Job → Bool) (X : Prog (Boxes D.C) Bool) : Prop :=
  ∀ s h, allJoined D.corrupt h = true → (∀ coins, outAt D M job fresh pk σ coins h = none) →
    value D M T' (win D) X (update s job (⟨h, fresh, pk, some σ⟩, none)) =
      avg fun coins => around D M T job X s (world D M job fresh pk σ coins) h

theorem answer_waiting {k : View Result → Prog (Boxes D.C) Bool} (ih : ∀ v, Deferred D M T job fresh pk σ T' (k v)) (s) {h a}
    (all : allJoined D.corrupt (h ++ [a]) = true) (q : ∀ coins, outAt D M job fresh pk σ coins h = none) :
    (answer D M true job ⟨h ++ [a], fresh, pk, some σ⟩ none).expect
        (fun r => value D M T' (win D) (k r.1) (update s job (⟨h ++ [a], fresh, pk, some σ⟩, r.2))) =
      avg fun coins => around D M T job (k (world D M job fresh pk σ coins (h ++ [a]))) s (world D M job fresh pk σ coins) (h ++ [a]) := by
  have next (coins) : outAt D M job fresh pk σ coins (h ++ [a]) = _ := boxOutput_snoc all
  have sm : D.simulatorOf M job ⟨h ++ [a], fresh, pk, some σ⟩ = some (sim D M job fresh pk σ) := rfl
  unfold outAt at q
  simp only [q, Option.none_or] at next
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
    exact value_ran D M T job fresh pk σ same here _ s _ all (next coins)

theorem deferred (X) : Deferred D M T job fresh pk σ T' X := by
  induction X with intro s h all q
  | pure => simp only [value, around, avg_const, win]
  | unif n k ih => simp only [value, around, ih _ s h all q]; exact avg_comm _
  | query m k ih =>
    by_cases e : m.job = job
    · simp only [value, around, e, ite_true, update_same, record_full D M m ⟨h, fresh, pk, some σ⟩ all, expect_pure, update_twice, here]
      exact answer_waiting D M T job fresh pk σ same here ih s (allJoined_append _ all) q
    · simp only [value, around, ite_eq_right e, update_other _ _ e, same _ e, update_comm _ e, ih _ _ h all q, expect_avg_comm]

theorem swap {ε} (R : D.Realised M ε) (was : T job = false) {h a} (last : Last D.corrupt h a) (good : ¬ Bad D job ⟨h, fresh, pk, none⟩)
    (k : View Result → Prog (Boxes D.C) Bool) (s) :
    (avg fun σ : BitVec (M.length job) => (answer D M false job ⟨h ++ [a], fresh, pk, some σ.getLsbD⟩ none).expect
      fun r => value D M T (win D) (k r.1) (update s job (⟨h ++ [a], fresh, pk, some σ.getLsbD⟩, r.2))) ≤
    (avg fun σ : BitVec (M.length job) => (answer D M true job ⟨h ++ [a], fresh, pk, some σ.getLsbD⟩ none).expect
      fun r => value D M T' (win D) (k r.1) (update s job (⟨h ++ [a], fresh, pk, some σ.getLsbD⟩, r.2))) + ε := by
  have view (σ h) : answer D M false job ⟨h, fresh, pk, some σ⟩ none =
      .pure ((env D fresh).real (D.protocol job (pk (env D fresh).hidden)) σ h, none) := by
    rw [← real_congr (env D fresh) (π := fun i => D.protocol job (pk i) i) fun i hi =>
      congrArg (D.protocol job · i) (Classical.not_not.1 fun n => good (.inr ⟨i, hi, n⟩) : pk i = pk (env D fresh).hidden)]
    rfl
  have real (σ X) := value_fixed D M T job fresh pk σ (T' := T) (fun _ _ => rfl)
    ((env D fresh).real (D.protocol job (pk (env D fresh).hidden)) σ) none (fun _ => True)
    (fun h a _ _ => ⟨trivial, by rw [was, view]⟩) X s _ last.2 trivial
  have ideal (σ) := answer_waiting D M T job fresh pk σ same here (k := k) (fun _ => deferred D M T job fresh pk σ same here _) s last.2
    fun _ => boxOutput_none last.1
  simp only [ideal, view, expect_pure, real]
  exact (IsEnv.act (fun v => around_env D M T job (k v) s) a).close (R job _ (Classical.not_not.1 (good ∘ .inl))) (env D fresh) h

end

/-! ## Replacing all of them -/

theorem avg_le_add [Enum α] [Nonempty α] {f g : α → Rat} {c} (h : ∀ a, f a ≤ g a + c) : avg f ≤ avg g + c := by
  simpa only [avg_add, avg_const] using avg_mono h

theorem expect_le_add_on {P : α → Prop} {p : Prog Sig.empty α} (all : All P p) {f g : α → Rat} {c} (h : ∀ a, P a → f a ≤ g a + c) :
    p.expect f ≤ p.expect g + c := by
  simpa only [expect_add, expect_const] using expect_mono_on all h

theorem expect_le_add {p : Prog Sig.empty α} {f g : α → Rat} {c} (h : ∀ a, f a ≤ g a + c) : p.expect f ≤ p.expect g + c :=
  expect_le_add_on (all_of_forall h p) fun _ => id

theorem answer_early (b job) {I : Instance D.C} (e : I.stream = none) : answer D M b job I none = .pure (D.setUpView I, none) := by
  cases b <;> simp [answer, box, realView, idealView, Scenario.simulatorOf, e]

theorem replace_all {ε N} (ε0 : 0 ≤ ε) (R : D.Realised M ε) (X : Prog (Boxes D.C) Bool) {s : Boxed D.C} {L full}
    (inv : Inv D N (fun j => (s j).1) L full) (few : Few (Starts D) N X L)
    (early : ∀ j, j ∉ full → (s j).1.stream = none ∧ (s j).2 = none) :
    value D M (· ∈ full) (win D) X s ≤ value D M (fun _ => true) (winOrClash D) X s + ((N - full.length : Nat) : Rat) * ε := by
  have more {a b : Rat} (n : Nat) (h : a ≤ b) : a ≤ b + n * ε :=
    (by grind : ∀ a b c : Rat, a ≤ b → 0 ≤ c → a ≤ b + c) _ _ _ h (Rat.mul_nonneg Rat.natCast_nonneg ε0)
  induction X generalizing s L full with
  | pure => exact more _ (ind_mono .inl)
  | unif n k ih => exact avg_le_add fun i => ih i inv (few i) early
  | query m k ih =>
    obtain ⟨L', sub, len, st, few⟩ := few
    obtain ⟨p, all, -, e⟩ := record_eq D M (S := Sig.empty) bits m (s m.job).1
    have step (J o) (e : J.history = (s m.job).1.history ++ [m.action]) : Inv D N (fun j => (update s m.job (J, o) j).1) L' _ :=
      fst_update s m.job J o ▸ inv.step sub len st J e
    simp only [value]
    rw [e]
    split <;> rename_i last <;> simp only [last, ite_true, ite_false] at step
    · have new : m.job ∉ full := by simp [← inv.all, last.1]
      simp only [expect_bind, expect_bits, expect_pure, (early _ new).2, new, decide_false]
      refine expect_le_add_on all ?_
      rintro ⟨h, fresh, pk, _⟩ ⟨rfl, -⟩
      dsimp only
      by_cases bad : Bad D m.job ⟨(s m.job).1.history, fresh, pk, none⟩
      · refine more _ (avg_mono fun σ => ?_)
        have this (X o) := value_clash D M (fun _ => true) X m.job
          (update s m.job (⟨(s m.job).1.history ++ [m.action], fresh, pk, some σ.getLsbD⟩, o)) (by rw [update_same]; exact ⟨last.2, rfl, bad⟩)
        simp only [this, expect_const]
        exact expect_le _ fun _ => value_le_one ..
      refine Rat.le_trans (swap D M (· ∈ full) m.job fresh pk (T' := (· ∈ m.job :: full)) (fun j n => by simp [n]) (by simp) R
        (decide_eq_false new) last bad k s) ?_
      have room := (step ⟨_, fresh, pk, none⟩ none rfl).le
      rw [show N - full.length = N - (m.job :: full).length + 1 by simp only [List.length_cons] at room ⊢; omega,
        Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul, ← Rat.add_assoc, Rat.add_le_add_right]
      refine avg_le_add fun σ => expect_le_add fun r => ih _ (step _ _ rfl) (few _) fun j n => ?_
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

end Hybrid
open Hybrid Prog

theorem hybridStep (D : Scenario) (M) : D.HybridStep M := fun ε ε0 R strong A => by
  have := replace_all D M ε0 R (D.experiment strong A) (s := fun _ => ({}, none)) (.start D.qp) (few_experiment D strong A)
    fun _ _ => ⟨rfl, rfl⟩
  simp only [List.not_mem_nil, decide_false, ← value_real, ← value_ideal] at this
  simp only [Scenario.distinguisher, prob_eq, lift_bind, lift_pure, expect_bind, expect_pure]
  exact this

end Faest.Rep3.E2E
