import Rep3.EndToEnd.Record
/-! One move in an instance, in the hybrid world and in the reduction. -/
namespace Faest.Rep3.E2E.Fixed
open Prog hiding pure bind
open Scenario
variable (D : Scenario) (M : Simulation D.C) (κ : KeyFn D.C) (o : Owner D.C) (kg : Output)

abbrev Coupled {α β} (R : α → β → Prop) := SimLe R (fun _ => False)

theorem Coupled.bind {α β α' β'} {R : α → β → Prop} {R' : α' → β' → Prop} {p q f g} (h : Coupled R p q)
    (k : ∀ a b, R a b → Coupled R' (f a) (g b)) : Coupled R' (p.bind f) (q.bind g) := SimLe.bind h k nofun

theorem coupled_same {α α' β'} {P : α → Prop} {R' : α' → β' → Prop} {p : Prog Sig.empty α} {f g} (h : All P p)
    (k : ∀ a, P a → Coupled R' (f a) (g a)) : Coupled R' (p.bind f) (p.bind g) := fun f₁ f₂ a b c d => by
  rw [expect_bind, expect_bind]; exact expect_mono_on h fun x hx => k x hx f₁ f₂ a b c d

def Joins : Job → Party → Bits → PK D.C.P → Prop
  | .keyGen, _, _, pk => D.dealt = false ∧ pk = ⟨0, 0⟩
  | .presign b nonce, i, x, pk => 1 ≤ b.size ∧ pk = o.pk ∧ x = D.honestInput κ o b nonce i

def Ran (t : Static.State (trio D.C)) : Job → Option Output → Prop
  | .keyGen, out => ∀ x, out = some x → x = kg
  | .presign b nonce, none => ∀ j, t.sessions.lookup (Session.sid ⟨b, nonce, j⟩ D.C) = none
  | .presign b nonce, some out => D.Stored κ o b nonce out.opened t

structure Rel (mem : Memory D.C) (box : Boxed D.C) (s : Simulated D.C) (t : Static.State (trio D.C)) : Prop where
  inst : ∀ job, s.instances job = hideI (box job).1
  leak : ∀ job, s.leak job = (box job).2.map (·.leak D.corrupt)
  checks : s.checks = t.checks.length
  started : s.memory.started = mem.started
  output : ∀ job i, s.memory.output job i = (mem.output job i).map fun r => (r.1, [])
  fromBox : ∀ job i r, mem.output job i = some r → (box job).2.map (·.to i) = some r
  good : ∀ job, Good D (Joins D κ o job) (box job).1
  ran : ∀ job, Ran D κ o kg t job (box job).2
  votes : t.votes = mem.votes
  signed : t.signed = mem.signed
  nodup : (t.sessions.map (·.1)).Nodup

def boxView (job : Job) (I : Instance D.C) (out : Option Output) : View Result :=
  (D.simulatorOf M job I).elim (D.setUpView I) fun sim =>
    released (sim.view (I.history.map Action.hide) (out.map (·.leak D.corrupt))) fun i => out.map (·.to i)

theorem views (job I out) :
    shown (boxView D M job I out) = shown (simView D M job (hideI I) (out.map (·.leak D.corrupt))) ∧
    (∀ i, outputs (simView D M job (hideI I) (out.map (·.leak D.corrupt))) i = (outputs (boxView D M job I out) i).map fun r => (r.1, [])) ∧
    ∀ i r, outputs (boxView D M job I out) i = some r → out.map (·.to i) = some r := by
  unfold boxView simView
  rw [show D.simulatorOf M job (hideI I) = D.simulatorOf M job I from rfl]
  cases D.simulatorOf M job I with
  | none => simp [setUpView_hide, setUpView_outputs]
  | some sim =>
    simp only [Option.elim, hideI]
    generalize sim.view _ _ = v
    simp only [shown, released, outputs]
    refine ⟨congrArg _ (funext fun i => ?_), fun i => ?_, fun i => ?_⟩ <;> cases v.status i <;> cases out <;>
      simp [Output.to, Output.leak]

variable {D κ o kg}

theorem Ran.after {b nonce v t t' job out} (h : Ran D κ o kg t job out) (a : D.AfterBatch κ o b nonce v t t')
    (ne : job ≠ .presign b nonce) : Ran D κ o kg t' job out := by
  cases job with
  | keyGen => exact h
  | presign b' n' =>
    have e (j) := a.others (Session.sid ⟨b', n', j⟩ D.C) fun _ e => ne (congrArg Session.job (Session.sid_inj e))
    cases out <;> simpa only [Ran, Stored, e] using h

theorem move_step (hb : D.BatchStep) {leak} (hl : D.dealt = false → leak = kg.leak D.corrupt) {mem box s t}
    (h : Rel D κ o kg mem box s t) (job a pk) (hm : ∀ i d x, a = Action.join i d x → Joins D κ o job i x pk) :
    Coupled (fun x y => x.1.1 = y.1.1 ∧ Rel D κ o kg x.1.2 x.2 y.1.2 y.2)
      (((D.move ⟨job, a, pk⟩ mem).lift (S := Needs D.C) (D.fixKeys κ)).simulate (D.idealBoxes M (D.runWith kg)) box)
      ((D.simulatedMove M o.pk leak ⟨job, a.hide, pk⟩ s).simulate (D.fixedOracles κ o) t) := by
  rw [show ((D.move ⟨job, a, pk⟩ mem).lift (S := Needs D.C) (D.fixKeys κ)).simulate (D.idealBoxes M (D.runWith kg)) box =
    (D.idealBoxes M (D.runWith kg) ⟨job, a, pk⟩ box).bind fun r =>
      .pure ((shown r.1, { mem with output := update mem.output job (outputs r.1) }), r.2) from rfl]
  simp only [simulatedMove_eq, simulate_bind, simulate_pure, h.inst, record_hide, bind_assoc', pure_bind']
  simp only [idealBoxes, bind_assoc', pure_bind']
  refine coupled_same (record_good D M (h.good job) _ hm) fun I hI => ?_
  refine Coupled.bind (R := fun out y => y.1.1 = out.map (·.leak D.corrupt) ∧ y.1.2 = y.2.checks.length ∧ y.2.votes = t.votes ∧
    y.2.signed = t.signed ∧ (y.2.sessions.map (·.1)).Nodup ∧ Ran D κ o kg y.2 job out ∧ ∀ j, j ≠ job → Ran D κ o kg y.2 j (box j).2) ?_ ?_
  · rw [show D.simulatorOf M job (hideI I) = D.simulatorOf M job I from rfl, h.leak]
    simp only [hideI]
    have hr := h.ran job
    generalize hx : (D.simulatorOf M job I).bind _ = x
    generalize (box job).2 = old at hr
    match old, x with
    | some _, _ | none, none => exact SimLe.pure ⟨rfl, h.checks, rfl, rfl, h.nodup, hr, fun j _ => h.ran j⟩
    | none, some x =>
      have hj (i) := hI.of_stream (stream_of_supply D M hx) (i := i)
      have hh := hj _ (hidden_honest D I)
      cases job with
      | keyGen =>
        exact SimLe.pure ⟨congrArg some (hl hh.1), h.checks, rfl, rfl, h.nodup, fun _ e => (Option.some.inj e).symm, fun j _ => h.ran j⟩
      | presign b nonce =>
        have e : (fun i => if D.corrupt = some i then x else ((joined I.history i).getD ([], [])).2) =
            fun i => if D.corrupt = some i then x else D.honestInput κ o b nonce i :=
          funext fun i => ite_congr rfl (fun _ => rfl) fun c => (hj i c).2.2
        simp only [Option.map_none, maybeRun, runWith, reduceCtorEq, ite_false, e, hh.2.1, simulate_bind, simulate_pure, h.checks]
        refine Coupled.bind (hb κ o b nonce x t hr) ?_
        rintro _ r ⟨rfl, af⟩
        exact SimLe.pure ⟨by cases D.corrupt <;> rfl, af.checks.symm, af.votes, af.signed, af.nodup h.nodup, af.stored,
          fun j ne => (h.ran j).after af ne⟩
  · rintro out ⟨⟨l, n⟩, t'⟩ ⟨e, h1, h2, h3, h4, h5, h6⟩
    obtain rfl : l = _ := e
    obtain ⟨v1, v2, v3⟩ := views D M job I out
    refine SimLe.pure ⟨v1, fun j => ?_, fun j => ?_, h1, h.started, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
      h2.trans h.votes, h3.trans h.signed, h4⟩ <;> by_cases e : j = job <;> simp only [update, e, ite_true, ite_false]
    · exact h.inst j
    · exact h.leak j
    · exact v2
    · exact h.output j
    · exact v3
    · exact h.fromBox j
    · exact hI
    · exact h.good j
    · exact h5
    · exact h6 j e

end Faest.Rep3.E2E.Fixed
