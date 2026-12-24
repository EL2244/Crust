import Shamir.EndToEnd.Record
/-! One move in an instance, in the hybrid world and in the reduction. -/
namespace Faest.Shamir.E2E.Fixed
open Rep3 (Output withHash)
open Rep3.E2E (readPub)
open Rep3.E2E.Fixed (Coupled coupled_same)
open Prog hiding pure bind
open Scenario
variable (D : Scenario) (M : Simulation D.G) (κ : KeyFn D.G) (o : Owner D.G) (kg : Output)

def Joins : Job D.G → D.G.Party → Input → PK D.C.P → Prop
  | .keyGen, _, _, pk => D.dealt = false ∧ pk = ⟨0, 0⟩
  | .presign b nonce, i, x, pk => b.proper = true ∧ pk = o.pk ∧ x = D.honestInput κ o b nonce i

def Ran (t : Static.State D.G) : Job D.G → Option Output → Prop
  | .keyGen, out => ∀ x, out = some x → x = kg
  | .presign b nonce, none => ∀ j, t.sessions.lookup (Session.sid ⟨b, nonce, j⟩) = none
  | .presign b nonce, some out => D.Stored κ o b nonce out.opened t

structure Rel (mem : Memory D.G) (box : Boxed D.G) (s : Simulated D.G) (t : Static.State D.G) : Prop where
  inst : ∀ job, s.instances job = hideI (box job).1
  leak : ∀ job, s.leak job = (box job).2.map ((D.roles job).only D.corrupted)
  checks : s.checks = t.checks.length
  started : s.memory.started = mem.started
  output : ∀ job i, s.memory.output job i = (mem.output job i).map fun r => ⟨r.opened, fun _ => []⟩
  fromBox : ∀ job i r, mem.output job i = some r → (box job).2.map ((D.roles job).only (· = i)) = some r
  good : ∀ job, Good D (Joins D κ o job) (box job).1
  ran : ∀ job, Ran D κ o kg t job (box job).2
  votes : t.votes = mem.votes
  signed : t.signed = mem.signed
  nodup : (t.sessions.map (·.1)).Nodup

def boxView (job : Job D.G) (I : Instance D.G) (out : Option Output) : View D.G.n Output :=
  (D.simulatorOf M job I).elim (D.setUpView job I) fun sim =>
    released (sim.view (I.history.map Action.hide) (out.map ((D.roles job).only D.corrupted))) fun i => out.map ((D.roles job).only (· = i))

theorem views (job I out) :
    shown (boxView D M job I out) = shown (simView D M job (hideI I) (out.map ((D.roles job).only D.corrupted))) ∧
    (∀ i, outputs (simView D M job (hideI I) (out.map ((D.roles job).only D.corrupted))) i = (outputs (boxView D M job I out) i).map fun r => ⟨r.opened, fun _ => []⟩) ∧
    ∀ i r, outputs (boxView D M job I out) i = some r → out.map ((D.roles job).only (· = i)) = some r := by
  unfold boxView simView
  rw [show D.simulatorOf M job (hideI I) = D.simulatorOf M job I from rfl]
  cases D.simulatorOf M job I with
  | none => simp [setUpView_hide, setUpView_outputs]
  | some sim =>
    simp only [Option.elim, hideI]
    generalize sim.view _ _ = v
    simp only [shown, released, outputs]
    refine ⟨congrArg _ (funext fun i => ?_), fun i => ?_, fun i => ?_⟩ <;> cases v.status i <;> cases out <;>
      simp [Roles.only]

variable {D κ o kg}

theorem Ran.after {b nonce v t t' job out} (h : Ran D κ o kg t job out) (a : D.AfterBatch κ o b nonce v t t')
    (ne : job ≠ .presign b nonce) : Ran D κ o kg t' job out := by
  cases job with
  | keyGen => exact h
  | presign b' n' =>
    have e (j) := a.others (Session.sid ⟨b', n', j⟩) fun _ e => ne (congrArg Session.job (Session.sid_inj e))
    cases out <;> simpa only [Ran, Stored, e] using h

theorem move_step (hD : D.Standard) (hb : D.BatchStep) {leak} (hl : D.dealt = false → leak = (D.roles .keyGen).only D.corrupted kg) {mem box s t}
    (h : Rel D κ o kg mem box s t) (job a pk) (hm : ∀ i d x, a = Action.join i d x → Joins D κ o job i x pk) :
    Coupled (fun x y => x.1.1 = y.1.1 ∧ Rel D κ o kg x.1.2 x.2 y.1.2 y.2)
      (((D.move ⟨job, a, pk⟩ mem).lift (S := Needs D.G) (D.fixKeys κ)).simulate (D.idealBoxes M (D.runWith kg)) box)
      ((D.simulatedMove M o.pk leak ⟨job, a.hide, pk⟩ s).simulate (D.fixedOracles κ o) t) := by
  rw [show ((D.move ⟨job, a, pk⟩ mem).lift (S := Needs D.G) (D.fixKeys κ)).simulate (D.idealBoxes M (D.runWith kg)) box =
    (D.idealBoxes M (D.runWith kg) ⟨job, a, pk⟩ box).bind fun r =>
      .pure ((shown r.1, { mem with output := update mem.output job (outputs r.1) }), r.2) from rfl]
  simp only [simulatedMove_eq, simulate_bind, simulate_pure, h.inst, record_hide, bind_assoc', pure_bind']
  simp only [idealBoxes, bind_assoc', pure_bind']
  refine coupled_same (record_good D _ (h.good job) _ hm) fun I hI => ?_
  refine Rep3.E2E.Fixed.Coupled.bind (R := fun out y => y.1.1 = out.map ((D.roles job).only D.corrupted) ∧ y.1.2 = y.2.checks.length ∧ y.2.votes = t.votes ∧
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
      have hh := hj _ (lead_honest D hD)
      cases job with
      | keyGen =>
        exact SimLe.pure ⟨congrArg some (hl hh.1), h.checks, rfl, rfl, h.nodup, fun _ e => (Option.some.inj e).symm, fun j _ => h.ran j⟩
      | presign b nonce =>
        have e : (fun i => if i ∈ D.corrupt then x else inputOf I.history i) =
            fun i => if i ∈ D.corrupt then x else D.honestInput κ o b nonce i :=
          funext fun i => ite_congr rfl (fun _ => rfl) fun c => (hj i c).2.2
        simp only [Option.map_none, maybeRun, runWith, reduceCtorEq, ite_false, e, hh.2.1, simulate_bind, simulate_pure, h.checks]
        refine Rep3.E2E.Fixed.Coupled.bind (hb κ o b nonce x t hh.1 hr) ?_
        rintro _ r ⟨rfl, af⟩
        exact SimLe.pure ⟨rfl, af.checks.symm, af.votes, af.signed, af.nodup h.nodup, af.stored,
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

end Faest.Shamir.E2E.Fixed
