import Gyre.Async.Statement.Model.Step
/-! # The committees and the steps that the model of Gyre on a log takes -/
namespace Gyre.Async.Pins
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq P] (c : Ctx K A P)

/-- A committee of 3 to 128 distinct parties with `1 ≤ f`, `2 f < t ≤ n` and at most `f` corrupt ones may be approved, if the model has points for it. -/
theorem committees_reach (r : Committee P) (hd : r.ps.Nodup) (hn : 3 ≤ r.n ∧ r.n ≤ 128) (hf : 1 ≤ r.f ∧ 2 * r.f < r.t ∧ r.t ≤ r.n)
    (hI : 2 * r.n ≤ c.I.N) (hc : (r.ps.filter c.cor).length ≤ r.f) : c.mayApprove (.committee r) := by
  simp only [Ctx.mayApprove, Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hd, hn⟩, hf⟩, hI⟩, hc⟩
/-- In each state an honest party starts a process, whatever it runs already. A running process stops, takes each message that was sent to its party, old or new,
and takes each message in the name of a corrupt party. Each signature of a corrupt party counts. -/
theorem steps_taken [DecidableEq A] (F : Faults) (s : State P A) :
    (∀ q life, c.cor q = false → ∃ s' ∈ c.step F (.start q life) s, s'.procs.map (·.party) = s.procs.map (·.party) ++ [q]) ∧
    (∀ q b, c.cor q → c.auth s q b) ∧ ∀ pid, ∀ x ∈ s.running pid,
      c.step F (.stop pid) s = some { s with procs := s.procs.set pid { x with up := false } } ∧
      (∀ idx, ∀ y ∈ s.net[idx]?, y.x.1 = x.party →
        c.step F (.arrive pid idx) s = some (s.add pid x { facts := c.take F (c.auth s) x y.p y.x.2 })) ∧
      ∀ q m, c.cor q → c.step F (.inject pid q m) s = some (s.add pid x { facts := c.take F (c.auth s) x q m }) := by
  refine ⟨fun q life h => ?_, fun q b h => by simp [Ctx.auth, h], fun pid x hx => ⟨?_, fun idx y hy e => ?_, fun q m h => ?_⟩⟩
  · simp [Ctx.step, h]
  · simp [Ctx.step, Option.mem_def.1 hx]
  · simp [Ctx.step, Option.mem_def.1 hx, Option.mem_def.1 hy, e]
  · simp [Ctx.step, Option.mem_def.1 hx, h]
end Gyre.Async.Pins
