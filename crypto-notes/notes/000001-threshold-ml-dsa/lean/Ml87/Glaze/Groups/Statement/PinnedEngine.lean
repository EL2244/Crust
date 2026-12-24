import Ml87.Glaze.Groups.Statement.EngineWire
-- A copy of `Glaze.Joined.Statement.PinnedEngine` for keys on small groups.
/-! # The joined form on small groups: the engine serves honest members beside corrupt ones

The honest runs on the engine have one pool and nobody corrupt, so they also hold of a session that stops at the first corruption or after one pool. These claims hold for each set `C` of corrupt
parties and each state. They fix single calls, and show no run to its end. The network's replies, tosses and passes, which fill the lists of waiting runs and of outputs, are not fixed. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Pinned
open Common hiding Vec
open Classical
open Finset hiding image
open Moulin.Engine (Task Outputs)
open MoulinUnaided.EngineWire (Suite)
section
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {S : Session Γ}

/-- The place of a call among Toss, Link and Check. -/
def turn (id : Sid) : Run Γ → ℕ → Prop
  | .seal a _, n => a = id ∧ n = 0 | .open a .., n => a = id ∧ n = 1 | .vouch a _, n => a = id ∧ n = 2 | _, _ => False
/-- What an honest member gets from the session `S`, whose state holds a desk, the calls so far, the runs and the outputs, and where `fed c x z` gives the runs after run `c` is fed the call `x`. A seated
member takes the shares of its run, its three calls reach its run in turn, and it passes once a session passed on its view. -/
def Members (desk : S.State → Desk Γ C) (spoken : S.State → Spoken Γ) (runs : S.State → List (Moulin.Engine.Run (setup Γ C))) (outs : S.State → List (Outputs (setup Γ C)))
    (fed : ℕ → Run Γ → S.State → PMF (List (Moulin.Engine.Run (setup Γ C)))) : Prop := ∀ bad z id, ∀ i ∉ C,
  (∀ t ∈ (desk z).task id, ∀ c ∈ (desk z).seat (id, i), ∀ a ∈ (runs z)[c]?, spoken z (id, i) = none →
    (S.own bad i (.take id t.old (order t)) z).map (fun y => (y.1, spoken y.2 (id, i))) = pure (some (shares a), some [])) ∧
  (∀ c ∈ (desk z).seat (id, i), ∀ l ∈ spoken z (id, i), ∀ x, turn id x l.length →
    (S.own bad i x z).map (fun y => runs y.2) = fed c x z ∧ (S.own bad i x z).map (fun y => spoken y.2 (id, i)) = pure (some (l ++ [x]))) ∧
  ∀ l ∈ spoken z (id, i), ∀ v, l[2]? = some (.vouch id v) → (∃ e ∈ outs z, e.told = code (id, v)) → (S.own bad i (.passed id) z).map (·.1.isSome) = pure true
end
/-- **On ideal channels.** The cap is `r`, and a task of the size of its row within the caps has the layout of its request. Below the cap an honest member of a set of `T` parties or more starts a run. A run
that waits at List gets its seat, and members are served. -/
def Serves : Prop := ∀ [Cap] (Γ : Setting) C r, let S := engine Γ C r
  ((rules (Γ := Γ) (C := C) r).nb = r ∧ ∀ t : Task (setup Γ C), #t.old = (order t).line.T' → (request (order t)).Accepted →
    Served t ∧ (rules r).lay t = (request (order t)).layout True _) ∧
  (∀ bad z T n, ∀ j ∈ T \ C, Γ.ρ.T ≤ #T → z.2.2.2.1.runs.length < r → ∀ y ∈ (S.net bad (.start j T n) z).support, y.2.2.2.2.1.runs.length = z.2.2.2.1.runs.length + 1) ∧
  (∀ bad z id, ∀ c ∈ z.2.1.ready, ∀ a ∈ z.2.2.2.1.runs[c]?, z.2.1.seat (id, a.party) = none → (∀ t ∈ z.2.1.task id, t = a.dg.1) → Served a.dg.1 →
    (S.net bad (.seat id c) z).map (fun y => (y.1, y.2.2.1.seat (id, a.party), y.2.2.1.task id)) = pure (true, some c, some a.dg.1)) ∧
  Members (S := S) (·.2.1) (·.2.2.1) (·.2.2.2.1.runs) (·.2.2.2.2) fun c x z => (play r z.1 (feed c x) z.2.2.2).map (·.2.1.runs)
/-- **On real messages.** Starts reach the channel code, a run that waits at List gets its seat, and members are served. -/
def ServesWired : Prop := ∀ [Cap] (Γ : Setting) C (Φ : Suite (setup Γ C)) r, let S := Wire.wired Φ r
  (∀ bad z j T n, (S.net bad (.start j T n) z).map (fun y => (y.1, y.2.2.2.2)) = Wire.play r z.1 (.start j ⟨.batch T 0 n 4⟩) z.2.2.2) ∧
  (∀ bad z id, ∀ c ∈ z.2.1.ready, ∀ a ∈ z.2.1.runs[c]?, z.2.1.seat (id, a.1) = none → (∀ t ∈ z.2.1.task id, t = a.2.1) → Served a.2.1 →
    (S.net bad (.seat id c) z).map (fun y => (y.1, y.2.2.1.seat (id, a.1), y.2.2.1.task id)) = pure (true, some c, some a.2.1)) ∧
  Members (S := S) (·.2.1.toDesk) (·.2.2.1) (·.2.2.2.2.1.1.runs) (·.2.2.2.2.1.2) fun c x z =>
    (Wire.play r z.1 (.reply c ⟨{ vals := said x }, fun _ => .inr 0, fun _ => [], 0⟩ 0 default) z.2.2.2).map (·.2.2.1.1.runs)

end Glaze.Game.Joined.OnEngine.Pinned
