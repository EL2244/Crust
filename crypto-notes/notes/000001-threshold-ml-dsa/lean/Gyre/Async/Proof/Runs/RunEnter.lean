import Gyre.Async.Proof.Runs.RunJoin
import Gyre.Async.Proof.Runs.RunNet
import Gyre.Async.Proof.Runs.RunTrue

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}

theorem running_set_self {σ : State ℕ A} {pid : ℕ} {x y : Proc ℕ A} (hx : σ.running pid = some x) (hy : y.up = true) :
    ({ σ with procs := σ.procs.set pid y } : State ℕ A).running pid = some y := by
  have hl : pid < σ.procs.length := running_lt hx
  simp [State.running, List.getElem?_set_self hl, hy]

theorem running_set_other {σ : State ℕ A} {pid pid' : ℕ} {y : Proc ℕ A} (h : pid' ≠ pid) :
    ({ σ with procs := σ.procs.set pid y } : State ℕ A).running pid' = σ.running pid' := by
  simp [State.running, List.getElem?_set_ne (Ne.symm h)]

structure Setting (c : Ctx K A ℕ) (σ : State ℕ A) (s : Sid ℕ A) (pids : ℕ → ℕ) (xs : ℕ → Proc ℕ A)
    (sh : ℕ → Share A) : Prop where
  four : Four s
  committee : s.committee = ⟨[0, 1, 2, 3], 1, 3⟩
  opn : Ctx.openOk Faults.none s = true
  run : ∀ k < 4, σ.running (pids k) = some (xs k)
  inj : ∀ k < 4, ∀ k' < 4, pids k = pids k' → k = k'
  party : ∀ k < 4, (xs k).party = k
  life : ∀ k < 4, s.life (k + 1) = some (xs k).life
  log : ∀ k < 4, (xs k).logs s.hd.sequencer = []
  clean : ∀ k < 4, Clean (xs k).mem
  approve : ∀ k < 4, (xs k).approvesTask s = true
  share : ∀ k < 4, c.shareFor Faults.none (xs k) s (k + 1) = some (sh k)

theorem act_join {au : ℕ → Signed ℕ A → Bool} {x : Proc ℕ A} {s : Sid ℕ A} {k : ℕ} {sh : Share A}
    (hposn : positionIn s.committee x.party = some (k + 1)) (hsh : c.shareFor Faults.none x s (k + 1) = some sh)
    (hcur : c.current x s = true) (hlife : s.life (k + 1) = some x.life) (happ : x.approvesTask s = true)
    (hclean : Clean x.mem) :
    c.act Faults.none au x (.join s) = some { facts := [.joined s (k + 1) sh], posts := hellos s (k + 1) } := by
  simp [Ctx.act, Ctx.actJoin, hposn, hsh, hcur, hlife, happ, aboveMark_clean hclean, Faults.none, hellos]

def logWith (x : Proc ℕ A) (w : ℕ) (e : Entry ℕ A) : ℕ → Log ℕ A :=
  fun w' => if w' = w then x.logs w ++ [e] else x.logs w'

def readProc (x : Proc ℕ A) (w : ℕ) (e : Entry ℕ A) : Proc ℕ A := { x with logs := logWith x w e }

theorem had_read {σ : State ℕ A} {pid : ℕ} {x : Proc ℕ A} {w : ℕ} {e : Entry ℕ A} (hx : σ.running pid = some x)
    {y : Fact ℕ A} (h : ({ σ with procs := σ.procs.set pid (readProc x w e) } : State ℕ A).Had y) : σ.Had y := by
  obtain ⟨z, hz, hy⟩ := h
  have hlt : pid < σ.procs.length := running_lt hx
  have hxi : σ.procs[pid] = x := by
    simp only [State.running, Option.filter_eq_some_iff] at hx
    exact Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hx.1)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  simp only [List.length_set] at hi
  by_cases e' : i = pid
  · subst e'
    simp only [List.getElem_set_self, readProc] at hy
    exact ⟨σ.procs[i], List.getElem_mem hlt, by rw [hxi]; exact hy⟩
  · simp only [List.getElem_set_ne (Ne.symm e')] at hy
    exact ⟨σ.procs[i], List.getElem_mem hi, hy⟩

theorem noLuck_read {σ : State ℕ A} {pid : ℕ} {x : Proc ℕ A} {w : ℕ} {e : Entry ℕ A} (hx : σ.running pid = some x)
    (hL : c.NoLuck σ) : c.NoLuck ({ σ with procs := σ.procs.set pid (readProc x w e) } : State ℕ A) :=
  ⟨fun s b sts h => hL.1 s b sts (had_read hx h), fun dg h => hL.2.1 dg (had_read hx h),
    fun s st j pf h => hL.2.2.1 s st j pf (had_read hx h), fun s st j k Ds pf xs h => hL.2.2.2 s st j k Ds pf xs (had_read hx h)⟩

def joinedProc (s : Sid ℕ A) (x : Proc ℕ A) (k : ℕ) (sh : Share A) : Proc ℕ A :=
  { x with logs := logWith x s.hd.sequencer (.opn s), mem := .joined s (k + 1) sh :: x.mem }

def helloEvs (s : Sid ℕ A) (pid k : ℕ) : List (Ev ℕ (ℕ × Msg ℕ A)) := (hellos s (k + 1)).map fun y => ⟨pid, k, y⟩

end JoinRun
end Gyre.Async
