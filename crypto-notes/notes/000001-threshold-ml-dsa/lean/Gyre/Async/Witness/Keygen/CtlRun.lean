import Gyre.Async.Proof.Runs.RunDeal
import Gyre.Async.Proof.Runs.RunJoin
import Gyre.Async.Proof.Runs.RunStart
import Gyre.Async.Proof.Signing.SignsCtlRun
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Gyre.Async.Game.Ctl
open Gyre.Async.JoinRun Gyre.Async.Base.Ctl
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
def keygen : Sid ℕ A := ⟨⟨0, .keygen, r4, 0, 1, lives4 0⟩, []⟩
def job : Task ℕ A := .task .keygen 0 none r4 r4
def heard (m : List (Fact ℕ A)) : Proc ℕ A := ⟨0, 0, true, fun w => if w = 0 then [.opn keygen] else [], m⟩
def m2 : List (Fact ℕ A) := [.ok job, .ok (.committee r4)]
def hails : List (Ev ℕ (ℕ × Msg ℕ A)) := (hellos keygen 1).map fun y => ⟨0, 0, y⟩
def dealt (c : Ctx K A ℕ) (keys : List (List A)) : State ℕ A :=
  ⟨[heard (dealFacts c keygen 1 [4] keys [] ++ .joined keygen 1 [] :: m2)], hails, []⟩
variable {c : Ctx K A ℕ} {keys : List (List A)}
theorem keygen_four : Four (keygen : Sid ℕ A) ∧ Ctx.openOk .none (keygen : Sid ℕ A) = true ∧
    ∀ k < 4, (keygen : Sid ℕ A).life (k + 1) = some (0 + k) :=
  four_of_lives rfl rfl ⟨by simp [keygen], by simp [keygen]⟩
theorem read_keygen (au) : c.valid .none au 0 [] (.opn keygen) = true := by
  simp only [Ctx.valid, keygen_four.2.1]; rfl
theorem current_heard (m) : c.current (heard m) keygen = true := by
  simp [Ctx.current, Proc.lg, heard, keygen, Log.isOpen, Log.certified, Sid.out]
theorem act_join_keygen {F : Faults} (hF : F = .none ∨ F = .only .joinAnyShare) (au) :
    c.act F au (heard m2) (.join keygen) = some { facts := [.joined keygen 1 []], posts := hellos keygen 1 } := by
  have h1 : positionIn (keygen : Sid ℕ A).committee (heard (A := A) m2).party = some 1 := rfl
  have h2 : (keygen : Sid ℕ A).life 1 = some (heard (A := A) m2).life := rfl
  have h3 : (heard (A := A) m2).approvesTask keygen = true := by
    simp [Proc.approvesTask, Proc.has, heard, m2, job, keygen, Sid.committee, Sid.out]
  have h4 : c.aboveMark (heard m2) keygen = true := rfl
  have hs : c.shareFor F (heard m2) keygen 1 = some [] := rfl
  have f (g : Flag) (hg : g ≠ .joinAnyShare) : F g = false := by rcases hF with rfl | rfl <;> simp [Faults.only, hg]
  simp [Ctx.act, Ctx.actJoin, h1, hs, current_heard, h2, h3, h4, hellos, f .joinAnyPosition (by decide),
    f .taskAnyCommittee (by decide)]
theorem act_deal_keygen (hk : keys.length = 4 ∧ ∀ g ∈ keys, g.length = 2) (au) :
    c.act .none au (heard (.joined keygen 1 [] :: m2)) (.deal (.deal keygen 1 keys [4])) =
      some { facts := dealFacts c keygen 1 [4] keys [] } := by
  obtain ⟨⟨hn, hf, hm⟩, -⟩ := keygen_four (A := A)
  exact act_deal (by rw [Ctx.live, if_pos (current_heard _)]; simp [Proc.joinedAt, heard]) rfl (by rw [hn, hk.1])
    (by rw [hf]; exact hk.2) (by simp [nOk, memberSet, hm, hf])
theorem item_end {k : ℕ} (hk : c.nmask keygen [] = k) : (c.mkItem keygen 1 [] [4] keys [] 3).getLastD 0 =
    c.I.interp [4, 2] (fun l => c.strm keygen 1 1 l ((Ctx.keyOf keys l).headD 0) (.point (.mask k))) 3 -
      c.strm keygen 1 1 3 ((Ctx.keyOf keys 3).headD 0) (.point (.mask k)) := by
  obtain ⟨⟨hn, hf, hm⟩, -⟩ := keygen_four (A := A)
  have hx : nextOut (keygen : Sid ℕ A) 1 [4] = 2 := by simp [nextOut, Sid.cyc, after, hn, hm, List.range_succ]
  simp [Ctx.mkItem, Ctx.itemVals, Ctx.layout, hk, List.range_succ, Ctx.strPositions, Val.free, hx, Ctx.dealPt, Ctx.freePt,
    Ctx.strPt, Ctx.stream, List.filter_append, List.getLastD_eq_getLast?, List.getLast?_append]
  congr 1; funext l; simp [Ctx.strPt, Ctx.stream]

variable {c' : Proc ℕ A → Ctx K A ℕ} {F step} (e : Engine c c' F step)
include e
theorem on1 : step (.start 0 0) .init = some ⟨[new 0 []], [], []⟩ := by
  rw [e.other _ _ (by simp), step_start (by simp [e.cor])]; rfl
theorem on2 : step (.approve 0 (.committee r4)) ⟨[new 0 []], [], []⟩ = some ⟨[new 0 [.ok (.committee r4)]], [], []⟩ := by
  rw [e.other _ _ (by simp), step_approve (c := c) (x := new 0 []) (y := .committee r4) rfl e.committee]; simp [State.add, new]
theorem on3 : step (.approve 0 job) ⟨[new 0 [.ok (.committee r4)]], [], []⟩ = some ⟨[new 0 m2], [], []⟩ := by
  rw [e.other _ _ (by simp), step_approve (x := new 0 [.ok (.committee r4)]) rfl rfl]; simp [State.add, new, m2]
theorem on4 : step (.read 0 0 (.opn keygen)) ⟨[new 0 m2], [], []⟩ = some ⟨[heard m2], [], []⟩ := by
  rw [e.other _ _ (by simp), step_read (x := new 0 m2) rfl (read_keygen _)]; rfl
theorem on5 : step (.loc 0 (.join keygen)) ⟨[heard m2], [], []⟩ = some ⟨[heard (.joined keygen 1 [] :: m2)], hails, []⟩ := by
  rw [e.loc]
  show Option.map _ (Ctx.act _ F _ (heard _) _) = _
  rw [act_join_keygen e.flags]; simp [State.add, heard, hails]
theorem on6 (hk : keys.length = 4 ∧ ∀ g ∈ keys, g.length = 2) :
    step (.loc 0 (.deal (.deal keygen 1 keys [4]))) ⟨[heard (.joined keygen 1 [] :: m2)], hails, []⟩ =
      some (dealt (c' (heard (.joined keygen 1 [] :: m2))) keys) := by
  rw [e.loc]
  show Option.map _ (Ctx.act _ .none _ (heard _) _) = _
  rw [act_deal_keygen hk]; simp [State.add, heard, dealt]
end Gyre.Async.Game.Ctl
