import GyreHelped.Engine.Witness.RunSign
import GyreHelped.Engine.Witness.RunWin
import GyreHelped.Engine.Witness.Senders
/-! # The control on the senders, from an honest run

With six helpers, at most one corrupt and here none, the senders `{0, 1, 2}` and `{3, 4, 5}` meet every clause of the rules but
the majority, and share no helper. After an honest key generation and signing batch, and two nonces of the one holder, the game
reaches a state in which both labels are ready (`two_ready`). In the copy without the majority clause, their hand-offs and two takes
then leave two labels taken on one group (`two_taken_reached`), which the design's rules never allow (`oneLabel`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common
open Senders

/-- Six helpers, one lane, at most one corrupt helper, here none; one holder with threshold one, in setting B. -/
abbrev six : Setup :=
  { M := 6, h := 1, κ := 1, N := 1, T := 1, levels := [1], settingA := false, Ch := ∅, Cs := ∅,
    runs := 1, procs := 8, groups := 1, len := 2 ^ 60 }
theorem six_ok : six.Ok := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, by simp, le_rfl⟩
  simp
/-- The first request: nonce 0, senders 0, 1 and 2. -/
def low3 : Request six := ⟨[0], {0}, fun _ => 0, 1, {0, 1, 2}⟩
/-- The second request: nonce 1, senders 3, 4 and 5. -/
def high3 : Request six := ⟨[0], {0}, fun _ => 1, 1, {3, 4, 5}⟩
theorem split_six : low3.RulesNoMajority ∧ high3.RulesNoMajority :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

variable {L : Layer.LockField} (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)

/-- **Two labels are ready in a reached state.** -/
theorem two_ready (hd : sl.d ≤ 32) : ∃ (ω : Table six L) (s : State six L) (lab₁ lab₂ : Label six),
    Leads (zeroFix six L) H E sl ω State.empty s ∧ lab₁.req = low3 ∧ lab₂.req = high3 ∧
      TwoReady E sl ω s lab₁ lab₂ [(0, 0), (1, 1), (2, 2)] [(3, 3), (4, 4), (5, 5)] 0 := by
  obtain ⟨ω, outs, -, -, hb⟩ := batch_made (H := H) (E := E) (sl := sl) six_ok ⟨rfl, rfl⟩ (by decide) hd 0 1 rfl (0, 0, fun _ => 0)
    (0, 0, 0, 0)
  obtain ⟨s, hl, hs⟩ := hb (zeroFix six L) fun _ => rfl
  let rid : Rid six := firstRid (by decide) 0 1
  let lab (rq : Request six) : Label six := ⟨rid, rq, [fun l => ((outs ⟨0, by decide⟩).void l, Bare.lowD fun c => (outs ⟨0, by decide⟩).d c l)]⟩
  have hn : s.nonces = [] := by rw [hs.rest]; rfl
  have l₁ : Leads (zeroFix six L) H E sl ω s { s with nonces := [(0, true)] } :=
    .one (.nonce 0) (r := some 0) (by simp only [answer, answerWith, hn]; rfl)
  have l₂ : Leads (zeroFix six L) H E sl ω { s with nonces := [(0, true)] } { s with nonces := [(0, true), (0, true)] } :=
    .one (.nonce 0) (r := some 1) (by simp only [answer, answerWith]; rfl)
  have ready (rq : Request six) (hg : rq.groups = [0]) (j : Fin 6) (hj : j ∈ rq.senders) :
      Ready E sl ω { s with nonces := [(0, true), (0, true)] } (lab rq) j.val j := by
    obtain ⟨R, hx, hp⟩ := hs.passed j
    refine ⟨_, rid.nonces, _, _, hx, rfl, rfl, hp, hs.helper j, hj, by simp [lab, hg, withRec, signBase, Proc.start, firstRid], ?_⟩
    simp only [labelOf, lab, hg]
    rfl
  refine ⟨ω, _, lab low3, lab high3, hl.trans (l₁.trans l₂), rfl, rfl,
    fun h => absurd (congrArg (·.req.senders) h) (by decide : low3.senders ≠ high3.senders), rfl,
    ⟨0, List.mem_cons_self, List.mem_cons_self⟩, by decide, ?_, ?_, ?_, ?_, ?_, ?_, by decide,
    (by decide : 0 ∈ low3.signers ∧ 0 ∈ high3.signers), ⟨rfl, rfl⟩, (by decide : low3.nonces 0 ≠ high3.nonces 0), ?_, ?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨ready _ rfl 0 (by decide), ready _ rfl 1 (by decide), ready _ rfl 2 (by decide), by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨ready _ rfl 3 (by decide), ready _ rfl 4 (by decide), ready _ rfl 5 (by decide), by simp⟩
  · exact fun a ha _ => ⟨a.val, (by decide : ∀ a ∈ low3.senders, (a.val, a) ∈ [(0, 0), (1, 1), (2, 2)]) a ha⟩
  · exact fun a ha _ => ⟨a.val, (by decide : ∀ a ∈ high3.senders, (a.val, a) ∈ [(3, 3), (4, 4), (5, 5)]) a ha⟩
  · intro y _ g _ h; rw [hs.rest] at h; cases h
  · intro y _ g _ h; rw [hs.rest] at h; cases h
  · rw [hs.rest]; exact List.mem_cons_self
  · have := hs.holder 0
    exact Option.isSome_iff_exists.2 ⟨_, this⟩

/-- **The control, from a reached state.** Without the majority clause, hand-offs and two takes from a state that the game reaches
leave two labels taken on one group. -/
theorem two_taken_reached (hd : sl.d ≤ 32) : ∃ (ω : Table six L) (s : State six L) (lab₁ lab₂ : Label six),
    Reached H E sl ω s ∧ ¬ OneTaken (acceptState Request.RulesNoMajority E sl ω 0 lab₂ 0
      (acceptState Request.RulesNoMajority E sl ω 0 lab₁ 0 (handoffs Request.RulesNoMajority E sl ω lab₂.req [3, 4, 5]
        (handoffs Request.RulesNoMajority E sl ω lab₁.req [0, 1, 2] s)))) :=
  let ⟨ω, s, lab₁, lab₂, hl, h₁, h₂, h⟩ := two_ready H E sl hd
  ⟨ω, s, lab₁, lab₂, hl.reached, two_taken h (h₁ ▸ split_six.1) (h₂ ▸ split_six.2) 0 0⟩
end GyreHelped.Engine.Witness
