import Refine.Gyre.Proof.ConductGifts
import Refine.Gyre.Proof.ConductReplay
/-! # conduct.rs: the answers after the lock -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre _root_.Gyre.Engine
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [gyre.Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead} {a : Slice (U32 × Str)}

/-- What the specification's coordinator does with sorted answers. -/
def answerAt (O : Party.Oracles) (c : Party.Lead) (a : Party.Answers) : Party.Mode → Plan Fq → Party.Event × Party.Lead
  | .dealing, _ => c.dealt O H E a
  | .answers, _ => c.answered a
  | .votes, _ => c.relay O a 9 id .seeds
  | .seeds, _ => c.replay O H E Ends a
  | .running, .sum _ k => c.parts O k a
  | .running, .echo k => if c.locked ∧ c.task.kind = .sign ∧ a.length < c.task.who.T then c.strike else
    let c := c.object O a
    if c.Objected then c.askAnswers else if ¬ c.locked ∧ ∃ x ∈ a, x.2 = [3] then c.vote
    else c.relay O a 5 (fun d => { d with view := O.view d.view 5 [] }.enter H E k) .running
  | .running, .show v _ k => c.shares O H E decoder v k a
  | .running, .tell v k => if c.task.kind = .reshare then c.given O a else c.signature O E decoder assemble v.length k a
  | .running, .store rho t _ => c.stored O E Ends rho t a
  | _, _ => c.fail
def answerTo (O : Party.Oracles) (c : Party.Lead) (a : Party.Answers) : Party.Event × Party.Lead := answerAt O c a c.mode c.plan
theorem in_use_done (hW : Words64) (hA : Answers O) (h : Takes O c d a)
    (hs : c.stage ∈ [Stage.EchoUse, .First, .Second, .Third, .Settle, .Storing, .Giving]) :
    conduct.Coordinator.in_use c a ⦃ e c' => Done O (answerTo O d (said a.val)) e c' ⦄ := by
  have sh := h.prog.shape h.is h.starts.toFirm
  have md := h.is.mode
  have kd := h.is.task.kind
  unfold answerTo
  rw [← md]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at sh
  · obtain ⟨-, k, e⟩ := sh
    have := echo_use_done hW hA h hs e
    rw [hs, show d.plan = _ from e]
    exact this
  all_goals unfold conduct.Coordinator.in_use; simp only [hs, kind_eq, bind_tc_ok]
  · obtain ⟨-, -, v, n, g, e⟩ := sh
    rw [show d.plan = _ from e]
    exact first_opening_done hW hA h hs e
  · obtain ⟨-, -, v, n, g, e⟩ := sh
    rw [show d.plan = _ from e]
    split
    · rename_i z
      exact responses_done hW hA h hs (by revert z; cases c.task.kind <;> simp [kindIdx]) e
    · rename_i z
      exact public_vector_done hW hA h hs (fun k => z (by rw [k]; rfl)) e
  · obtain ⟨-, -, v, n, g, e⟩ := sh
    rw [show d.plan = _ from e]
    exact band_done hW hA h hs e
  · obtain ⟨-, k, v, A, e⟩ := sh
    rw [show d.plan = _ from e]
    dsimp only [mode, answerAt]
    rw [if_neg (by rw [kd, k]; nofun)]
    exact signature_done hW hA h hs e
  · obtain ⟨-, rho, t, s1, e⟩ := sh
    rw [show d.plan = _ from e]
    exact stored_done hW hA h hs e
  · obtain ⟨-, k, v, A, e⟩ := sh
    rw [show d.plan = _ from e]
    dsimp only [mode, answerAt]
    rw [if_pos (by rw [kd, k]; rfl)]
    exact given_done hW hA h hs
end Refine.Gyre
