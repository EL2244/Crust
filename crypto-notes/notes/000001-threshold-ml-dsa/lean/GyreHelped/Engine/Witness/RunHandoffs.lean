import GyreHelped.Engine.Witness.RunSenders
import GyreHelped.Engine.Witness.Handoffs
import GyreHelped.Engine.Witness.Nonces
/-! # The controls on hand-offs and takes, from an honest run

With six helpers, none of them corrupt, an honest key generation and signing batch and two nonces of the one holder lead to a state
of the game from which each control on hand-offs and takes runs: one corrupt sender from outside the batch (`outside_reached`), no
test that a group is unspent (`unspent_reached`), no test of the senders' MACs (`no_mac_reached`), a signer that skips the rules
(`no_rules_reached`), MACs without the public part (`any_pub_reached`), and no strike of the nonce (`no_strike_reached`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common
open Senders Handoffs

variable {L : Layer.LockField} (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)

/-- With one party from outside, which the bound `h = 1` allows, the two halves of the six helpers meet every rule. -/
theorem outside_six : low3.RulesWith 1 ∧ high3.RulesWith 1 ∧ #six.Ch + 1 ≤ six.h :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩
/-- **A sender from outside, from a reached state.** -/
theorem outside_reached (hd : sl.d ≤ 32) : ∃ (ω : Table six L) (s : State six L) (lab₁ lab₂ : Label six),
    Reached H E sl ω s ∧ ¬ OneTaken (acceptState (Request.RulesWith 1) E sl ω 0 lab₂ 0
      (acceptState (Request.RulesWith 1) E sl ω 0 lab₁ 0 (handoffs (Request.RulesWith 1) E sl ω lab₂.req [3, 4, 5]
        (handoffs (Request.RulesWith 1) E sl ω lab₁.req [0, 1, 2] s)))) :=
  let ⟨ω, s, lab₁, lab₂, hl, h₁, h₂, h⟩ := two_ready H E sl hd
  ⟨ω, s, lab₁, lab₂, hl.reached, two_taken_of h (h₁ ▸ outside_six.1) (h₂ ▸ outside_six.2.1) 0 0⟩

/-- The request on group 0 with all six helpers as senders and the holder's nonce `k`. -/
def allSix (k : Fin 8) : Request six := ⟨[0], {0}, fun _ => k, 1, univ⟩
/-- Each helper with the number of its process. -/
def everyone : List (ℕ × Fin 6) := (List.finRange 6).map fun j => (j.val, j)
theorem mem_everyone (a : Fin 6) : (a.val, a) ∈ everyone := List.mem_map.2 ⟨a, List.mem_finRange a, rfl⟩

/-- A reached state in which all helpers stand ready for two labels on group 0, which differ in the holder's nonce alone, and the
holder can take each. -/
theorem all_ready (hd : sl.d ≤ 32) : ∃ (ω : Table six L) (s : State six L) (lab : Fin 8 → Label six), Reached H E sl ω s ∧
    (∀ k, (lab k).req = allSix k) ∧ (lab 0).rid = (lab 1).rid ∧ CanTake E sl ω s 0 (lab 0) ∧ CanTake E sl ω s 0 (lab 1) ∧
    (∀ k, ∀ y ∈ everyone, Ready E sl ω s (lab k) y.1 y.2) ∧ s.spent = [] := by
  obtain ⟨ω, outs, -, -, hb⟩ := batch_made (H := H) (E := E) (sl := sl) six_ok ⟨rfl, rfl⟩ (by decide) hd 0 1 rfl (0, 0, fun _ => 0)
    (0, 0, 0, 0)
  obtain ⟨s, hl, hs⟩ := hb (zeroFix six L) fun _ => rfl
  let rid : Rid six := firstRid (by decide) 0 1
  let lab (k : Fin 8) : Label six :=
    ⟨rid, allSix k, [fun l => ((outs ⟨0, by decide⟩).void l, Bare.lowD fun c => (outs ⟨0, by decide⟩).d c l)]⟩
  have hn : s.nonces = [] := by rw [hs.rest]; rfl
  have l₁ : Leads (zeroFix six L) H E sl ω s { s with nonces := [(0, true)] } :=
    .one (.nonce 0) (r := some 0) (by simp only [answer, answerWith, hn]; rfl)
  have l₂ : Leads (zeroFix six L) H E sl ω { s with nonces := [(0, true)] } { s with nonces := [(0, true), (0, true)] } :=
    .one (.nonce 0) (r := some 1) (by simp only [answer, answerWith]; rfl)
  have rules (k : Fin 8) : (allSix k).Rules := ⟨by simp [allSix], by simp [allSix], rfl, by simp [allSix],
    (by decide : six.D₀ + 1 + 1 - 1 < #(univ : Finset (Fin 6))), (by decide : 6 + 1 < 2 * #(univ : Finset (Fin 6)))⟩
  have born : rid.run ∈ s.born := by rw [hs.rest]; exact List.mem_cons_self
  have key : (holderKey E sl ω s 0 rid.run).isSome := Option.isSome_iff_exists.2 ⟨_, hs.holder 0⟩
  refine ⟨ω, _, lab, (hl.trans (l₁.trans l₂)).reached, fun _ => rfl, rfl,
    ⟨rules 0, by decide, mem_singleton_self _, rfl, born, key⟩, ⟨rules 1, by decide, mem_singleton_self _, rfl, born, key⟩,
    fun k y hy => ?_, by rw [hs.rest]; rfl⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  obtain ⟨R, hx, hp⟩ := hs.passed j
  refine ⟨_, rid.nonces, _, _, hx, rfl, rfl, hp, hs.helper j, mem_univ j,
    by simp [lab, allSix, withRec, signBase, Proc.start, firstRid], ?_⟩
  simp only [labelOf, lab, allSix]
  rfl

theorem labels_differ {lab : Fin 8 → Label six} (h : ∀ k, (lab k).req = allSix k) :
    lab 0 ≠ lab 1 ∧ (∃ g ∈ (lab 0).req.groups, g ∈ (lab 1).req.groups) ∧ (lab 0).req.nonces 0 ≠ (lab 1).req.nonces 0 := by
  have hn : (lab 0).req.nonces 0 ≠ (lab 1).req.nonces 0 := by rw [h, h]; decide
  exact ⟨fun e => hn (by rw [e]), ⟨0, by simp [h, allSix], by simp [h, allSix]⟩, hn⟩

/-- **No test that a group is unspent, from a reached state.** -/
theorem unspent_reached (hd : sl.d ≤ 32) : ∃ (ω : Table six L) (s : State six L) (lab₁ lab₂ : Label six), Reached H E sl ω s ∧
    ¬ OneTaken (acceptState Request.Rules E sl ω 0 lab₂ 0 (acceptState Request.Rules E sl ω 0 lab₁ 0
      ((everyone.map (·.1)).foldl (handoffAgain E sl ω lab₂.req) ((everyone.map (·.1)).foldl (handoffAgain E sl ω lab₁.req) s)))) :=
  let ⟨ω, s, lab, hr, hq, rid, t₀, t₁, ready, _⟩ := all_ready H E sl hd
  let ⟨ne, group, places⟩ := labels_differ hq
  ⟨ω, s, lab 0, lab 1, hr, unspent_two 0 0 t₀ t₁ (ready 0) (ready 1) (fun a _ _ => ⟨_, mem_everyone a⟩) ne rid group places⟩

/-- **No test of the senders' MACs, from a reached state.** -/
theorem no_mac_reached (hd : sl.d ≤ 32) : ∃ (ω : Table six L) (s : State six L) (lab₁ lab₂ : Label six), Reached H E sl ω s ∧
    ¬ OneTaken (acceptBy E sl ω (fun _ _ => True) 0 lab₂ 0 (acceptBy E sl ω (fun _ _ => True) 0 lab₁ 0 s)) :=
  let ⟨ω, s, lab, hr, hq, rid, t₀, t₁, _, _⟩ := all_ready H E sl hd
  let ⟨ne, group, places⟩ := labels_differ hq
  ⟨ω, s, lab 0, lab 1, hr, no_mac_two 0 0 t₀ t₁ ne rid group places⟩

/-- **A signer that skips the rules, from a reached state.** It takes a label with no sender. -/
theorem no_rules_reached (hd : sl.d ≤ 32) : ∃ (ω : Table six L) (s : State six L) (lab : Label six), Reached H E sl ω s ∧
    (0, noSenders lab, 0) ∈ (acceptState (fun _ => True) E sl ω 0 (noSenders lab) 0 s).takes :=
  let ⟨ω, s, lab, hr, _, _, t₀, _⟩ := all_ready H E sl hd
  ⟨ω, s, lab 0, hr, (no_rules_taken 0 t₀).1⟩

/-- After the hand-offs of all helpers under the design's rules, from a reached state, every sender has said the label and the holder
can take it. -/
theorem handed (hd : sl.d ≤ 32) : ∃ (ω : Table six L) (s : State six L) (lab : Label six), Reached H E sl ω s ∧
    let s' := handoffs Request.Rules E sl ω lab.req (everyone.map (·.1)) s
    CanTake E sl ω s' 0 lab ∧ AllSaid s'.said lab := by
  obtain ⟨ω, s, lab, hr, -, -, t₀, -, ready, hs⟩ := all_ready H E sl hd
  obtain ⟨sp, sa, e, -, a, -⟩ := handoffs_ready (R := Request.Rules) t₀.rules everyone s (ready 0) (by decide) (by simp [hs])
  refine ⟨ω, s, lab 0, hr, ?_⟩
  rw [e]
  exact ⟨⟨t₀.rules, t₀.honest, t₀.signer, t₀.live, t₀.born, t₀.key⟩, fun b _ _ => a _ (mem_everyone b)⟩

/-- **MACs without the public part, from a reached state.** -/
theorem any_pub_reached (hd : sl.d ≤ 32) : ∃ (ω : Table six L) (s : State six L) (lab : Label six), Reached H E sl ω s ∧
    ∀ pub, (0, { lab with pub := pub }, 0) ∈ (acceptBy E sl ω SaidSomePub 0 { lab with pub := pub } 0
      (handoffs Request.Rules E sl ω lab.req (everyone.map (·.1)) s)).takes :=
  let ⟨ω, s, lab, hr, t, a⟩ := handed H E sl hd
  ⟨ω, s, lab, hr, any_pub 0 t a⟩

/-- **No strike of the nonce, from a reached state.** The holder takes one label twice. -/
theorem no_strike_reached (hd : sl.d ≤ 32) : ∃ (ω : Table six L) (s : State six L) (lab : Label six), Reached H E sl ω s ∧
    let s' := handoffs Request.Rules E sl ω lab.req (everyone.map (·.1)) s
    (acceptLoose E sl ω s' 0 lab 0).1 = true ∧ (acceptLoose E sl ω (acceptLoose E sl ω s' 0 lab 0).2 0 lab 0).1 = true :=
  let ⟨ω, s, lab, hr, t, a⟩ := handed H E sl hd
  ⟨ω, s, lab, hr, acceptLoose_two E sl ω 0 0 rfl t.live ⟨t.honest, t.rules, t.signer, a, t.born, t.key⟩
    ⟨t.honest, t.rules, t.signer, a, t.born, t.key⟩⟩
end GyreHelped.Engine.Witness
