import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinMajority.Proof.Blame.EarlyStep
import MoulinMajority.Proof.PostPlan
import MoulinMajority.Witness.Runs.MoreJudgeGather
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup}

theorem walk_stop (g : Oracles) (z : GameState G) (c : ℕ) (a : PrepRun G) (ha : z.1.runs[c]? = some a) :
    Walk g (host (μR (G := G)) (.abort c) z) ((if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧
      ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then .disclosed (z.1.own a).streams a.own.2 else .quiet),
      ({ z.1 with runs := z.1.runs.set c { a with wait := none } }, z.2)) := by
  obtain ⟨w, s⟩ := z
  simp only [host, answer_stop, ha]
  exact .ret _

variable {t : Task G} {h : RoundLog G} {c : Party G → ℕ} {m : CoordRuns G} {w : World G}

theorem show_cond (hG : G.Ok) (hb : t.Batch) (hk : t.slots ≠ 0) (hw : w.Sane Task.plan) (tied : Tied t h c m w)
    (three : 3 ≤ h.rounds.length) (few : h.rounds.length ≤ 17) {j : Party G} (hj : j ∈ t.parties \ G.corrupt) :
    ∃ a, w.runs[c j]? = some a ∧ (a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧
      ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit) := by
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨a, k, ha, -, hd, -, -, hk', -, hl, -, -⟩ := Name.waits_run ⟨hG, hb.1, hk⟩ hw e (tied.runs j hj)
  refine ⟨a, ha, by rw [hk']; rfl, by rw [hd]; exact hb.tries, fun h0 => ?_, fun x hx hs => ?_⟩
  · have := (digest_gots (t := t) e).2.1
    rw [← hd, h0] at this
    simp [e, ← this] at three
  · rw [hl] at hx; cases hx
    rw [e, List.length_append, List.length_singleton] at few
    rw [sentAt_step, if_neg (by omega)] at hs
    simp at hs
theorem stops_gather (g : Oracles) (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ) (hA : (A (e + 1)).mute = ∅) (hG : G.Ok)
    (hb : t.Batch) (hk : t.slots ≠ 0) (hw : w.Sane Task.plan) (tied : Tied t h c m w) (three : 3 ≤ h.rounds.length)
    (few : h.rounds.length ≤ 17) (s : State G) (m₀ : CoordRuns G) :
    ∃ said cc m' w', More.Goes g (More.listed xs A) (gather t {} false fun j => move (.abort (c j))) m₀
      ((e + 1 : ℕ), (w, s)) (A (e + 1), said, cc) m' ((e + 2 : ℕ), (w', s)) ∧ (∀ j ∈ G.corrupt, said j = (A (e + 1)).said j) ∧
      ∀ j ∈ t.parties \ G.corrupt, ∃ a, w.runs[c j]? = some a ∧ said j = .disclosed (w.own a).streams a.own.2 ∧
        w'.runs[c j]? = some { a with wait := none } := by
  let I : ℕ → GameState G → Prop := fun k z => z.2 = s ∧ z.1.tables = w.tables ∧ ∀ j ∈ t.parties \ G.corrupt, ∃ a, w.runs[c j]? = some a ∧
    z.1.runs[c j]? = if (j : ℕ) < k then some { a with wait := none } else some a
  obtain ⟨said, cc, m', ⟨w', s'⟩, hg, hC, hQ, hs', -, hI⟩ := More.Goes.gather (g := g) xs A e hA t {} false
    (fun j => move (.abort (c j))) I (fun j x _ => ∃ a, w.runs[c j]? = some a ∧ x = .disclosed (w.own a).streams a.own.2)
    (fun j hj z ⟨h1, h2, h3⟩ => by
      obtain ⟨a, ha, hz⟩ := h3 j hj
      rw [if_neg (lt_irrefl _)] at hz
      obtain ⟨a', ha', hcond⟩ := show_cond hG hb hk hw tied three few hj
      cases ha.symm.trans ha'
      have hown : z.1.own a = w.own a := by simp only [World.own, h2]
      have hW := walk_stop g z (c j) a hz
      rw [if_pos hcond, hown] at hW
      refine ⟨_, _, fun m σ => More.Goes.move _ m σ hW, ⟨a, ha, rfl⟩, h1, h2, fun j' hj' => ?_⟩
      obtain ⟨b, hb', hz'⟩ := h3 j' hj'
      refine ⟨b, hb', ?_⟩
      by_cases hjj : j' = j
      · subst hjj
        cases ha.symm.trans hb'
        rw [if_pos (Nat.lt_succ_self _)]
        exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hz).1
      · have hne : c j ≠ c j' := fun e => hjj (tied_inj tied hj hj' e).symm
        have hv : (j' : ℕ) ≠ j := fun e => hjj (Fin.ext e)
        dsimp only
        rw [List.getElem?_set_ne hne, hz']
        by_cases hlt : (j' : ℕ) < j
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)])
    (fun j hj z ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j' hj' => by
      obtain ⟨b, hb', hz'⟩ := h3 j' hj'
      have hv : (j' : ℕ) ≠ j := fun e => hj (by rw [show j = j' from Fin.ext e.symm]; exact hj')
      refine ⟨b, hb', hz'.trans ?_⟩
      by_cases hlt : (j' : ℕ) < j
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]⟩)
    m₀ (w, s) ⟨rfl, rfl, fun j hj => by
      obtain ⟨-, a, ha, -⟩ := tied.runs j hj
      exact ⟨a, ha, by simp [ha]⟩⟩
  obtain rfl : s' = s := hs'
  refine ⟨said, cc, m', w', hg, hC, fun j hj => ?_⟩
  obtain ⟨a, ha, e₁⟩ := hQ j hj
  obtain ⟨b, hb', hz⟩ := hI j hj
  cases ha.symm.trans hb'
  exact ⟨a, ha, e₁, by rw [hz, if_pos j.isLt]⟩
end MoulinMajority.Packed.CoordinatorWitness.Show
