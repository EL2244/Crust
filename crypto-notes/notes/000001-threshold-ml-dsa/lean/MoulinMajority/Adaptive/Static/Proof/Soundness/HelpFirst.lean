-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.HelpFirst`.
import MoulinMajority.Adaptive.Static.Proof.Redraw.Moved
import MoulinMajority.Adaptive.Static.Proof.Soundness.DrawShape
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpReply
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {aim : Aim G}

theorem Stop.card_core_false_help (hG : G.Ok) {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅) :
    G.f (t.land false) + 1 ≤ #(t.core false) := by
  rw [core_card hG ht false]
  cases t <;> rfl

theorem Stop.settle_run (μ : Mode G Id) (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) :
    ∃ x : PrepRun G, (w.settle μ c a p).2.runs = w.runs.set c x ∧ x.transcript = a.transcript ∧ x.party = a.party ∧ x.own = a.own := by
  cases p with
  | send s k => exact ⟨{ a with wait := some k, log := (s, s.body (w.own a)) :: a.log }, by rw [settle_fly]; rfl, rfl, rfl, rfl⟩
  | fail => exact ⟨a, by rw [settle_fail]; rfl, rfl, rfl, rfl⟩
  | done κ => exact ⟨{ a with result := some κ }, by rw [settle_done, Stop.pass_runs], rfl, rfl, rfl⟩
  | ask x k => exact x.elim
theorem Stop.reply_run_help (keeps : Keeps) (hG : G.Ok) (hρ : Fitting ρ) {W : World G} (hW : W.Sane ρ) {s : U.σ} {c : ℕ}
    {r : Broadcast G} {p : Private G} {a : PrepRun G} (hc : W.runs[c]? = some a) (h2 : 2 ≤ a.transcript.past.length)
    {f : PreCommit G (PrepResult G)} (hf : a.take W.tags (fun j => a.transcript.past.length = 2 ∧ W.KeysDiffer a j) r p = some (.inr f))
    {z} (hz : z ∈ (Stop.host ρ U aim (.reply c r p) (W, s)).support) :
    (∃ b, z.2.1.runs[c]? = some b ∧ b.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩ ∧ b.party = a.party ∧ b.own.1.named = a.own.1.named ∧
      (a.transcript.task.slots = 0 → b.own.1.received = a.own.1.received) ∧ b.own.2 = a.own.2) ∧ (∀ i ≠ c, z.2.1.runs[i]? = W.runs[i]?) ∧
      z.2.1.tables = W.tables := by
  obtain ⟨μ, hμ⟩ := (keeps G ρ hG hρ).2.2 U _ _ (W, s) z hz
  have hh : W.hears c r p = some (.inr f) := by
    simp [World.hears, hc, hf]
    intro e
    simp [e] at h2
  rw [answer_reply ρ μ W hc hh] at hμ
  have hne : a.transcript.past ≠ [] := by intro e; rw [e] at h2; simp at h2
  have hrid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = a.transcript.sid := by
    have e := Stop.rid_append [r] hne
    simpa using e
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 hne)
  have hl : (W.tables.lookup I).isSome := by
    have hm := Stop.mem_tables hW.toTidy hc hne hI
    rcases e : W.tables.lookup I with _ | T
    · exact absurd e (Stop.lookup_ne_none' hm)
    · rfl
  have hdrawn : World.drawn μ W ⟨a.transcript.task, r :: a.transcript.past⟩ = W := by
    unfold World.drawn
    rw [hrid, hI]
    simp only [if_pos hl]
    rfl
  have hD : ¬ MoulinMajority.Adaptive.Draws a := by simp only [MoulinMajority.Adaptive.Draws]; omega
  rw [hdrawn] at hμ
  simp only [if_neg hD] at hμ
  obtain ⟨x, hx, hxd, hxs, hxo⟩ := Stop.settle_run μ W c (MoulinMajority.Adaptive.heard a r p a.own.2) f
  have hzt : z.2.1.tables = W.tables := by
    have := Stop.settle_tables μ W c (MoulinMajority.Adaptive.heard a r p a.own.2) f
    rw [← this]
    exact (congrArg (fun y : Response G × World G => y.2.tables) hμ).symm
  have hzr : z.2.1.runs = W.runs.set c x := by
    rw [← hx]
    exact (congrArg (fun y : Response G × World G => y.2.runs) hμ).symm
  have hcl : c < W.runs.length := (List.getElem?_eq_some_iff.1 hc).1
  refine ⟨⟨x, by rw [hzr, List.getElem?_set_self hcl], hxd, hxs, ?_, ?_, ?_⟩, fun i hi => by rw [hzr, List.getElem?_set_ne hi.symm], hzt⟩
  · rw [hxo]; simp only [MoulinMajority.Adaptive.heard, if_neg (show a.transcript.past.length ≠ 0 by omega)]
  · intro hk; rw [hxo]; simp only [MoulinMajority.Adaptive.heard, Task.hands_plain hk, if_neg (show a.transcript.past.length ≠ 1 by omega)]
  · rw [hxo]; rfl
end MoulinMajority.Adaptive
