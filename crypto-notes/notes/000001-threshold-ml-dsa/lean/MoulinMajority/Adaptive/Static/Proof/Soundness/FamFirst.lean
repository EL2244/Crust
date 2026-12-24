-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.FamFirst`.
import MoulinMajority.Adaptive.Static.Proof.Soundness.CountBad
import MoulinMajority.Adaptive.Static.Proof.Soundness.FamBump
import MoulinMajority.Adaptive.Static.Proof.Soundness.FamCases
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpFirst
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpReads
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {aim : Aim G}

theorem Stop.reads_trace {P : Plan} {d : Transcript G} (hF : P.Fits d.task) {y} (h : P.trace d = some y) : P.Reads y.2.1 := by
  exact Stop.reads_trace_help hF h
theorem Stop.card_core_false (hG : G.Ok) {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅) :
    G.f (t.land false) + 1 ≤ #(t.core false) := by
  exact Stop.card_core_false_help hG ht hn
theorem Stop.reply_run (keeps : Keeps) (hG : G.Ok) (hρ : Fitting ρ) {W : World G} (hW : W.Sane ρ) {s : U.σ} {c : ℕ}
    {r : Broadcast G} {p : Private G} {a : PrepRun G} (hc : W.runs[c]? = some a) (h2 : 2 ≤ a.transcript.past.length) {f : PreCommit G (PrepResult G)}
    (hf : a.take W.tags (fun j => a.transcript.past.length = 2 ∧ W.KeysDiffer a j) r p = some (.inr f))
    {z} (hz : z ∈ (Stop.host ρ U aim (.reply c r p) (W, s)).support) :
    (∃ b, z.2.1.runs[c]? = some b ∧ b.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩ ∧ b.party = a.party ∧ b.own.1.named = a.own.1.named ∧
      (a.transcript.task.slots = 0 → b.own.1.received = a.own.1.received) ∧ b.own.2 = a.own.2) ∧ (∀ i ≠ c, z.2.1.runs[i]? = W.runs[i]?) ∧ z.2.1.tables = W.tables := by
  exact Stop.reply_run_help keeps hG hρ hW hc h2 hf hz

theorem Stop.replyFirstP_of (keeps : Keeps) : Stop.ReplyFirstP := by
  intro G ρ U aim I v shift hG hρ hI hk0 hv hs hn w s c r p a hw hc hr hd hco
  obtain ⟨⟨f, hf⟩, hdl, ⟨l, γ⟩, hy, hpl⟩ := hco
  have hK := keeps G ρ hG hρ
  have ha : a ∈ w.runs := List.mem_of_getElem? hc
  have hrun := hw.1.runs c a hc
  have hhon : a.party ∉ G.corrupt := (Finset.mem_sdiff.1 hrun.task.2).2
  have ht : I.1 = a.transcript.task := Stop.task_of_rid (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hr
  rcases I with ⟨It, In, Id⟩
  simp only at ht
  subst ht
  have hk1 : a.transcript.task.slots = 0 := hk0
  obtain ⟨⟨o, l', γ'⟩, hy0, he⟩ : ∃ y0, (ρ a.transcript.task).trace ⟨a.transcript.task, r :: a.transcript.past⟩ = some y0 ∧ y0.2 = (l, γ) := by
    simpa [Stop.heard, hk1, Option.mem_def, Option.map_eq_some_iff] using hy
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have h3 : 3 ≤ (r :: a.transcript.past).length := by
    unfold Plan.trace at hy0
    split_ifs at hy0 with h
    exact h
  have h2 : 2 ≤ a.transcript.past.length := by simp only [List.length_cons] at h3; omega
  have hOk : a.transcript.task.Ok := hrun.task.1
  have hF : (ρ a.transcript.task).Fits a.transcript.task := hρ _ hOk hk1
  have hc12 : (ρ a.transcript.task).signs + (ρ a.transcript.task).masks + 24 ≤ ((ρ a.transcript.task).count a.transcript.task false).1 := by
    rw [Stop.count_of_new hOk hn]
    simp only [Bool.false_eq_true, if_false]
    omega
  have hcard := Stop.card_core_false hG hOk hn
  refine .inr (.inr ⟨w.coinP ρ ⟨a.transcript.task, r :: a.transcript.past⟩ v, w.badP ρ ⟨a.transcript.task, r :: a.transcript.past⟩ l' γ' v,
    Stop.card_badP (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hF hOk hn hy0 hv, fun δ z hz hns => ?_⟩)
  have hW := hw.2.1 δ
  have hm := hK.2.2 U _ _ (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) v (δ, 0))), s) z hz
  have hz' : z.2.1.Sane ρ := hK.2.1 _ _ _ hW hm
  have g := grows_move hG hρ hW hm
  obtain ⟨⟨b, hb, hbd, hbs, -, -, -⟩, hoth, -⟩ := Stop.reply_run keeps hG hρ hW hc h2 hf hz
  have hne : a.transcript.past ≠ [] := by intro e; simp [e] at h2
  have hrid : a.transcript.sid = some (a.transcript.task, In, Id) := (Stop.rid_append [r] hne).symm.trans hr
  have hL : z.2.1.Lister ρ (a.transcript.task, In, Id) v b := ⟨hn, List.mem_of_getElem? hb, by rw [hbd]; exact hr,
    hbs ▸ hdl, hbs ▸ hhon, (l', γ'), by simp only [Stop.heard, hbd]; exact hy, hpl⟩
  have hbad : z.2.1.BadAt ρ v b := by
    by_contra hnb
    exact hns (.inr ⟨b, hL, hnb⟩)
  obtain ⟨y', hy', hin⟩ := hbad
  have hy'e : y' = (l', γ') := by
    simp only [Stop.heard, hbd, hk1, if_true, hy0, Option.map_some, Option.mem_def, Option.some.injEq] at hy'
    exact hy'.symm
  subst hy'e
  rw [if_pos hv, hbd, if_neg (not_not.2 hk1)] at hin
  have hmw : ∀ j ∈ a.transcript.task.parties \ G.corrupt, ∃ m, (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) v (δ, 0)))).peerRun
      ⟨a.transcript.task, r :: a.transcript.past⟩ j = some m ∧ 2 ≤ m.transcript.past.length := by
    intro j hj
    obtain ⟨m, hmz, hm2, -⟩ := Stop.mates_of_lister hG hρ hz' hL j hj
    obtain ⟨hmm, hms, hmr, hme⟩ := mate_spec hmz
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmm
    by_cases hic : i = c
    · subst hic
      rw [hb] at hi
      cases hi
      refine ⟨a, mate_eq hW.toTidy ha (hbs.symm.trans hms) (by rw [hrid]; rfl) ?_, h2⟩
      rw [hrid, ← hr]
    · have hiW : (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) v (δ, 0)))).runs[i]? = some m := (hoth i hic) ▸ hi
      refine ⟨m, mate_eq hW.toTidy (List.mem_of_getElem? hiW) hms hmr ?_, hm2⟩
      rw [hme, hbd]
  have hsame : Stop.SamePoints ρ (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) v (δ, 0)))) z.2.1
      ⟨a.transcript.task, r :: a.transcript.past⟩ ⟨a.transcript.task, r :: a.transcript.past⟩ := ⟨rfl, fun bb j hj => by
    obtain ⟨m, hmj, hm2⟩ := hmw j hj
    simp only [World.points]
    rw [Stop.holds_grow hW.toTidy hz'.toTidy g hmj hm2 fun e => absurd (mate_task hmj ▸ hk1) e]⟩
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hw.2.2.1
  have hsp : Stop.Spiked ρ w (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) v (δ, 0)))) ⟨a.transcript.task, r :: a.transcript.past⟩ v δ :=
    Stop.spiked_bump (ρ := ρ) (w := w) (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hr rfl hn (hρ _ hI hk0) hd hT
    (fun j hj => let ⟨m, hm, _⟩ := hmw j hj; ⟨m, hm⟩) hs v δ
  have e1 : z.2.1.coinP ρ ⟨a.transcript.task, r :: a.transcript.past⟩ v =
      (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) v (δ, 0)))).coinP ρ ⟨a.transcript.task, r :: a.transcript.past⟩ v :=
    Stop.coinP_same (d := ⟨a.transcript.task, r :: a.transcript.past⟩) (d' := ⟨a.transcript.task, r :: a.transcript.past⟩) hn hsame v
  have e2 : z.2.1.badP ρ ⟨a.transcript.task, r :: a.transcript.past⟩ l' γ' v =
      (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) v (δ, 0)))).badP ρ ⟨a.transcript.task, r :: a.transcript.past⟩ l' γ' v :=
    Stop.badP_same (d := ⟨a.transcript.task, r :: a.transcript.past⟩) (d' := ⟨a.transcript.task, r :: a.transcript.past⟩) hn hsame l' γ' v
  have e3 : (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) v (δ, 0)))).coinP ρ ⟨a.transcript.task, r :: a.transcript.past⟩ v =
      w.coinP ρ ⟨a.transcript.task, r :: a.transcript.past⟩ v + δ :=
    Stop.coinP_spiked (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hG hOk hn hv hcard hc12 hsp
  have e4 : (w.bump (a.transcript.task, In, Id) (shift (Stop.spike (ρ a.transcript.task) v (δ, 0)))).badP ρ ⟨a.transcript.task, r :: a.transcript.past⟩ l' γ' v =
      w.badP ρ ⟨a.transcript.task, r :: a.transcript.past⟩ l' γ' v :=
    Stop.badP_spiked (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hG hOk hn hv hcard hc12 hsp hF.sized (Stop.reads_trace (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hF hy0) γ' hv
  rw [e1, e2, e3, e4] at hin
  exact hin
end MoulinMajority.Adaptive
