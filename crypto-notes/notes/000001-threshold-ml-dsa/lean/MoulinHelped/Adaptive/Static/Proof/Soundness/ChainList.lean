-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.ChainList`.
import MoulinHelped.Adaptive.Static.Proof.Soundness.ChainLock
import MoulinHelped.Adaptive.Static.Proof.Soundness.ChainMates
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
open Moulin.Engine (nth)
variable {G : Setup} {ρ : Task G → Plan} {w : World G}

theorem Stop.trace_gots {d : Transcript G} {out : Outputs Affine} {seen : List OpenedRelation} {γ : List (Broadcast G)}
    (hd : (ρ d.task).trace d = some (out, seen, γ)) : ∃ g₁ g₂ g₃ γ', d.gots = g₁ :: g₂ :: g₃ :: γ' ∧ g₃.1 = d.reply 3 ∧
      reach ((ρ d.task).program (signsOf g₃.1.sum) (candidateOf d.task g₃.1)) (ρ d.task).start (squares (ρ d.task) g₃.1) γ' =
        some (.inl (out, seen, γ.map fun r => (r, r.list))) := by
  have h3 : 3 ≤ d.past.length := by
    by_contra h3
    simp [Plan.trace, h3] at hd
  obtain ⟨x₁, x₂, x₃, ρs, hx⟩ : ∃ x₁ x₂ x₃ ρs, d.past.reverse = x₁ :: x₂ :: x₃ :: ρs := by
    match e : d.past.reverse, (by simpa using h3 : 3 ≤ d.past.reverse.length) with
    | x₁ :: x₂ :: x₃ :: ρs, _ => exact ⟨x₁, x₂, x₃, ρs, rfl⟩
  have hr3 : d.reply 3 = x₃ := by simp [Transcript.reply, hx]
  refine ⟨(x₁, x₁.list), (x₂, x₂.list), (x₃, x₃.list), ρs.map fun r => (r, r.list), by simp [Transcript.gots, hx], hr3.symm, ?_⟩
  simp only [Plan.trace, if_pos h3, hr3, hx, List.drop_succ_cons, List.drop_zero] at hd
  have hw' := walk_reach' ((ρ d.task).program (signsOf x₃.sum) (candidateOf d.task x₃)) (ρ d.task).start (squares (ρ d.task) x₃)
    (ρs.map fun r => (r, r.list))
  simp only [List.map_map, Function.comp_def, List.map_id'] at hw'
  have hd' : walk ((ρ d.task).program (signsOf x₃.sum) (candidateOf d.task x₃)) (ρ d.task).start (squares (ρ d.task) x₃) ρs = some (out, seen, γ) := hd
  rw [hd'] at hw'
  rcases e : reach ((ρ d.task).program (signsOf x₃.sum) (candidateOf d.task x₃)) (ρ d.task).start (squares (ρ d.task) x₃)
    (ρs.map fun r => (r, r.list)) with _ | ⟨⟨o, s, γr⟩⟩ | ⟨x⟩
  · rw [e] at hw'; simp at hw'
  · rw [e] at hw'
    simp only [Option.bind_some, Sum.getLeft?_inl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hw'
    obtain ⟨rfl, rfl, hγ⟩ := hw'
    obtain ⟨m, hm⟩ := Stop.reach_suffix _ _ _ _ _ e
    simp only at hm
    subst hγ
    rw [hm]
    simp [List.map_drop, List.map_map, Function.comp_def]
  · rw [e] at hw'; simp at hw'

variable {P : Plan} {t : Task G}
theorem Stop.stage_check (hnew : t.receivers = ∅) {g₁ g₂ g₃ : Got G} {γ' γc : List (Got G)} {out : Outputs Affine} {seen : List OpenedRelation}
    (hr : reach (P.program (signsOf g₃.1.sum) (candidateOf t g₃.1)) P.start (squares P g₃.1) γ' = some (.inl (out, seen, γc)))
    (hsq : P.Squared t g₃.1) (i : ℕ) :
    P.stage t (g₁ :: g₂ :: g₃ :: γ'.take (γ'.length - γc.length + i)) = P.checkStage t out g₃.1 seen (γc.take i) := by
  have hle : γc.length ≤ γ'.length := by
    obtain ⟨m, hm⟩ := Stop.reach_suffix _ _ _ _ _ hr
    simp only at hm
    rw [hm]
    simp
  have ht := reach_take_inl hr (γ'.length - γc.length + i) (by omega)
  rw [show γ'.length - γc.length + i - (γ'.length - γc.length) = i by omega] at ht
  simp only [Plan.stage, if_pos hnew, Plan.engineStage, if_pos hsq, ht]
theorem Stop.listed_at (hw : w.Sane ρ) {d : Transcript G} {j : Party G} {b : PrepRun G} (hb : w.peerRun d j = some b)
    (hbd : b.transcript = d) (hk0 : d.task.slots = 0) {m : ℕ} (hm : m < d.past.length) : ∃ σ, (ρ d.task).stage d.task (d.gots.take m) = some (.inl σ) ∧
      (((ρ d.task).sentAt d.task j (m + 1) σ).lists → (d.past.reverse.getD m {}).list j =
        (((ρ d.task).sentAt d.task j (m + 1) σ).body (w.holds d j)).entry j) := by
  obtain ⟨hbr, hbs, -, -⟩ := mate_spec hb
  obtain ⟨cb, hcb⟩ := List.mem_iff_getElem?.1 hbr
  have hfine := hw.runs cb b hcb
  obtain ⟨y, hy⟩ : ∃ y, b.log.reverse[m]? = some y := by
    have := hfine.length
    rw [hbd] at this
    exact ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  obtain ⟨-, σ, hσ, hyσ⟩ := Stop.flight_at hw hcb (hbd ▸ hk0) hy
  rw [hbd] at hσ hyσ
  rw [hbs] at hyσ
  refine ⟨σ, hσ, fun hl => ?_⟩
  have hr : b.transcript.past.reverse[m]? = some (d.past.reverse.getD m {}) := by
    rw [hbd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
    rfl
  have ht := (hfine.tested m _ y hr hy).1 (by rw [hyσ]; exact hl)
  have hseen : y.2 = y.1.body (w.own b) := hw.seen b hbr y (List.mem_reverse.1 (List.mem_of_getElem? hy))
  have hho : w.holds d j = w.own b := by simp [World.holds, hb]
  rw [hbs] at ht
  rw [ht, hseen, hyσ, hho]

theorem Stop.listed (hG : G.Ok) (hw : w.Sane ρ) {d : Transcript G} {out : Outputs Affine} {seen : List OpenedRelation}
    {γ : List (Broadcast G)} (hd : (ρ d.task).trace d = some (out, seen, γ)) (hc : Stop.Checked (ρ d.task) d.task out (d.reply 3) seen γ)
    (hok : d.task.Ok) (hk0 : d.task.slots = 0) (hnew : d.task.receivers = ∅) (hm : ∀ j ∈ d.task.parties \ G.corrupt, ∃ b ∈ w.peerRun d j, b.transcript = d ∧ b.Locked) :
    let P := ρ d.task; let t := d.task; let o (j : Party G) := w.holds d j
    let r₀ := (Stop.coinSeen t γ 0); let τ₂ := Stop.sumsSeen γ 1; let r₁ := (Stop.coinSeen t γ 2).1
    let τ₄ := Stop.sumsSeen γ 3; let r₂ := (Stop.coinSeen t γ 4).1
    (∀ j ∈ t.dealers.toFinset \ G.corrupt, (γ.getD 0 {}).list j = narrow (P.coin (P.dealt t j (o j)) 0, (wide (P.points t j (o j) false)).2) ∧
      (γ.getD 2 {}).list j = narrow (P.coin (P.dealt t j (o j)) 1, 0) ∧ (γ.getD 4 {}).list j = narrow (P.coin (P.dealt t j (o j)) 2, 0)) ∧
    ∀ j ∈ t.parties \ G.corrupt, (γ.getD 5 {}).list j = (let e := P.ends (P.dealt t j (o j)) seen r₀.1 τ₂ r₁ τ₄ r₂
      cat (8, 16) (fitSum (P.kept, P.keptModQ) r₀ (P.points t j (o j) true))
        (if j ∈ t.dealers.toFinset then cut (32, 0) (ofP (flatten (nth ![e 0, e 1, e 2,
          (wide (fitSum ((P.count t false).1 - 8, 0) r₀ (P.points t j (o j) false))).1]))) else 0)) := by
  intro P t o r₀ τ₂ r₁ τ₄ r₂
  obtain ⟨g₁, g₂, g₃, γ', hg, hg3, hr⟩ := Stop.trace_gots hd
  have hc' : P.checkStage t out g₃.1 seen (γ.map fun r => (r, r.list)) =
      some (.inl (.lock t.parties (P.ended t out g₃.1))) := by rw [hg3]; exact hc
  have h6 : γ.length = 6 := Stop.checked_length hc
  obtain ⟨y₀, y₁, y₂, y₃, y₄, y₅, rfl⟩ : ∃ y₀ y₁ y₂ y₃ y₄ y₅, γ = [y₀, y₁, y₂, y₃, y₄, y₅] := by
    match γ, h6 with
    | [y₀, y₁, y₂, y₃, y₄, y₅], _ => exact ⟨_, _, _, _, _, _, rfl⟩
  obtain ⟨⟨x₀, x₁, x₂, x₃, x₄, x₅, hx, hok⟩, -, -⟩ := checkStage_lock hc'
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hx
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hx
  obtain ⟨R₀, R₁, R₂, v, h0, h2, h4, hcond, -, -, -⟩ := hok
  have hco : ∀ (y : Broadcast G) R, t.coinOf (y, y.list) = some R → ∃ c, fit G.point t.dealers.toFinset t.f y.list = some c ∧
      wide (c 0) = R := by
    intro y R h
    simp only [Task.coinOf, Option.map_eq_some_iff] at h
    exact h
  obtain ⟨c₀, hc₀, e₀⟩ := hco y₀ R₀ h0
  obtain ⟨c₂, hc₂, e₂⟩ := hco y₂ R₁ h2
  obtain ⟨c₄, hc₄, e₄⟩ := hco y₄ R₂ h4
  have hr₀ : r₀ = R₀ := by simp [r₀, Stop.coinSeen, hc₀, e₀]
  have hr₁ : r₁ = R₁.1 := by simp [r₁, Stop.coinSeen, hc₂, e₂]
  have hr₂ : r₂ = R₂.1 := by simp [r₂, Stop.coinSeen, hc₄, e₄]
  have hτ₂ : τ₂ = sumsOf (y₁, y₁.list) := rfl
  have hτ₄ : τ₄ = sumsOf (y₃, y₃.list) := rfl
  have hlen : d.past.length = 3 + γ'.length := by
    have := congrArg List.length hg
    simp [Transcript.gots] at this
    omega
  obtain ⟨k₀, hk₀⟩ := Stop.reach_suffix _ _ _ _ _ hr
  simp only at hk₀
  have hγ'6 : 6 ≤ γ'.length := by
    have := congrArg List.length hk₀
    simp at this
    omega
  have hsuf : γ' = γ'.take (γ'.length - 6) ++ [(y₀, y₀.list), (y₁, y₁.list), (y₂, y₂.list), (y₃, y₃.list), (y₄, y₄.list), (y₅, y₅.list)] := by
    have e := List.take_append_drop k₀ γ'
    have hk : k₀ = γ'.length - 6 := by
      have := congrArg List.length hk₀
      simp at this
      omega
    rw [← hk₀, hk] at e
    simpa using e.symm
  have hpast : ∀ i < 6, d.past.reverse.getD (3 + (γ'.length - 6) + i) {} = [y₀, y₁, y₂, y₃, y₄, y₅].getD i {} := by
    intro i hi
    have hrev : d.past.reverse = d.gots.map (·.1) := by simp [Transcript.gots, List.map_map, Function.comp_def]
    have hL : (γ'.take (γ'.length - 6)).length = γ'.length - 6 := by simp
    rw [hrev, hg]
    generalize γ'.take (γ'.length - 6) = L at hsuf hL
    rw [← hL, hsuf, show 3 + L.length + i = (L.length + i) + 1 + 1 + 1 by omega]
    simp only [List.map_cons, List.getD_cons_succ, List.map_append]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    try simp
  have htake : ∀ i ≤ 6, d.gots.take (3 + (γ'.length - 6) + i) = g₁ :: g₂ :: g₃ :: γ'.take (γ'.length - 6 + i) := by
    intro i hi
    rw [hg, show 3 + (γ'.length - 6) + i = (γ'.length - 6 + i) + 3 by omega]
    rfl
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ∈ t.parties \ G.corrupt := honest_nonempty hG hok
  have hsq : P.Squared t g₃.1 := by
    obtain ⟨b, hb, hbd, -⟩ := hm j₀ hj₀
    obtain ⟨σ, hσ, -⟩ := Stop.listed_at hw hb hbd hk0 (m := 3 + (γ'.length - 6) + 0) (by omega)
    rw [htake 0 (by omega)] at hσ
    by_contra hsq
    simp [Plan.stage, hnew, Plan.engineStage] at hσ
    exact hsq hσ.1
  have hst : ∀ i ≤ 6, P.stage t (d.gots.take (3 + (γ'.length - 6) + i)) =
      P.checkStage t out g₃.1 seen ([(y₀, y₀.list), (y₁, y₁.list), (y₂, y₂.list), (y₃, y₃.list), (y₄, y₄.list), (y₅, y₅.list)].take i) := by
    intro i hi
    rw [htake i hi]
    have := Stop.stage_check (g₁ := g₁) (g₂ := g₂) hnew hr hsq i
    simpa using this
  have hs0 := hst 0 (by omega)
  have hs2 := hst 2 (by omega)
  have hs4 := hst 4 (by omega)
  have hs5 := hst 5 (by omega)
  simp only [List.take_zero, List.take_succ_cons, List.take_zero] at hs0 hs2 hs4 hs5
  simp only [Plan.checkStage, h0, h2, h4, Option.elim, if_pos hcond] at hs0 hs2 hs4 hs5
  have hmk : ∀ j ∈ t.parties \ G.corrupt, ∃ b, w.peerRun d j = some b ∧ b.transcript = d := fun j hj =>
    let ⟨b, hb, hbd, _⟩ := hm j hj
    ⟨b, hb, hbd⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hjD := (Finset.mem_sdiff.1 hj).1
    have hjO : j ∈ t.parties \ G.corrupt := Finset.mem_sdiff.2 ⟨dealers_subset _ hjD, (Finset.mem_sdiff.1 hj).2⟩
    obtain ⟨b, hb, hbd⟩ := hmk j hjO
    have ent : ∀ i < 6, ∃ σ, P.stage t (d.gots.take (3 + (γ'.length - 6) + i)) = some (.inl σ) ∧
        ((P.sentAt t j (3 + (γ'.length - 6) + i + 1) σ).lists → ([y₀, y₁, y₂, y₃, y₄, y₅].getD i {}).list j =
          ((P.sentAt t j (3 + (γ'.length - 6) + i + 1) σ).body (o j)).entry j) := by
      intro i hi
      obtain ⟨σ, hσ, he⟩ := Stop.listed_at hw hb hbd hk0 (m := 3 + (γ'.length - 6) + i) (by omega)
      exact ⟨σ, hσ, fun hl => by rw [← hpast i hi]; exact he hl⟩
    obtain ⟨σ₀, hσ₀, he₀⟩ := ent 0 (by omega)
    obtain ⟨σ₂, hσ₂, he₂⟩ := ent 2 (by omega)
    obtain ⟨σ₄, hσ₄, he₄⟩ := ent 4 (by omega)
    rw [hs0] at hσ₀
    rw [hs2] at hσ₂
    rw [hs4] at hσ₄
    simp only [Option.some.injEq, Sum.inl.injEq] at hσ₀ hσ₂ hσ₄
    subst hσ₀ hσ₂ hσ₄
    simp only [Plan.sentAt, listSent, hjD, decide_true, if_true, forall_const] at he₀ he₂ he₄
    exact ⟨he₀, he₂, he₄⟩
  · obtain ⟨b, hb, hbd⟩ := hmk j hj
    obtain ⟨σ, hσ, he⟩ := Stop.listed_at hw hb hbd hk0 (m := 3 + (γ'.length - 6) + 5) (by omega)
    rw [hs5] at hσ
    simp only [Option.some.injEq, Sum.inl.injEq] at hσ
    subst hσ
    rw [hpast 5 (by omega)] at he
    have hjo : j ∈ d.task.parties := (Finset.mem_sdiff.1 hj).1
    simp only [Plan.sentAt, listSent, hjo, decide_true, if_true, forall_const] at he
    rw [he, hr₀, hr₁, hr₂, hτ₂, hτ₄]
end MoulinHelped.Adaptive
