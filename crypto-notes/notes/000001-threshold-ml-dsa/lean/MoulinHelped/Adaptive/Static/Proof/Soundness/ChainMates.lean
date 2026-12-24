-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.ChainMates`.
import MoulinHelped.Adaptive.Static.Proof.FlowStage
import MoulinHelped.Adaptive.Static.Proof.Invariants.Mate
import MoulinHelped.Adaptive.Static.Proof.Soundness.ChainStage
import MoulinHelped.Adaptive.Static.Proof.Soundness.Same
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
variable {G : Setup} {ρ : Task G → Plan} {w : World G}

theorem Stop.take_tags {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {tags : List (Tag G)} {apart : Party G → Prop}
    {r : Broadcast G} {p : Private G} {F : PartySteps G O Q R β} {s : Outgoing G O} {b : Message G}
    (h : a.take tags apart r p = some (.inr F)) (hs : a.log.head? = some (s, b)) (hsp : s.spread = false) :
    ∀ j ∈ s.echo.erase a.party, j ∉ G.corrupt → ¬ apart j ∧ ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = r.list j := by
  intro j hj hjC
  simp only [Run.take] at h
  rcases hk : a.wait with _ | k
  · simp [hk] at h
  simp only [hk, hs] at h
  change some _ = some _ at h
  simp only [Option.some.injEq, hsp, Bool.false_eq_true, if_false] at h
  split_ifs at h with h0
  generalize hm : Finset.min (α := Party G) _ = m at h
  cases m with
  | coe x => simp [Option.elim] at h
  | top =>
    have hmin := Finset.min_eq_top.1 hm
    have hnot : j ∉ (∅ : Finset (Party G)) := Finset.notMem_empty j
    rw [← hmin] at hnot
    rw [Finset.mem_filter] at hnot
    refine ⟨fun ha => hnot ⟨hj, .inr ⟨hjC, .inl ha⟩⟩, ?_⟩
    by_contra hc
    exact hnot ⟨hj, .inr ⟨hjC, .inr fun τ hτ e => hc ⟨τ, hτ, e⟩⟩⟩

theorem Stop.gots_upto (d : Transcript G) {n : ℕ} (hn : n ≤ d.past.length) :
    (d.upto n).gots = d.gots.take n ∧ (d.upto n).past.length = n := by
  refine ⟨?_, by simp [Transcript.upto]; omega⟩
  simp only [Transcript.upto, Transcript.gots]
  rw [← List.map_take, List.take_reverse]
theorem Stop.flight_at (hw : w.Sane ρ) {c : ℕ} {b : PrepRun G} (hb : w.runs[c]? = some b) (hk0 : b.transcript.task.slots = 0) {n : ℕ}
    {y : Outgoing G (PartyState G) × Message G} (hy : b.log.reverse[n]? = some y) :
    n ≤ b.transcript.past.length ∧ ∃ σ, (ρ b.transcript.task).stage b.transcript.task (b.transcript.gots.take n) = some (.inl σ) ∧
      y.1 = (ρ b.transcript.task).sentAt b.transcript.task b.party (n + 1) σ := by
  have hs := (hw.runs c b hb).sent
  have hy' : (b.log.reverse.map (·.1))[n]? = some y.1 := by rw [List.getElem?_map, hy]; rfl
  rw [hs] at hy'
  obtain ⟨hn, k, hk⟩ := PartySteps.sent_get.1 hy'
  have hlen : (b.transcript.gots.take n).length = n := by simp [Transcript.gots]; simpa [Transcript.gots] using hn
  obtain ⟨σ, hσ, e⟩ := (member_fly hk0).1 ⟨k, hk⟩
  refine ⟨by simpa [Transcript.gots] using hn, σ, hσ, ?_⟩
  rw [e, hlen]
theorem Stop.head_of_wait (hw : w.Sane ρ) {c : ℕ} {a : PrepRun G} (h1 : w.runs[c]? = some a)
    {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hk : a.wait = some k) :
    ∃ s b₀, a.log.head? = some (s, b₀) ∧ (steps ρ a).after a.transcript.gots = .send s k := by
  obtain ⟨s, hs⟩ := (hw.runs c a h1).wait k hk
  have hl := PartySteps.getLast_sent hs
  rw [← (hw.runs c a h1).sent] at hl
  rcases e : a.log.head? with _ | ⟨s', b₀⟩
  · rw [List.head?_eq_none_iff] at e
    simp [e] at hl
  · refine ⟨s, b₀, ?_, hs⟩
    have : (a.log.reverse.map (·.1)).getLast? = some s' := by
      simp [List.getLast?_reverse, e]
    rw [hl] at this
    cases this
    rfl

theorem Stop.rid_upto (d : Transcript G) {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ d.past.length) : (d.upto n).sid = d.sid := by
  simp only [Transcript.sid, Transcript.upto]
  rw [List.getLast?_drop]
  split_ifs with h
  · omega
  · rfl
theorem Stop.named_none (hw : w.Sane ρ) {c : ℕ} {b : PrepRun G} (hb : w.runs[c]? = some b) (hk0 : b.transcript.task.slots = 0) (hnew : b.transcript.task.receivers = ∅)
    (h3 : 3 ≤ b.transcript.past.length) : ∀ i ∈ b.transcript.task.parties \ G.corrupt, i ≠ b.party → b.own.1.named i = none := by
  intro i hi hib
  have hfine := hw.runs c b hb
  obtain ⟨y, hy⟩ : ∃ y, b.log.reverse[2]? = some y := by
    have := hfine.length
    exact ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r₂, b.transcript.past.reverse[2]? = some r₂ := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  obtain ⟨-, σ, hσ, hyσ⟩ := Stop.flight_at hw hb hk0 hy
  obtain ⟨x₁, x₂, hx⟩ : ∃ x₁ x₂, b.transcript.gots.take 2 = [x₁, x₂] := by
    have hl : (b.transcript.gots.take 2).length = 2 := by simp [Transcript.gots]; omega
    match e : b.transcript.gots.take 2, hl with
    | [x₁, x₂], _ => exact ⟨x₁, x₂, rfl⟩
  rw [hx] at hσ
  simp only [Plan.stage, if_pos hnew, Plan.engineStage, Option.some.injEq, Sum.inl.injEq] at hσ
  subst hσ
  have hecho : y.1.echo = b.transcript.task.parties := by rw [hyσ]; rfl
  have ht := (hfine.tested 2 r₂ y hr₂ hy).2 i (by rw [hecho]; exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hib, (Finset.mem_sdiff.1 hi).1⟩, (Finset.mem_sdiff.1 hi).2⟩)
  have hna := ht.1 rfl
  by_contra hn
  exact hna (.inl hn)

theorem Stop.locked_mates (hw : w.Sane ρ) {c : ℕ} {a : PrepRun G}
    {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} {r : Broadcast G} {p : Private G} {l : Party G → Vals} {κ : PrepResult G}
    (h1 : w.runs[c]? = some a) (hk : a.wait = some k)
    (ht : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr (k r l))) (hκ : k r l = .done κ)
    (hk0 : a.transcript.task.slots = 0) (hnew : a.transcript.task.receivers = ∅) (hpass : ∀ I ∈ a.transcript.sid, w.committed.lookup I = none) :
    ∀ j ∈ a.transcript.task.parties \ G.corrupt, ∃ b ∈ w.peerRun a.transcript j, b.transcript = a.transcript ∧ b.Locked ∧
      ∀ i ∈ a.transcript.task.parties \ G.corrupt, i ≠ b.party → b.own.1.named i = none := by
  intro j hj
  obtain ⟨s, b₀, hhead, hs⟩ := Stop.head_of_wait hw h1 hk
  simp only [steps] at hs
  obtain ⟨σ, hσ, hsσ⟩ := (member_fly hk0).1 ⟨k, hs⟩
  have hd : ((ρ a.transcript.task).party a.transcript.task a.party).after (a.transcript.gots ++ [(r, l)]) = .done κ := by
    rw [PartySteps.after_append, hs]
    show (k r l).after [] = _
    rw [PartySteps.after_nil, hκ]
  obtain ⟨g₁, g₂, g₃, γ', out, seen, γc, hγ, hr, hc⟩ := Stop.stage_lock_of_snoc hnew hσ ((member_done hk0).1 hd)
  have hlock : (ρ a.transcript.task).stage a.transcript.task a.transcript.gots = some (.inl (.lock a.transcript.task.parties ((ρ a.transcript.task).ended a.transcript.task out g₃.1))) := by
    rw [hγ]
    rw [hγ] at hσ
    by_cases hsq : (ρ a.transcript.task).Squared a.transcript.task g₃.1
    · simp only [Plan.stage, if_pos hnew, Plan.engineStage, if_pos hsq, hr]
      exact hc
    · simp [Plan.stage, if_pos hnew, Plan.engineStage, if_neg hsq] at hσ
  rw [hlock] at hσ
  simp only [Option.some.injEq, Sum.inl.injEq] at hσ
  subst hσ
  have hse : s.step = .commit ∧ s.echo = a.transcript.task.parties ∧ s.spread = false := by rw [hsσ]; exact ⟨rfl, rfl, rfl⟩
  have hlen : 3 ≤ a.transcript.past.length := by
    have := congrArg List.length hγ
    simp [Transcript.gots] at this
    omega
  have ha : a ∈ w.runs := List.mem_of_getElem? h1
  have hrs : a.transcript.sid.isSome := Transcript.rid_isSome.2 (by intro e; rw [e] at hlen; simp at hlen)
  by_cases hja : j = a.party
  · subst hja
    refine ⟨a, mate_eq hw.toTidy ha rfl hrs rfl, rfl, ⟨(s, b₀), List.mem_of_head? hhead, by rw [hse.1]; try trivial⟩,
      Stop.named_none hw h1 hk0 hnew hlen⟩
  obtain ⟨-, τ, hτ, e1, e2, -⟩ := Stop.take_tags ht hhead hse.2.2 j
    (by rw [hse.2.1]; exact Finset.mem_erase.2 ⟨hja, (Finset.mem_sdiff.1 hj).1⟩) (Finset.mem_sdiff.1 hj).2
  obtain ⟨b, hb, n, y, hy, -, rfl⟩ := (hw.tags τ).1 hτ
  simp only at e1 e2
  subst e1
  obtain ⟨cb, hcb⟩ := List.mem_iff_getElem?.1 hb
  have hkb : b.transcript.task.slots = 0 := by rw [← e2] at hk0; exact hk0
  obtain ⟨hn, σ', hσ', hyσ'⟩ := Stop.flight_at hw hcb hkb hy
  obtain ⟨hgots, hplen⟩ := Stop.gots_upto b.transcript hn
  have hnN : n = a.transcript.past.length := by rw [← hplen, e2]
  have hbt : b.transcript.task = a.transcript.task := by rw [← e2]; rfl
  have htake : b.transcript.gots.take n = a.transcript.gots := by rw [← hgots, e2]
  rw [htake, hbt, hlock] at hσ'
  simp only [Option.some.injEq, Sum.inl.injEq] at hσ'
  subst hσ'
  have hbL : b.Locked := ⟨y, List.mem_reverse.1 (List.mem_of_getElem? hy), by rw [hyσ']; try trivial⟩
  have hbd : b.transcript = a.transcript := by
    by_contra hne
    have hgt : n < b.transcript.past.length := by
      rcases Nat.lt_or_ge n b.transcript.past.length with h | h
      · exact h
      · exfalso; apply hne; rw [← e2]; simp [Transcript.upto, show b.transcript.past.length - n = 0 by omega]
    have hrid : b.transcript.sid = a.transcript.sid := by rw [← e2, Stop.rid_upto b.transcript (by omega) hn]
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 hrs
    have hkept : ∃ κ', (steps ρ b).after b.transcript.gots = .done κ' := by
      have hsplit : b.transcript.gots = b.transcript.gots.take (n + 1) ++ b.transcript.gots.drop (n + 1) := (List.take_append_drop _ _).symm
      have hgl : b.transcript.gots.length = b.transcript.past.length := by simp [Transcript.gots]
      obtain ⟨g, hg⟩ : ∃ g, b.transcript.gots.take (n + 1) = b.transcript.gots.take n ++ [g] := by
        refine ⟨b.transcript.gots[n]'(by omega), ?_⟩
        exact List.take_succ_eq_append_getElem (by omega)
      have hst := (stage_lock (P := ρ b.transcript.task) (t := b.transcript.task) (γ := b.transcript.gots.take n) (by rw [htake, hbt]; exact hlock)).2 g
      rw [← hg] at hst
      obtain ⟨κ', hκ'⟩ : ∃ κ', (ρ b.transcript.task).stage b.transcript.task (b.transcript.gots.take (n + 1)) = some (.inr κ') := ⟨_, hst⟩
      refine ⟨κ', ?_⟩
      simp only [steps]
      rw [hsplit, PartySteps.after_append, (member_done hkb).2 hκ']
      cases b.transcript.gots.drop (n + 1) <;> rfl
    obtain ⟨κ', hκ'⟩ := hkept
    have hbk : b.result = some κ' := ((hw.runs cb b hcb).kept κ').2 hκ'
    have hmem : I ∈ w.committed.map (·.1) := (hw.passed.2 I).2 ⟨b, hb, by rw [hrid, hI], by rw [hbk]; rfl⟩
    have := Stop.lookup_isSome_of_mem I w.committed hmem
    rw [hpass I hI] at this
    simp at this
  refine ⟨b, mate_eq hw.toTidy hb rfl (by rw [hbd]; exact hrs) (by rw [hbd]), hbd, hbL, ?_⟩
  rw [← hbd] at hnew hlen ⊢
  exact Stop.named_none hw hcb hkb hnew hlen
end MoulinHelped.Adaptive
