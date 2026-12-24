import MoulinHelped.Adaptive.Proof.SaneNamed
/-! # The messages of one run, as in the static game -/
open MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Fallen
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {a x : PrepRun G} {c : ℕ} {j : Party G} {r : Broadcast G} {p : Private G}
  {q : PreCommit G (PrepResult G)}

theorem log_flight (hw : w.TidyF ρ) (hc : w.runs[c]? = some a) {n : ℕ} {y} (hy : a.log.reverse[n]? = some y) :
    n ≤ a.transcript.past.length ∧ ∃ k, (steps ρ a).after (a.transcript.upto n).gots = .send y.1 k := by
  have : ((steps ρ a).sent a.transcript.gots)[n]? = some y.1 := by rw [← (hw.runs c a hc).sent, List.getElem?_map, hy]; rfl
  obtain ⟨hn, k, hk⟩ := PartySteps.sent_get.1 this
  exact ⟨by rwa [Transcript.length_gots] at hn, k, by rw [Transcript.gots_upto]; exact hk⟩
theorem fine_stage (hw : w.TidyF ρ) (hc : w.runs[c]? = some a) (hk : a.transcript.task.slots = 0) {n : ℕ} {y} (hy : a.log.reverse[n]? = some y) :
    ∃ σ, (ρ a.transcript.task).stage a.transcript.task (a.transcript.upto n).gots = some (.inl σ) ∧ y.1 = (ρ a.transcript.task).sentAt a.transcript.task a.party (n + 1) σ := by
  obtain ⟨hn, h⟩ := log_flight hw hc hy
  obtain ⟨σ, h1, h2⟩ := (member_fly hk).1 h
  exact ⟨σ, h1, by rw [h2, Transcript.gots_upto, List.length_take, Transcript.length_gots, min_eq_left hn]⟩
theorem fine_sent (hG : G.Ok) (hw : w.TidyF ρ) (hc : w.runs[c]? = some a) (hk : a.transcript.task.slots ≠ 0) {n : ℕ} {y}
    (hy : a.log.reverse[n]? = some y) :
    n < 18 ∧ Goes a.transcript.task a.transcript.reply n ∧ y.1 = sentAt a.transcript.task a.transcript.reply a.party (n + 1) := by
  obtain ⟨hn, k, h⟩ := log_flight hw hc hy
  rcases Nat.eq_zero_or_pos n with rfl | n1
  · refine ⟨by omega, fun e he => by rw [Nat.le_zero.1 he]; trivial, ?_⟩
    rw [Transcript.gots_upto, List.take_zero] at h
    exact (PartySteps.send.inj h).1.symm
  have hl : (a.transcript.upto n).past.length = n := by simp [Transcript.upto]; omega
  obtain ⟨s1, s2, s3⟩ := stages G a.transcript.task ⟨hG, (hw.runs c a hc).task.1, hk⟩ (ρ a.transcript.task) a.party (a.transcript.upto n) rfl
  rw [hl] at s1 s2 s3
  have go : Goes a.transcript.task (a.transcript.upto n).reply (min n 17) := by
    by_contra e; cases (s3 e).symm.trans h
  have lt : n < 18 := by
    by_contra e
    have := (s2 (by omega) (by rwa [min_eq_right (by omega)] at go)).1.symm.trans h
    split at this <;> cases this
  rw [min_eq_left (by omega)] at go
  obtain ⟨k', h'⟩ := (s1 lt go).1
  refine ⟨lt, (goes_congr fun e he => a.transcript.reply_upto_le he n1).1 go, ?_⟩
  rw [(PartySteps.send.inj (h.symm.trans h')).1]
  exact sentAt_congr _ fun e he => a.transcript.reply_upto_le (by omega) n1
theorem body_sight (hG : G.Ok) (hw : w.TidyF ρ) (hc : w.runs[c]? = some a) {n : ℕ} {y} (hy : a.log.reverse[n]? = some y)
    {o o' : PartyState G} (hk : 1 ≤ n → o.streams = o'.streams) (h2 : 2 ≤ n → o.dither = o'.dither ∧ (a.transcript.task.slots = 0 → o.received = o'.received))
    (h3 : a.transcript.task.slots ≠ 0 → ∀ b x, x < place a.transcript.task b (n + 1) → o.received b a.party x = o'.received b a.party x) :
    y.1.body o = y.1.body o' := by
  rcases Nat.eq_zero_or_pos n with rfl | n1
  · obtain ⟨-, k, h⟩ := log_flight hw hc hy
    rw [Transcript.gots_upto, List.take_zero] at h
    rw [← (PartySteps.send.inj h).1]
  by_cases h0 : a.transcript.task.slots = 0
  swap
  · obtain ⟨-, go, e⟩ := fine_sent hG hw hc h0 hy
    rw [e]
    exact causal G _ ⟨hG, (hw.runs c a hc).task.1, h0⟩ _ _ _ _ _ go (hk n1) (fun h => (h2 (by omega)).1) (h3 h0)
  obtain ⟨σ, h1, e⟩ := fine_stage hw hc h0 hy
  rw [e]
  rcases n with _ | _ | n
  · omega
  · obtain ⟨g, hg⟩ : ∃ g, (a.transcript.upto 1).gots = [g] := List.length_eq_one_iff.1 (by
      rw [Transcript.gots_upto, List.length_take, Transcript.length_gots, min_eq_left (log_flight hw hc hy).1])
    rw [hg] at h1; cases h1
    simp only [Plan.sentAt]
    congr 1; funext b j; simp only [Plan.entry, PartyState.curve, hk le_rfl]
  · have : o = o' := by
      cases o; cases o'; congr
      exacts [hk n1, (h2 (by omega)).2 h0, (h2 (by omega)).1]
    rw [this]
theorem early_fly (hw : w.TidyF ρ) (hc : w.runs[c]? = some a) (hn : a.transcript.past.length ≤ 1)
    {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hk : a.wait = some k) (r : Broadcast G) (l : Party G → Vals) :
    ∃ s k', k r l = .send s k' := by
  obtain ⟨s, hs⟩ := (hw.runs c a hc).wait k hk
  have e : (steps ρ a).after (a.transcript.gots ++ [(r, l)]) = k r l := by rw [PartySteps.after_append, hs, PartySteps.after_fly_cons, PartySteps.after_nil]
  obtain ⟨s', k', hk', -⟩ := member_short (P := ρ a.transcript.task) (t := a.transcript.task) (i := a.party) (γ := a.transcript.gots ++ [(r, l)])
    (by simp [Transcript.length_gots]; omega)
  exact ⟨_, k', e.symm.trans hk'⟩
theorem lock_last (hw : w.TidyF ρ) (hc : w.runs[c]? = some a) {m : ℕ} {y} (hm : a.log.reverse[m]? = some y)
    (hs : y.1.step matches .commit) : a.log.length = m + 1 := by
  obtain ⟨hn, k, hk⟩ := log_flight hw hc hm
  have : a.log.reverse[m + 1]? = none := by
    rcases h : a.log.reverse[m + 1]? with _ | y'
    · rfl
    · obtain ⟨hn', k', hk''⟩ := log_flight hw hc h
      have hl : m < (a.transcript.gots).length := by rw [Transcript.length_gots]; omega
      rw [Transcript.gots_upto] at hk hk''
      rw [List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some, PartySteps.after_append, hk, PartySteps.after_fly_cons,
        PartySteps.after_nil] at hk''
      exact absurd hk'' ((member_flight hk).2 hs _ _ _ _)
  have h1' := (List.getElem?_eq_some_iff.1 hm).1
  have h2' := List.getElem?_eq_none_iff.1 this
  simp only [List.length_reverse] at h1' h2'; omega
theorem locked_head (hw : w.TidyF ρ) (hc : w.runs[c]? = some a) (hl : a.Locked) :
    ∃ y ∈ a.log.head?, y.1.step matches .commit := by
  obtain ⟨y, hy, hs⟩ := hl
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 hy)
  have := lock_last hw hc hm hs
  refine ⟨y, ?_, hs⟩
  show a.log.head? = some y
  rw [← List.getLast?_reverse, List.getLast?_eq_getElem?, show a.log.reverse.length - 1 = m by simp; omega, hm]
theorem tag_mate (hw : w.TidyF ρ) {τ : Tag G} (hτ : τ ∈ w.tags) (h1 : τ.1 = j) {n : ℕ} (h2 : τ.2.1 = x.transcript.upto n) (hn : 1 ≤ n)
    (hx : n ≤ x.transcript.past.length) : (w.peerRun x.transcript j).isSome := by
  obtain ⟨z, hz, m, yy, -, -, rfl⟩ := (hw.tags τ).1 hτ
  simp only at h1 h2
  have hp : (x.transcript.upto n).past ≠ [] := by rw [← List.length_pos_iff, Transcript.length_upto hx]; omega
  have hp' : (z.transcript.upto m).past ≠ [] := h2 ▸ hp
  have e : z.transcript.sid = x.transcript.sid := by rw [← Transcript.upto_rid hp', h2, Transcript.upto_rid hp]
  have hr : z.transcript.sid.isSome := by rw [← Transcript.upto_rid hp']; exact Transcript.rid_isSome.2 hp'
  rw [(mate_iff hw.named).2 ⟨hz, h1, hr, e⟩]; rfl
theorem log_length (hw : w.TidyF ρ) (ha : w.runs[c]? = some a) {s k} (h : (steps ρ a).after a.transcript.gots = .send s k) :
    a.log.length = a.transcript.past.length + 1 := by
  have := congrArg List.length (hw.runs c a ha).sent
  rw [List.length_map, List.length_reverse, PartySteps.length_sent_of_fly h, Transcript.length_gots] at this
  exact this

theorem takes_of_hears (hw : w.TidyF ρ) (h : w.hears c r p = some (.inr q)) : ∃ a, Takes ρ w c a r p q := by
  obtain ⟨a, ha, ht, hn⟩ := hears_inr.1 h
  obtain ⟨k, s, bd, hk, hl, hc, e⟩ := take_inr.1 ht
  have f := hw.runs c a ha
  obtain ⟨s0, h0⟩ := f.wait k hk
  have hlen := log_length hw ha h0
  have hrev : a.log.reverse[a.transcript.past.length]? = some (s, bd) := by
    rw [List.getElem?_reverse (by omega), show a.log.length - 1 - a.transcript.past.length = 0 by omega, ← List.head?_eq_getElem?, hl]
  obtain ⟨-, k', hk'⟩ := log_flight hw ha hrev
  have hsp : s.spread = false := (member_flight hk').1
  have hs0 : s0 = s := by
    have e1 := PartySteps.getLast_sent h0
    rw [← f.sent, List.getLast?_map, List.getLast?_reverse, hl] at e1
    simp at e1; exact e1.symm
  subst hs0
  simp only [hsp, Bool.false_eq_true, if_false] at hc e
  exact ⟨a, ⟨ha, ⟨s0, k, bd, hk, h0, hl, e, hc⟩, hn⟩⟩
end MoulinHelped.Adaptive.Fallen
