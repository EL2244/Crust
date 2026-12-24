-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.StopRun`.
import MoulinHelped.Adaptive.Static.Proof.Packed.Plan
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Halt
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {c : ℕ} {a : PrepRun G} {t : Task G}

theorem gots_cons (d : Transcript G) (r : Broadcast G) : (⟨d.task, r :: d.past⟩ : Transcript G).gots = d.gots ++ [(r, r.list)] := by
  simp [Transcript.gots]
theorem seat_old {b : Bool} {j : Party G} (h : j ∈ dealtTo t b) : j ∈ t.parties := by
  cases b
  · exact (Finset.mem_sort _).1 h
  · exact t.holders_subset ((Finset.mem_sort _).1 h)
theorem stop_place (b : Bool) {n : ℕ} (h : 11 ≤ n) : place t b n = place t b 11 := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have : gives t b n = 0 := by
      simp only [gives, mem_Icc]
      split_ifs <;> first | rfl | omega
    rw [place, sum_range_succ, this, add_zero]; exact ih
theorem hands_late (hk : t.slots ≠ 0) {n : ℕ} (h : 10 ≤ n) (old new : Bool → Party G → MoulinMajority.Vals) : t.receives n old new = old := by
  funext b j x
  simp only [Task.receives, if_neg hk, stop_place b (show 11 ≤ n + 1 by omega), stop_place b (show 11 ≤ n + 2 by omega)]
  exact if_neg (by omega)
theorem sentAt_spread (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) : (sentAt t γ i n).spread = false := by
  simp only [sentAt, apply_ite Outgoing.spread, listSent, sumSent, ite_self]
variable (st : Stages) (ho : Ok t)
include st ho
theorem fly_stage {P : Plan} {i : Party G} {d : Transcript G} (hd : d.task = t) {s k} (h : (P.party t i).after d.gots = .send s k) :
    d.past.length < 18 ∧ Goes t d.reply d.past.length ∧ s = sentAt t d.reply i (d.past.length + 1) := by
  obtain ⟨h1, h2, h3⟩ := st G t ho P i d hd
  have hg : Goes t d.reply (min d.past.length 17) := by
    by_contra e
    rw [h3 e] at h; cases h
  rcases Nat.lt_or_ge d.past.length 18 with hn | hn
  · rw [min_eq_left (by omega)] at hg
    obtain ⟨⟨k', e⟩, -⟩ := h1 hn hg
    rw [e] at h
    exact ⟨hn, hg, by cases h; rfl⟩
  · rw [min_eq_right (by omega)] at hg
    rw [(h2 hn hg).1] at h
    split_ifs at h
theorem done_stage {P : Plan} {i : Party G} {d : Transcript G} (hd : d.task = t) {κ} (h : (P.party t i).after d.gots = .done κ) :
    18 ≤ d.past.length ∧ Goes t d.reply 17 ∧ i ∈ t.holders := by
  obtain ⟨h1, h2, h3⟩ := st G t ho P i d hd
  have hg : Goes t d.reply (min d.past.length 17) := by
    by_contra e
    rw [h3 e] at h; cases h
  rcases Nat.lt_or_ge d.past.length 18 with hn | hn
  · rw [min_eq_left (by omega)] at hg
    obtain ⟨⟨k', e⟩, -⟩ := h1 hn hg
    rw [e] at h; cases h
  · rw [min_eq_right (by omega)] at hg
    rw [(h2 hn hg).1] at h
    exact ⟨hn, hg, by by_contra e; rw [if_neg e] at h; cases h⟩
omit ho
variable (hG : G.Ok) (hw : w.Tidy ρ) (hc : w.runs[c]? = some a) (hk : a.transcript.task.slots ≠ 0)
include hG hw hc hk
omit st in
theorem run_ok : Ok a.transcript.task := ⟨hG, (hw.runs c a hc).task.1, hk⟩
theorem wait_stage {k} (h : a.wait = some k) : a.transcript.past.length < 18 ∧ Goes a.transcript.task a.transcript.reply a.transcript.past.length ∧
    (steps ρ a).after a.transcript.gots = .send (sentAt a.transcript.task a.transcript.reply a.party (a.transcript.past.length + 1)) k ∧
    ∃ b, a.log.head? = some (sentAt a.transcript.task a.transcript.reply a.party (a.transcript.past.length + 1), b) := by
  obtain ⟨s, hs⟩ := (hw.runs c a hc).wait k h
  obtain ⟨h1, h2, rfl⟩ := fly_stage st (run_ok hG hw hc hk) rfl hs
  refine ⟨h1, h2, hs, ?_⟩
  have hl := PartySteps.getLast_sent hs
  rw [← (hw.runs c a hc).sent, List.getLast?_map, List.getLast?_reverse] at hl
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hl
  exact ⟨y.2, by rw [hy, ← e]⟩
theorem take_stage {apart r p f} (h : a.take w.tags apart r p = some (.inr f)) :
    a.transcript.past.length < 18 ∧ f = (steps ρ a).after (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).gots := by
  simp only [Run.take] at h
  rcases hwt : a.wait with _ | k
  · simp [hwt] at h
  obtain ⟨h1, -, h3, b, hb⟩ := wait_stage st hG hw hc hk hwt
  simp only [hwt, hb] at h
  change some _ = some _ at h
  simp only [Option.some.injEq, sentAt_spread, Bool.false_eq_true, if_false] at h
  refine ⟨h1, ?_⟩
  rw [gots_cons, PartySteps.after_append, h3, PartySteps.after_fly_cons, PartySteps.after_nil]
  split_ifs at h with h0
  simp only [Option.elim] at h
  split at h <;> simp at h
  exact h.symm
theorem take_done {apart r p κ} (h : a.take w.tags apart r p = some (.inr (.done κ))) :
    a.transcript.past.length = 17 ∧ a.party ∈ a.transcript.task.holders := by
  obtain ⟨h1, e⟩ := take_stage st hG hw hc hk h
  obtain ⟨h2, -, h3⟩ := done_stage st (run_ok hG hw hc hk) (d := ⟨a.transcript.task, r :: a.transcript.past⟩) rfl e.symm
  exact ⟨by simp only [List.length_cons] at h2; omega, h3⟩
end MoulinHelped.Adaptive.Packed.Halt
