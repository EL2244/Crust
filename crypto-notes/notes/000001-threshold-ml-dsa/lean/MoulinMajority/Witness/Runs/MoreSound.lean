import MoulinMajority.Witness.Runs.CorruptStart
import MoulinMajority.Witness.Runs.Find2Calm
import MoulinMajority.Witness.Runs.ReqRun
noncomputable section
namespace MoulinMajority.Witness.More
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G} {n : ℕ} {D' : Finset (Party G)}
  {w : World G}

theorem run_of_mem (hw : HalfC t T δ r (numberedC t 0) n D' w) (hlen : w.runs.length = #(hon t)) {b : PrepRun G}
    (hb : b ∈ w.runs) : ∃ j ∈ hon t, b = runAt t T δ r (if j ∈ D' then n + 1 else n) j := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hi' : i < ((hon t).sort (· ≤ ·)).length := by rw [length_sort, ← hlen]; exact hi
  have hj : ((hon t).sort (· ≤ ·))[i] ∈ hon t := (mem_sort _).1 (List.getElem_mem hi')
  have hr := hw.runs _ hj
  rw [numberedC, zero_add, (sort_nodup _ _).idxOf_getElem i hi', List.getElem?_eq_getElem hi] at hr
  exact ⟨_, hj, Option.some.inj hr⟩

theorem rid_at {m : ℕ} (hm : 1 ≤ m) (j : Party G) : (runAt t T δ r m j).transcript.sid = some (rid₀ t T δ r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [runAt_dg, D_rid]

theorem mate_at (hw : HalfC t T δ r (numberedC t 0) n D' w) (hlen : w.runs.length = #(hon t)) (hn : 1 ≤ n) {d : Transcript G}
    (hd : d.sid = some (rid₀ t T δ r)) {j : Party G} (hj : j ∈ hon t) :
    w.peerRun d j = some (runAt t T δ r (if j ∈ D' then n + 1 else n) j) := by
  have hm : 1 ≤ if j ∈ D' then n + 1 else n := by split_ifs <;> omega
  cases h : w.peerRun d j with
  | none =>
    have := List.find?_eq_none.1 h _ (List.mem_of_getElem? (hw.runs j hj))
    simp [runAt_seat, rid_at hm, hd] at this
  | some b =>
    obtain ⟨i, -, rfl⟩ := run_of_mem hw hlen (List.mem_of_find?_eq_some h)
    have := List.find?_some h
    simp only [runAt_seat, decide_eq_true_eq] at this
    rw [this.1]

theorem holds_at (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (hw : HalfC t T δ r (numberedC t 0) n D' w)
    (hlen : w.runs.length = #(hon t)) (hn : 2 ≤ n) {d : Transcript G} (hd : d.sid = some (rid₀ t T δ r)) {j : Party G}
    (hj : j ∈ hon t) (hk : t.slots = 0 := by first | rfl | assumption) : w.holds d j = own' t T δ j := by
  have hm : 2 ≤ if j ∈ D' then n + 1 else n := by split_ifs <;> omega
  rw [World.holds, mate_at hw hlen (by omega) hd hj, Option.elim_some, ← own_ge_twoC t T δ r hT hm j]
  simp only [World.own, rid_at (le_trans (by norm_num) hm), Option.bind_some, hw.table (.inl (by omega)), Option.getD_some]
  rfl

theorem sound_at (hG : G.Ok) (ht : t.Ok) (hnew : t.receivers = ∅) (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0)
    (haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts))
    (hw : HalfC t T δ r (numberedC t 0) n D' w) (hlen : w.runs.length = #(hon t)) {i : Party G} {κ : PrepResult G}
    (hd : after t i (L t T δ r (n + 1)) = .done κ) (hk : t.slots = 0 := by first | rfl | assumption) :
    2 ≤ n ∧ (t.plan.trace (D t T δ r (n + 1))).isSome ∧ w.Sound Task.plan (D t T δ r (n + 1)) := by
  have hA := agree_ownOf t T (dithOf t δ)
  obtain ⟨r₂, out, seen, γ, h2, -, -, hwalk, hmet⟩ := pass_walk G t _ _ i κ hG ht hnew hk hA
    (replies_true t (own' t T δ) r fun _ => haud) hd
  have hn : 2 ≤ n := by
    have := (List.getElem?_eq_some_iff.1 h2).1
    rw [show (replies t (own' t T δ) r (n + 1)).length = n + 1 from L_length t T δ r (n + 1)] at this; omega
  have hrep : (D t T δ r (n + 1)).reply 3 = r₂ := by
    simp only [Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD]
    exact (congrArg (·.getD {}) h2)
  have htr : t.plan.trace (D t T δ r (n + 1)) = some (out, seen, γ) := by
    have hl : 3 ≤ (D t T δ r (n + 1)).past.length := by simp only [D, List.length_reverse, L_length]; omega
    simp only [Plan.trace, if_pos hl, hrep]
    simp only [D, List.reverse_reverse]
    exact hwalk
  have hold : ∀ b, ∀ j ∈ t.holders b, j ∉ G.corrupt → w.points Task.plan (D t T δ r (n + 1)) b j =
      t.plan.points t j (own' t T δ j) b := fun b j hj hC => by
    have hjo : j ∈ t.parties := by
      cases b
      · exact dealers_subset t (List.mem_toFinset.2 hj)
      · simpa [Task.holders, hnew] using hj
    rw [World.points, holds_at hT hw hlen hn (D_rid t T δ r n) (mem_sdiff.2 ⟨hjo, hC⟩)]; rfl
  obtain ⟨c, hc⟩ := Find.points_onCurve hG ht hnew hA
  refine ⟨hn, by rw [htr]; rfl, fun _ _ => ⟨fun b => ⟨c b, fun j hj hC => (hold b j hj hC).trans (hc b j hj)⟩, fun y hy => ?_⟩,
    fun h => (h hk).elim⟩
  have hy' : t.plan.trace (D t T δ r (n + 1)) = some y := hy
  rw [htr] at hy'
  obtain rfl := Option.some.inj hy'
  have e : (fun b k => (w.dealt Task.plan (D t T δ r (n + 1)) b k).1) = Find.totals t (own' t T δ) := by
    funext b k
    simp only [World.dealt, Find.totals]
    rw [through_congr' G.point (g := fun j => t.plan.points t j (own' t T δ j) b) fun j hj => ?_]
    · rfl
    · have hj' : j ∈ ((t.holders b).filter (· ∉ G.corrupt)).take (t.degree b + 1) := List.mem_toFinset.1 hj
      have := List.mem_filter.1 (List.mem_of_mem_take hj')
      exact hold b j this.1 (by simpa using this.2)
  rw [e]; exact hmet
end MoulinMajority.Witness.More
