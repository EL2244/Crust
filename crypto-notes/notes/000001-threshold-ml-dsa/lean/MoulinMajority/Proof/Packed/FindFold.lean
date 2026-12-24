import MoulinMajority.Proof.Blame.Plan
import MoulinMajority.Proof.Invariants.Defs
import MoulinMajority.Proof.Packed.FindAny
import MoulinMajority.Proof.Packed.FlowAll
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.Find
open Classical Finset
variable {G : Setup} {t : Task G}

theorem fold_deal (j : Party G) (l : List ((Party G → Message G) × View G)) {y} (hy : l[1]? = some y) :
    t.receives 1 0 (l.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0) = t.receives 1 0 (y.2.priv j).received := by
  induction l using List.reverseRecOn with
  | nil => simp at hy
  | append_singleton l a ih =>
    rw [List.zipIdx_append, List.foldl_append]
    simp only [List.zipIdx_singleton, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    rcases Nat.lt_trichotomy l.length 1 with h | h | h
    · rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega)] at hy; cases hy
    · rw [List.getElem?_append_right h.le, h] at hy
      cases hy
      rw [h, hands_hands]
    · rw [List.getElem?_append_left h] at hy
      rw [hands_later h, ih hy]
theorem grows_deal {w w' : World G} (g : w.Grows w') {c : ℕ} {a b : PrepRun G} (ha : w.runs[c]? = some a) (hb : w'.runs[c]? = some b)
    (h2 : 2 ≤ a.transcript.past.length) : a.transcript.task.receives 1 0 b.own.1.received = a.transcript.task.receives 1 0 a.own.1.received := by
  by_cases hk : a.transcript.task.slots = 0
  · rw [g.handed ha hb (by rwa [if_pos hk])]
  · funext d j x
    simp only [Task.receives, hk, if_false, (place_two _ d).1, Nat.reduceAdd, Nat.zero_le, true_and, Nat.sub_zero]
    split_ifs with h
    · exact g.held c a b ha hb hk d j x (.inl (h.trans_le (place_le_of (by omega))))
    · rfl
theorem fail_short (hG : G.Ok) (ht : t.Ok) (hk : t.slots ≠ 0) {w : World G} (hw : w.Sane Task.plan) {h : RoundLog G} {c m} (tied : Tied t h c m w)
    {j : Party G} (hj : j ∈ t.parties \ G.corrupt) {i : Party G} (hi : i ∈ t.signers) (hf : (t.plan.party t i).after h.gots = .fail) :
    h.rounds.length ≤ 17 := by
  by_contra hl
  obtain ⟨-, a, ha, hs, hd, hwait, -⟩ := tied.runs j hj
  obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.1 hwait
  obtain ⟨s, hfly⟩ := (hw.runs _ a ha).wait k hk'
  have len : (h.digest t).past.length = h.rounds.length - 1 := by simp [RoundLog.digest]
  have st := stages G t ⟨hG, ht, hk⟩ t.plan j (h.digest t) rfl
  rw [steps, hd, hs] at hfly
  have go : Goes t (h.digest t).reply 17 := by
    by_contra no
    have := st.2.2 (by rwa [len, min_eq_right (by omega)])
    exact absurd (this.symm.trans hfly) nofun
  let d : Transcript G := ⟨t, (h.rounds.map (·.2.broadcast)).reverse⟩
  have gots : d.gots = h.gots := by simp [d, Transcript.gots, RoundLog.gots, Function.comp_def]
  have go' : Goes t d.reply 17 := (goes_congr fun e he => by
    simp only [d, Transcript.reply, RoundLog.digest, List.reverse_reverse, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_dropLast]
    rw [if_pos (by omega)]).1 go
  have := ((stages G t ⟨hG, ht, hk⟩ t.plan i d rfl).2.1 (by simp [d]; omega) go').1
  rw [gots, hf, if_pos hi] at this
  cases this
end MoulinMajority.Find
