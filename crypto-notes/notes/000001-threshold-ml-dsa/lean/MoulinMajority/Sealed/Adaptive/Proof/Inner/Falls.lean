import MoulinMajority.Sealed.Adaptive.Reduction
import MoulinMajority.Sealed.Adaptive.Proof.Inner.SessionsTop
import MoulinMajority.Adaptive.Proof.SaneNamed
/-! # What a fall shows and changes in the game -/
noncomputable section
namespace MoulinMajority.Adaptive.Sessions
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {z : Stand G} {j : Party G} {c : ℕ}
theorem without_early (c : ℕ) : (z.without j).w.runs[c]? = (z.w.runs[c]?).map (z.leave j) := List.getElem?_map
theorem without_late {a : OnlineRun G} (h : z.s.runs[c]? = some a) (n : a.party ≠ j) : (z.without j).s.runs[c]? = some a := by
  simp only [Stand.without, List.getElem?_map, h, Option.map_some, if_neg n]
theorem late_length_without : (z.without j).s.runs.length = z.s.runs.length := List.length_map _
/-- A fall does not touch the run of another party that has taken no reply. -/
theorem leave_fresh {a : PrepRun G} (h : a.transcript.past = []) (n : a.party ≠ j) : z.leave j a = a := by
  simp only [Stand.leave, h, ne_eq, not_true, false_and, if_false, if_neg n]
/-- A fall shows the row and the column of the party in each session in which it has a place. -/
theorem history_row {I : SessionId G} (m : j ∈ I.1.parties ∪ I.1.receivers) :
    (z.history j).rows.lookup I = (z.w.tables.lookup I).map fun T i => (T j i, T i j) := by
  unfold Stand.history; dsimp only
  induction z.w.tables with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨J, T⟩ := y
    by_cases e : I = J
    · subst e; rw [List.filter_cons_of_pos (by simpa using m)]; simp
    · rw [List.lookup_cons, beq_false_of_ne e, List.filter_cons]; split_ifs
      exacts [by rw [List.map_cons, List.lookup_cons, beq_false_of_ne e]; exact ih, ih]
theorem refill_values (l : Shares G) : Sealed.refill j (l.map fun y => (y.1, y.2.1)) ((l.filter (·.1 = j)).map (·.2.2)) = mine l j := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases e : y.1 = j
    · subst e; simp_all [Sealed.refill, mine]
    · simp_all [Sealed.refill, mine]
/-- The stored shares that a fall shows fill the list of kept shares to what the party keeps. -/
theorem refill_mine (keep : KeyInfo → Bool) : let l := z.s.stored.filter (keep ·.2.1)
    Sealed.refill j (l.map fun y => (y.1, y.2.1)) (((z.history j).stored.filter (·.1 ∈ l.map (·.2.1))).map (·.2)) = mine l j := by
  intro l
  rw [← refill_values]
  congr 1
  have : (z.s.stored.filter (·.1 = j)).filter (fun y => y.2.1 ∈ l.map (·.2.1)) = l.filter (·.1 = j) := by
    rw [List.filter_comm]
    congr 1
    refine List.filter_congr fun y m => Bool.eq_iff_iff.2 ?_
    rw [decide_eq_true_iff, List.mem_map]
    exact ⟨fun ⟨x, mx, e⟩ => e ▸ (List.mem_filter.1 mx).2, fun k => ⟨y, List.mem_filter.2 ⟨m, k⟩, rfl⟩⟩
  rw [← this, Stand.history, List.filter_map, List.map_map]; rfl
/-- The numbers of the runs of party j, newest first, from the list of the parties of all runs. -/
def placesOf (j : Party G) (l : List (Party G)) : List ℕ := ((l.zipIdx.filter (·.1 = j)).map (·.2)).reverse
/-- The numbers of the runs of party j before the commit point, newest first. -/
def runsOf (j : Party G) (w : World G) : List ℕ := placesOf j (w.runs.map (·.party))
theorem places_snoc (l : List (Party G)) (i : Party G) : placesOf j (l ++ [i]) = if i = j then l.length :: placesOf j l else placesOf j l := by
  unfold placesOf; split_ifs with e <;> simp [List.zipIdx_append, List.filter_append, e]
theorem runsOf_begun (w : World G) (i : Party G) (t : Task G) :
    runsOf j (w.begun Task.plan i t) = if i = j then w.runs.length :: runsOf j w else runsOf j w := by
  simp only [runsOf, World.begun, List.map_append, List.map_cons, List.map_nil, places_snoc, List.length_map]
theorem runsOf_set {w : World G} {a a' : PrepRun G} (h : w.runs[c]? = some a) (e : a'.party = a.party) {w' : World G} (u : w'.runs = w.runs.set c a') :
    runsOf j w' = runsOf j w := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have := List.set_getElem_self (as := w.runs.map (·.party)) (i := c) (by simpa using lt)
  rw [runsOf, runsOf, u, List.map_set, e, ← this, List.getElem_map, List.set_set]
theorem runsOf_without (i : Party G) : runsOf i (z.without j).w = runsOf i z.w := by simp only [runsOf, Stand.without, List.map_map]; rfl
theorem runsOf_early (z : GameState G) : runsOf j z.1 = placesOf j ((Approvals.early z).map (·.1)) := by rw [Approvals.early, List.map_map]; rfl
/-- What a fall shows of the runs before the commit point, newest first, lies at these numbers. -/
theorem history_prep : List.Forall₂ (fun c own => ∃ a, z.w.runs[c]? = some a ∧ a.party = j ∧ own = a.own) (runsOf j z.w) (z.history j).prep.reverse := by
  unfold runsOf Stand.history; dsimp only
  induction z.w.runs using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton l a ih =>
    have up := ih.imp (S := fun c own => ∃ b, (l ++ [a])[c]? = some b ∧ b.party = j ∧ own = b.own) fun c own ⟨b, e, u⟩ =>
      ⟨b, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e], u⟩
    rw [List.map_append, List.map_singleton, places_snoc, List.filter_append, List.map_append, List.reverse_append]
    split_ifs with e
    · rw [List.filter_cons_of_pos (by simpa using e)]; exact .cons ⟨a, by simp, e, rfl⟩ up
    · rw [List.filter_cons_of_neg (by simpa using e)]; exact up
/-- If the numbers no of a list name the last runs of j, newest first, the list pairs with what the fall shows of these runs, and loses no member. -/
theorem zip_prep {α : Type} {l : List α} {no : α → ℕ} (h : l.map no <+: runsOf j z.w) :
    (∀ x ∈ l.zip (z.history j).prep.reverse, ∃ a, z.w.runs[no x.1]? = some a ∧ a.party = j ∧ x.2 = a.own) ∧
      (l.zip (z.history j).prep.reverse).map (·.1) = l := by
  have := history_prep (z := z) (j := j)
  generalize (z.history j).prep.reverse = p, runsOf j z.w = r at h this
  induction l generalizing p r with
  | nil => exact ⟨nofun, rfl⟩
  | cons x l ih =>
    obtain ⟨r', rfl⟩ := h
    rcases this with _ | ⟨u, v⟩
    obtain ⟨e₁, e₂⟩ := ih _ _ ⟨r', rfl⟩ v
    exact ⟨fun y m => (List.mem_cons.1 m).elim (fun e => e ▸ u) (e₁ y), congrArg (x :: ·) e₂⟩
end MoulinMajority.Adaptive.Sessions
