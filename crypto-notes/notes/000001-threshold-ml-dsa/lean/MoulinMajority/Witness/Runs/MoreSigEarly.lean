import MoulinMajority.Proof.Invariants.All
import MoulinMajority.Proof.Programs.All
import MoulinMajority.Witness.Runs.MoreSigTable
import MoulinMajority.Witness.Runs.MoreSpec
import MoulinMajority.Witness.Runs.OwnAt
import MoulinMajority.Witness.Runs.WalkMake
noncomputable section
namespace MoulinMajority.Witness.More
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles}

theorem sane_path (hG : G.Ok) {z z' : Play G} {xs : List (Move G)} (h : Path Task.plan g z xs z') (i : z.1.Sane Task.plan) :
    z'.1.Sane Task.plan := by
  obtain ⟨-, hm, hs⟩ := keeps G Task.plan hG (planned G hG)
  induction h with
  | nil => exact i
  | cons x z r y xs z' hx _ ih => exact ih (hm x z.1 (r, y.1) i (hs (later G g) (at' Task.plan g) x z (r, y) hx))

theorem sane_reached (hG : G.Ok) {z : Play G} (h : Reached g z) : z.1.Sane Task.plan := by
  obtain ⟨xs, hp⟩ := h
  have h0 : (World.empty : World G).Sane Task.plan := (keeps G Task.plan hG (planned G hG)).1
  refine sane_path hG hp ?_
  rw [show (Play.init : Play G).1 = World.empty from rfl]
  exact h0

theorem rid_suffix {d d' : Transcript G} (ht : d.task = d'.task) (hs : d'.past <:+ d.past) (hne : d'.past ≠ []) : d.sid = d'.sid := by
  obtain ⟨x, e⟩ := hs
  have : d.past.getLast? = d'.past.getLast? := by
    rw [← e, List.getLast?_append, List.getLast?_eq_some_getLast hne]; rfl
  simp only [Transcript.sid, this, ht]

theorem mate_of {w : World G} (hw : w.Sane Task.plan) {a : PrepRun G} (ha : a ∈ w.runs) (hne : a.transcript.past ≠ [])
    {d : Transcript G} (hd : d.sid = a.transcript.sid) : w.peerRun d a.party = some a := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have := ((hw.runs c a hc).mate hne).1
  simpa only [World.peerRun, hd] using this

theorem third_told {t : Task G} (hn : t.receivers = ∅) (j : Party G) (a b : Got G) (γ : List (Got G))
    (hk : t.slots = 0 := by first | rfl | assumption) :
    ∃ s, ((t.plan.party t j).sent (a :: b :: γ))[2]? = some s ∧ ∀ o, (s.body o).toCoordinator = t.plan.roundingMessage t j o := by
  rw [member_plain hk]
  have e : ((exchange {} >>= fun _ => plainSteps t.plan t j : PreCommit G (PrepResult G)).sent (a :: b :: γ))[2]? =
      (PartySteps.sent (if t.receivers = ∅ then t.plan.engine t j else _) γ)[0]? := rfl
  rw [e, if_pos hn]
  cases γ <;> exact ⟨_, rfl, fun _ => rfl⟩

variable {t : Task G} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G} {N : ℕ} {w : World G}

theorem D_past_ne (hN : 3 ≤ N) : (D t T δ r N).past ≠ [] := fun h => by
  have := congrArg List.length h
  simp only [D, List.length_reverse, L_length, List.length_nil] at this; omega

theorem mate_runAt (hw : w.Sane Task.plan) (hN : 3 ≤ N) {j : Party G} (hj : runAt t T δ r N j ∈ w.runs) {d : Transcript G}
    (ht : d.task = t) (hs : (D t T δ r N).past <:+ d.past) : w.peerRun d j = some (runAt t T δ r N j) := by
  have := mate_of hw hj (by rw [runAt_dg]; exact D_past_ne hN) (d := d)
    (by rw [runAt_dg]; exact rid_suffix ht hs (D_past_ne hN))
  rwa [runAt_seat] at this

theorem log_long (hw : w.Sane Task.plan) (hN : 3 ≤ N) {j : Party G} (hj : runAt t T δ r N j ∈ w.runs) :
    3 ≤ (runAt t T δ r N j).log.length := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hj
  have := (hw.runs c _ hc).length
  simp only [runAt_dg, D, List.length_reverse, L_length] at this; omega

theorem told_runAt (hC : G.corrupt = ∅) (hn : t.receivers = ∅) (hw : w.Sane Task.plan) (hN : 3 ≤ N) {j : Party G}
    (hj : runAt t T δ r N j ∈ w.runs) (hT : w.tables.lookup (rid₀ t T δ r) = some T) (hk : t.slots = 0 := by first | rfl | assumption) :
    ∀ y ∈ (runAt t T δ r N j).log.reverse[2]?, y.2.toCoordinator = t.plan.roundingMessage t j (own' t T δ j) := by
  intro y hy
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hj
  have hs := (hw.runs c _ hc).sent
  have hlen : 2 ≤ (runAt t T δ r N j).transcript.gots.length := by
    simp only [runAt_dg, Transcript.gots, D, List.length_map, List.length_reverse, L_length]; omega
  obtain ⟨a, b, γ, e⟩ : ∃ a b γ, (runAt t T δ r N j).transcript.gots = a :: b :: γ := by
    match (runAt t T δ r N j).transcript.gots, hlen with
    | a :: b :: γ, _ => exact ⟨a, b, γ, rfl⟩
  obtain ⟨s, h2, hb⟩ := third_told hn j a b γ
  rw [e, steps, runAt_seat, runAt_dg, show (D t T δ r N).task = t from rfl] at hs
  rw [← hs, List.getElem?_map, Option.mem_def.1 hy] at h2
  obtain rfl : y.1 = s := Option.some.inj h2
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have ho : w.own (runAt t T δ r (n + 1) j) = own' t T δ j := by
    rw [← own_ge_two t T δ r hC (n := n + 1) (by omega) j]
    simp only [World.own, ownT, runAt_dg, D_rid, Option.bind_some, hT, Option.getD_some]
  rw [hw.seen _ hj y (List.mem_reverse.1 (List.mem_of_getElem? hy)), ho, hb]

theorem dy_zero (hC : G.corrupt = ∅) (hn : t.receivers = ∅) (hP : Plain T) (hw : w.Sane Task.plan) (hN : 3 ≤ N)
    (hj : ∀ j, runAt t T (fun _ => 0) r N j ∈ w.runs) (hT : w.tables.lookup (rid₀ t T (fun _ => 0) r) = some T)
    {d : Transcript G} (ht : d.task = t) (hs : (D t T (fun _ => 0) r N).past <:+ d.past) (n : ℕ)
    (hk : t.slots = 0 := by first | rfl | assumption) : dy w d n = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rw [mate_runAt hw hN (hj i) ht hs, Option.elim_some]
  cases h : (runAt t T (fun _ => 0) r N i).log.reverse[2]? with
  | none => rfl
  | some y => rw [Option.elim_some, told_runAt hC hn hw hN (hj i) hT hk y h, hP.field (t := t) i hk]; rfl
end MoulinMajority.Witness.More
