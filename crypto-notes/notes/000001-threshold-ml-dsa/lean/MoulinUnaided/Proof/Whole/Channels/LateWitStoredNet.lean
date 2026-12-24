import MoulinUnaided.Proof.Whole.Channels.LateFullPost
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredNetBase
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredPlan
open MoulinUnaided.Box MoulinUnaided.Whole.BaseLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.DigestLayer (Hold Book)
open MoulinUnaided.Whole.Pairwise.Path (walk_keyed)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N}
  {cs : List (Common (E G))} {L : List (Item G)} {X : Board k} {c : ℕ} {j : MoulinUnaided.Box.Party G}

theorem views : Views (W := W G) (side k.pk) view :=
  ⟨⟨_, rfl⟩, (side_lawful idle k.pk).look⟩
theorem parts_len (a : Hold (E G) (Item G)) : (a.chain k.A (stack k idle)).2.length = a.after.length + a.d.2.length := by
  have p (l : List (MoulinUnaided.Whole.DigestLayer.Part (E G) (Item G) × Option Piece)) : (links k.A (stack k idle) a.rid.1 a.d.1 l).length = l.length := by
    induction l with | nil => rfl | cons _ _ ih => exact congrArg (· + 1) ih
  have q (l : List (Common (E G))) : (before (It := Item G) a.d.1 a.rid a.old l).length = l.length := by
    induction l with | nil => rfl | cons _ _ ih => exact congrArg (· + 1) ih
  exact (p _).trans (by rw [Hold.parts, List.length_append, List.length_map, q])
theorem suffix_same {β : Type} {a b l : List β} (h : a <:+ l) (h' : b <:+ l) (e : a.length = b.length) : a = b :=
  (List.suffix_of_suffix_length_le h h' e.le).eq_of_length e
theorem beyondClean : BeyondClean := fun G k ρ₀ dr sl cs L X h => by
  rintro (l | ⟨y, -, l⟩ | ⟨a, ha, a', ha', e, l⟩ | ⟨y, hy, z, hz, -, l⟩)
  · refine l ?_
    rw [h.runs, List.map_map]
    exact (Enter.seats_nodup (task ρ₀)).map fun _ _ e => congrArg Prod.fst e
  · exact absurd (h.gates.2 ▸ l : _ ∈ []) List.not_mem_nil
  · have n := (parts_len a).symm.trans ((congrArg (·.2.length) e).trans (parts_len a'))
    obtain rfl : a = a' := by
      rcases h.held a ha with ⟨ds, s, rfl⟩ | ⟨M, s, rfl⟩ <;> rcases h.held a' ha' with ⟨es, s', rfl⟩ | ⟨M', s', rfl⟩ <;>
        simp only [hold, after, past, List.length_append, List.length_map, List.length_nil, List.length_singleton] at n
      · rw [suffix_same s s' (by omega)]
      · have := s.length_le; omega
      · have := s'.length_le; omega
      · rw [suffix_same s s' (by omega)]
    exact l ⟨by split <;> rfl, rfl⟩
  · obtain ⟨M, s, n, e⟩ := h.names y hy
    obtain ⟨M', s', n', e'⟩ := h.names z hz
    obtain rfl := suffix_same s s' (n.trans n'.symm)
    exact l (by rw [e, e'])
theorem Beyond.through (h : Beyond k ρ₀ dr sl cs L X) (hc : (seatsOf ρ₀)[c]? = some j) {v : View (E G) (Item G)}
    (hv : v.runs = MoulinUnaided.Whole.LatticeCommit.seenOf X.w) : X.b.through v 0 j = some (c, began k ρ₀ j, (task ρ₀, cs), hold k ρ₀ cs) := by
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  have run (c' : ℕ) : X.b.runs[c']? = ((seatsOf ρ₀)[c']?).map (began k ρ₀) := by rw [h.runs, List.getElem?_map]
  have f : (List.range X.b.runs.length).find? (fun c => X.b.rid c = some (hold k ρ₀ cs).rid ∧ ∃ y ∈ X.b.runs[c]?, y.seat = j) = some c := by
    refine List.find?_range_eq_some.2 ⟨decide_eq_true ⟨((h.rids c).1.trans (h.rids c).2).trans (if_pos lt), _, by rw [run, hc]; rfl, rfl⟩,
      List.mem_range.2 (by rw [h.runs, List.length_map]; exact lt), fun c' l => ?_⟩
    rw [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    rintro ⟨-, y, hy, e⟩
    rw [Option.mem_def, run] at hy
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact Enter.seat_ne hc hi l.ne e
  have s : X.b.sees v c = some (began k ρ₀ j, (task ρ₀, cs), none) := by
    simp [Book.sees, run, hc, hv, h.world.2 c j hc, began, Option.filter]
  simp only [Book.through, h.gates.1, List.getElem?_cons_zero, Option.bind_some]
  erw [f]
  simp [s, Option.filter, h.met c lt]
theorem later_stored (hj : j ∈ (task (G := G) ρ₀).old) {n e} (h : later (task (G := G) ρ₀) j n = some e) : e = .stored ↔ n = 7 := by
  unfold later at h
  rw [if_neg (not_not.2 hj)] at h
  split at h <;> cases h <;> simp_all
end Moulin.Proof.Late.Wit
