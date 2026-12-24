-- Counterpart under static corruption: `MoulinMajority.Proof.PostReplyBase`.
import MoulinMajority.Adaptive.Static.Proof.PostReplyC
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.Check (setBack setBack_cons)
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {k : ℕ}

theorem post_lookup_isSome_iff {l : List (SessionId G × Table G)} {I : SessionId G} : (l.lookup I).isSome ↔ I ∈ l.map (·.1) := by
  refine ⟨fun h => ?_, lookup_isSome_of_mem⟩
  induction l with
  | nil => simp [List.lookup] at h
  | cons x l ih =>
    obtain ⟨x1, x2⟩ := x
    by_cases e : I = x1
    · subst e; simp
    · have : (I == x1) = false := by simpa using e
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)
theorem put_lookup_isSome (ω : Draw G) (I : SessionId G) : ((w.put k ω).tables.lookup I).isSome ↔ (w.tables.lookup I).isSome := by
  rw [post_lookup_isSome_iff, post_lookup_isSome_iff, put_keys]
variable (w k)
def World.drawnAt (I : SessionId G) (T : Table G) : World G := if (w.tables.lookup I).isSome then w else { w with tables := (I, T) :: w.tables }
def World.tableFor (I : SessionId G) (ω : Draw G) (T : Table G) : Table G :=
  if (w.tables.lookup I).isSome = false ∧ w.tables.length = k then ω.1 else T
variable {w k}
theorem drawnAt_runs (I : SessionId G) (T : Table G) : (w.drawnAt I T).runs = w.runs := by unfold World.drawnAt; split_ifs <;> rfl
theorem drawnAt_keys (I : SessionId G) (T T' : Table G) : (w.drawnAt I T).tables.map (·.1) = (w.drawnAt I T').tables.map (·.1) := by
  unfold World.drawnAt; split_ifs <;> rfl
theorem drawnAt_put (hw : w.Tidy ρ) (I : SessionId G) (ω : Draw G) (T : Table G) :
    (w.drawnAt I T).put k ω = (w.put k ω).drawnAt I (w.tableFor k I ω T) := by
  unfold World.drawnAt
  rw [if_congr (put_lookup_isSome ω I) rfl rfl]
  by_cases hl : (w.tables.lookup I).isSome
  · rw [if_pos hl, if_pos hl]
  · rw [if_neg hl, if_neg hl]
    have hI : I ∉ w.tables.map (·.1) := fun m => hl (post_lookup_isSome_iff.2 m)
    show World.mk _ _ _ _ = World.mk _ _ _ _
    congr 1
    · refine List.map_congr_left fun b hb => ?_
      have hr : b.transcript.sid ≠ some I := by
        intro e
        obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 hb
        have hp : b.transcript.past ≠ [] := by
          intro h0; simp [Transcript.sid, h0] at e
        have := ((hw.runs c' b hc').mate hp).2
        rw [World.index, e, Option.bind_some] at this
        have hnone : (w.tables.reverse.map (·.1)).idxOf? I = none := by
          simp only [List.idxOf?, List.findIdx?_eq_none_iff, List.map_reverse, List.mem_reverse, beq_eq_false_iff_ne]
          exact fun x m e' => hI (e' ▸ m)
        rw [hnone] at this; cases this
      have hix : ({ w with tables := (I, T) :: w.tables } : World G).index b.transcript = w.index b.transcript := by
        unfold World.index
        cases e : b.transcript.sid with
        | none => rfl
        | some R =>
          have ne : R ≠ I := fun t => hr (t ▸ e)
          simp only [Option.bind_some, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.idxOf?,
            List.findIdx?_append, List.findIdx?_cons, List.findIdx?_nil, beq_iff_eq]
          simp [ne.symm]
      simp only [hix]
    · show setBack ((I, _) :: w.tables) k ω.1 = (I, _) :: setBack w.tables k ω.1
      rw [setBack_cons]
      unfold World.tableFor
      by_cases hk : k = w.tables.length
      · simp [hk, hl]
      · have hk' : ¬ w.tables.length = k := fun e => hk e.symm
        simp [hk, hk']
theorem index_keys {w' : World G} (h : w.tables.map (·.1) = w'.tables.map (·.1)) (d : Transcript G) : w.index d = w'.index d := by
  simp only [World.index, List.map_reverse, h]
theorem own_tables {w' : World G} (h : w.tables = w'.tables) (x : PrepRun G) : w.own x = w'.own x := by simp only [World.own, h]
theorem own_parts {x y : PrepRun G} (hs : x.party = y.party) (hd : x.transcript = y.transcript) (h1 : x.own.1.named = y.own.1.named)
    (h2 : x.own.1.received = y.own.1.received) (h3 : x.own.2 = y.own.2) : w.own x = w.own y := by
  simp only [World.own, hs, hd, h1, h2, h3]
end MoulinMajority.Adaptive
