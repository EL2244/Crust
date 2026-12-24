-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.Set`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Mate
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {w w' : World G} {c c' : ℕ} {a b x : PrepRun G} {d : Transcript G} {j : Party G}

def TablesGrow (w w' : World G) : Prop :=
  w'.tables = w.tables ∨ ∃ I T, w.tables.lookup I = none ∧ w'.tables = (I, T) :: w.tables
theorem TablesGrow.refl (w : World G) : TablesGrow w w := .inl rfl
theorem TablesGrow.lookup (h : TablesGrow w w') {J : SessionId G} (hJ : (w.tables.lookup J).isSome) :
    w'.tables.lookup J = w.tables.lookup J := by
  rcases h with h | ⟨I, T, hI, h⟩
  · rw [h]
  · rw [h]
    have : J ≠ I := fun e => by rw [e, hI] at hJ; simp at hJ
    have hb : (J == I) = false := beq_eq_false_iff_ne.2 this
    simp [List.lookup, hb]
theorem TablesGrow.suffix (h : TablesGrow w w') : w.tables <:+ w'.tables := by
  rcases h with h | ⟨I, T, -, h⟩
  · rw [h]
  · rw [h]; exact List.suffix_cons _ _
theorem lookup_isSome_iff {β : Type} {l : List (SessionId G × β)} {J : SessionId G} : (l.lookup J).isSome ↔ J ∈ l.map (·.1) := by
  induction l with
  | nil => simp [List.lookup]
  | cons y l ih =>
    rcases y with ⟨I, T⟩
    by_cases e : J = I
    · subst e; simp [List.lookup]
    · have hb : (J == I) = false := beq_eq_false_iff_ne.2 e
      simp only [List.lookup, hb, List.map_cons, List.mem_cons, e, false_or]; exact ih
theorem TablesGrow.nodup (h : TablesGrow w w') (hn : (w.tables.map (·.1)).Nodup) : (w'.tables.map (·.1)).Nodup := by
  rcases h with h | ⟨I, T, hI, h⟩
  · rwa [h]
  · rw [h, List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, hn⟩
    have := lookup_isSome_iff.2 m; rw [hI] at this; simp at this
theorem idxOf?_isSome' {l : List (SessionId G)} {x : SessionId G} : (l.idxOf? x).isSome ↔ x ∈ l := by
  simp [List.idxOf?, List.findIdx?_isSome, List.any_eq_true]
theorem World.index_isSome_iff : (w.index d).isSome ↔ ∃ I, d.sid = some I ∧ (w.tables.lookup I).isSome := by
  unfold World.index
  rcases d.sid with _ | I
  · simp
  · simp only [Option.bind_some, idxOf?_isSome', lookup_isSome_iff, List.map_reverse, List.mem_reverse, Option.some.injEq,
      exists_eq_left']
theorem TablesGrow.index (h : TablesGrow w w') (hd : (w.index d).isSome) : (w'.index d).isSome := by
  obtain ⟨I, e, hI⟩ := World.index_isSome_iff.1 hd
  exact World.index_isSome_iff.2 ⟨I, e, by rw [h.lookup hI]; exact hI⟩
theorem TablesGrow.own (h : TablesGrow w w') (hx : ∀ I, x.transcript.sid = some I → (w.tables.lookup I).isSome) : w'.own x = w.own x := by
  simp only [World.own]
  rcases e : x.transcript.sid with _ | I
  · rfl
  · simp only [Option.bind_some, h.lookup (hx I e)]

structure Swap (w w' : World G) (c : ℕ) (a b : PrepRun G) : Prop where
  get : w.runs[c]? = some a
  runs : w'.runs = w.runs.set c b
  seat : b.party = a.party
  task : b.transcript.task = a.transcript.task
  rid : a.transcript.past ≠ [] → b.transcript.sid = a.transcript.sid
  tables : TablesGrow w w'
variable (h : Swap w w' c a b)
include h
theorem Swap.length : w'.runs.length = w.runs.length := by rw [h.runs, List.length_set]
theorem Swap.lt : c < w.runs.length := (List.getElem?_eq_some_iff.1 h.get).1
theorem Swap.get_self : w'.runs[c]? = some b := by rw [h.runs]; exact List.getElem?_set_self h.lt
theorem Swap.get_ne (hc : c' ≠ c) : w'.runs[c']? = w.runs[c']? := by rw [h.runs, List.getElem?_set_ne (Ne.symm hc)]
theorem Swap.get_iff : w'.runs[c']? = some x ↔ c' = c ∧ x = b ∨ c' ≠ c ∧ w.runs[c']? = some x := by
  by_cases e : c' = c
  · subst e; rw [h.get_self]; simp [eq_comm]
  · rw [h.get_ne e]; simp [e]
theorem Swap.named (hN : w.Named) (hb : ∀ r ∈ b.transcript.past.getLast?, r.nonces b.party = .inl c) : w'.Named := by
  intro c' x hx
  rcases h.get_iff.1 hx with ⟨rfl, rfl⟩ | ⟨hc, hx⟩
  · exact ⟨by rw [h.task, h.seat]; exact (hN _ a h.get).1, hb⟩
  · exact hN c' x hx
theorem Swap.mate_named (hN : w.Named) (hN' : w'.Named) (hr : b.transcript.sid = a.transcript.sid) (hn : b.own.1.named = a.own.1.named)
    (d : Transcript G) (j : Party G) : (w'.peerRun d j).map (·.own.1.named) = (w.peerRun d j).map (·.own.1.named) := by
  rcases e : w.peerRun d j with _ | m
  · rw [(mate_none hN').2]
    intro y hy hs hry
    obtain ⟨c'', hc''⟩ := List.mem_iff_getElem?.1 hy
    rcases h.get_iff.1 hc'' with ⟨-, rfl⟩ | ⟨-, hy'⟩
    · intro he; exact (mate_none hN).1 e a (List.mem_of_getElem? h.get) (h.seat ▸ hs) (hr ▸ hry) (hr ▸ he)
    · exact (mate_none hN).1 e y (List.mem_of_getElem? hy') hs hry
  · obtain ⟨hm, hs, hry, he⟩ := (mate_iff hN).1 e
    obtain ⟨c'', hc''⟩ := List.mem_iff_getElem?.1 hm
    by_cases q : c'' = c
    · subst q; rw [h.get] at hc''; cases hc''
      rw [(mate_iff hN').2 ⟨List.mem_of_getElem? h.get_self, h.seat.trans hs, hr ▸ hry, hr.trans he⟩]
      simp [hn]
    · rw [(mate_iff hN').2 ⟨List.mem_of_getElem? (by rw [h.get_ne q]; exact hc''), hs, hry, he⟩]
theorem Swap.apart (hN : w.Named) (hN' : w'.Named) (hr : b.transcript.sid = a.transcript.sid) (hn : b.own.1.named = a.own.1.named)
    (y : PrepRun G) (j : Party G) : w'.KeysDiffer y j ↔ w.KeysDiffer y j := by
  have := h.mate_named hN hN' hr hn y.transcript j
  unfold World.KeysDiffer
  constructor <;> rintro (q | ⟨m, hm, q⟩)
  · exact .inl q
  · right
    have : (w.peerRun y.transcript j).map (·.own.1.named) = some m.own.1.named := by rw [← this, hm]; rfl
    obtain ⟨m', hm', e⟩ := Option.map_eq_some_iff.1 this
    exact ⟨m', hm', by rw [e]; exact q⟩
  · exact .inl q
  · right
    have : (w'.peerRun y.transcript j).map (·.own.1.named) = some m.own.1.named := by rw [this, hm]; rfl
    obtain ⟨m', hm', e⟩ := Option.map_eq_some_iff.1 this
    exact ⟨m', hm', by rw [e]; exact q⟩
end MoulinMajority.Adaptive
