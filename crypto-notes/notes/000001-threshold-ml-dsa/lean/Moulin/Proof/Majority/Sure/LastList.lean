import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.End.AimFlow
import Moulin.Proof.Majority.Link.FirmSpec
import Moulin.Proof.Majority.Roster.FlatBookBase
import Moulin.Proof.Majority.Roster.FlatPlanGates
import Moulin.Proof.Majority.Roster.FlatUpBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Pairwise.Prf
noncomputable section
namespace MoulinUnaided.Whole.StrongWin.Flat
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open Moulin.Engine (Task)
open MoulinUnaided.Whole.Marking
open Moulin.Proof.FirmUp (Book Entry taken)
open Moulin.Proof.Real.Firm (adds Sent)
variable {G : Setup} {m m' : Marks G} {e e' : Entry} {l l' : Book} {c r r' : ℕ}

structure Match (m : Marks G) (e e' : Entry) : Prop where
  wave : ∃ r g, m.waves[e.c]? = some (true, r) ∧ m.gates[r]? = some g ∧ e.of = g.key ∧ e'.of = g.own
  place : e'.c = rank (m.waves.map (·.1)) e.c
  same : e'.i = e.i ∧ e'.row = e.row ∧ e'.A = e.A ∧ e'.mu = e.mu ∧ e'.m = e.m ∧ e'.wt = e.wt
  mark : e'.counted → e.counted
def Lists (m : Marks G) (l l' : Book) : Prop := ∀ e' ∈ l', ∃ e ∈ l, Match m e e'
def Grows (m m' : Marks G) : Prop := m.waves <+: m'.waves ∧ m.gates <+: m'.gates
theorem prefix_at {β : Type} {l l' : List β} {a} (h : l <+: l') (e : l[c]? = some a) : l'[c]? = some a := by
  obtain ⟨k, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem Match.grow (h : Match m e e') (k : Grows m m') : Match m' e e' := by
  obtain ⟨r, g, h1, h2, h3⟩ := h.wave
  refine ⟨⟨r, g, prefix_at k.1 h1, prefix_at k.2 h2, h3⟩, h.place.trans ?_, h.same, h.mark⟩
  obtain ⟨⟨w, e⟩, -⟩ := k
  have lt := (List.getElem?_eq_some_iff.1 h1).1
  simp only [rank, ← e, List.map_append, List.getD_eq_getElem?_getD]
  rw [List.take_append_of_le_length (by simpa using lt.le), List.getElem?_append_left (by simpa using lt)]
theorem rank_inj {l : List Bool} {c c' : ℕ} (h : l[c]? = some true) (h' : l[c']? = some true) (e : rank l c = rank l c') : c = c' := by
  have key {c} (h : l[c]? = some true) : (l.zipIdx.filterMap fun y => if y.1 then some y.2 else none)[rank l c]? = some c := by
    have := getElem?_rank (l := l.zipIdx) (f := fun y => if y.1 then some y.2 else none) (side := (·.1)) (s := true)
      (fun a _ => by cases a.1 <;> simp) (c := c) (a := (true, c)) (by simp [List.getElem?_zipIdx, h]) rfl
    simpa [List.zipIdx_map_fst] using this
  exact Option.some.inj ((key h).symm.trans (e ▸ key h'))
theorem Lists.left (h : Lists m l l') (y : Join.Ask G) (s : State G) : Lists m (adds y s l) l' := fun e' he => by
  obtain ⟨e, hm, k⟩ := h e' he
  unfold adds
  split
  · split
    · split
      exacts [⟨e, List.mem_append_left _ hm, k⟩, ⟨e, hm, k⟩]
    · exact ⟨e, hm, k⟩
  · split
    · split
      · split_ifs
        · refine ⟨_, List.mem_map_of_mem hm, ?_⟩
          split_ifs
          exacts [⟨k.wave, k.place, k.same, fun _ => rfl⟩, k]
        · exact ⟨e, hm, k⟩
      · exact ⟨e, hm, k⟩
    · exact ⟨e, hm, k⟩
  · exact ⟨e, hm, k⟩
end MoulinUnaided.Whole.StrongWin.Flat
