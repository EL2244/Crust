import MoulinMajority.Witness.OnBytes.HandStep
import MoulinMajority.Witness.PackedOnBytes.PassMachTable
import MoulinMajority.Witness.PackedOnBytes.ReachWMachArc
import MoulinMajority.Witness.PackedOnBytes.ReachWMachT
open MoulinMajority.ByteMove.PkWit.R5
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Mach
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit Plain namedOf machTab side drawnOf arc_late arc_draws arc_mapM arc_seq arc_lookup)
variable {T₁ T₂ : Table Tri} {b₂ : Fin 256} {v : Sit → Fin 4 → Stream} {g : Oracles} {h : Bytes → Dig} {l : Link Tri}
  (z : GameState Tri) (lo : (Lows kit).σ)

abbrev tl (T₁ T₂ : Table Tri) (b₂ : Fin 256) (l : Link Tri) : Table Tri := pickT T₁ T₂ b₂ (l.sid.getD 0 0)

theorem number_of (hn : l.task.receivers = ∅) (j : Sit) : l.task.number j = Tri.point j := by simp [Task.number, hn]
theorem part_of (hn : l.task.receivers = ∅) (j : Sit) : l.task.part j = le 1 (Tri.point j) := by simp [Task.part, hn, number_of hn]
theorem others_of (hn : l.task.receivers = ∅) (ho : l.task.parties = univ) {o : Sit} : o ∈ (l.task.partyList ++ l.task.receiverList).erase l.party ↔ o ≠ l.party := by
  have e : l.task.receiverList = [] := by simp [Task.receiverList, hn]
  rw [e, List.append_nil, List.Nodup.mem_erase_iff (l := l.task.partyList) (sort_nodup ..)]
  simp [Task.partyList, ho]

theorem arc_one2 (hP : R5.Plain (tl T₁ T₂ b₂ l)) (hn : l.task.receivers = ∅) (hr : l.sid.length = 64) {o : Sit}
    (hm : o ∈ l.task.partners l.party → lo.1.names.getD (l.runs o) [] = mark (l.sid :: (l.ends o).map l.task.part))
    (i j : Sit) (hq : o ∉ l.task.partners l.party → ∀ u, u ≠ .online → tl T₁ T₂ b₂ l i j u = 0) (u : Use) (b : Bool) :
    VWalk kit (machTab (streams2 T₁ T₂ b₂ v) g h) (z, lo)
      (if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] b)
        else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u b)) else pure 0)
      (fun n => side b (tl T₁ T₂ b₂ l i j u n)) (z, lo) := by
  by_cases hu : u = .online
  · rw [if_pos hu, hu, part_of hn, part_of hn, ← funext fun n => serve_pad T₁ T₂ b₂ i j l.sid b n hr]
    exact arc_late z lo _ _ _ b
  · rw [if_neg hu]
    by_cases hp : o ∈ l.task.partners l.party
    swap
    · rw [if_neg hp]
      have : (fun n => side b (tl T₁ T₂ b₂ l i j u n)) = (0 : Drawn) := by funext n; simp [side, hq hp u hu]
      rw [this]
      exact vwalk_ret kit _ _ _
    rw [if_pos hp, Link.streamId, number_of hn, number_of hn]
    have w := arc_draws z lo (machTab (streams2 T₁ T₂ b₂ v) g h) (l.runs o) (u, b, .ofNat _ (Tri.point i), .ofNat _ (Tri.point j))
    have hb : (lo.1.names.getD (l.runs o) []).getD 0 0 = l.sid.getD 0 0 := by rw [hm hp, mark_lead, lead_encode _ hr]
    have hl : (lo.1.names.getD (l.runs o) []).length = 64 := by rw [hm hp]; exact mark_length _
    cases e : StreamId.input (u, b, .ofNat _ (Tri.point i), .ofNat _ (Tri.point j)) with
    | some y =>
      rw [e] at w
      show VWalk _ _ _ _ (fun n => side b (pickT T₁ T₂ b₂ (l.sid.getD 0 0) i j u n)) _
      rw [← hb, ← funext fun n => serve_spot T₁ T₂ b₂ v i j u b _ hl y n e]
      exact w
    | none =>
      rw [e] at w
      have : (fun n => side b (tl T₁ T₂ b₂ l i j u n)) = (0 : Drawn) := by
        funext n
        cases u <;> cases b <;> first | exact absurd rfl hu | cases e
        simp [side, hP.2]
      rw [this]
      exact w

theorem arc_walk2 (hP : R5.Plain (tl T₁ T₂ b₂ l)) (hn : l.task.receivers = ∅) (hr : l.sid.length = 64) {o : Sit}
    (hm : o ∈ l.task.partners l.party → lo.1.names.getD (l.runs o) [] = mark (l.sid :: (l.ends o).map l.task.part))
    (i j : Sit) (hq : o ∉ l.task.partners l.party → ∀ u, u ≠ .online → tl T₁ T₂ b₂ l i j u = 0) :
    VWalk kit (machTab (streams2 T₁ T₂ b₂ v) g h) (z, lo) (l.streamsFor o i j) (tl T₁ T₂ b₂ l i j) (z, lo) := by
  unfold Link.streamsFor
  refine R5.machs_vwalk_bind _ (arc_mapM z lo _ _ (tl T₁ T₂ b₂ l i j) uses fun u _ => ?_) ?_
  · have e : tl T₁ T₂ b₂ l i j u = fun n => (((side false (tl T₁ T₂ b₂ l i j u n) : ℕ) : Moulin.Fp), ((side true (tl T₁ T₂ b₂ l i j u n) : ℕ) : Fq)) := by
      funext n
      simp [side]
    rw [e]
    exact arc_seq z lo _ _ (arc_one2 z lo hP hn hr hm i j hq u false) (arc_one2 z lo hP hn hr hm i j hq u true)
  · have e : (fun u => (uses.map (tl T₁ T₂ b₂ l i j)).getD (uses.idxOf u) 0) = tl T₁ T₂ b₂ l i j := by
      funext u
      have : uses.idxOf u < uses.length := List.idxOf_lt_length_iff.2 (by simp [uses])
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    rw [e]
    exact vwalk_ret kit _ _ _

theorem arc_all2 (hP : R5.Plain (tl T₁ T₂ b₂ l)) (hn : l.task.receivers = ∅) (ho : l.task.parties = univ) (hr : l.sid.length = 64) (h1 : l.n = 1)
    (hm : ∀ o ∈ l.task.partners l.party, lo.1.names.getD (l.runs o) [] = mark (l.sid :: (l.ends o).map l.task.part))
    (hq : ∀ o, o ≠ l.party → o ∉ l.task.partners l.party → ∀ u, u ≠ .online → tl T₁ T₂ b₂ l l.party o u = 0 ∧ tl T₁ T₂ b₂ l o l.party u = 0) :
    ∃ nl, VWalk kit (machTab (streams2 T₁ T₂ b₂ v) g h) (z, lo) (stepArcs l) nl (z, lo) ∧
      (fun i => nl.lookup i) = namedOf (tl T₁ T₂ b₂ l) l.party := by
  refine ⟨_, arc_mapM z lo _ _ (fun j => (j, tl T₁ T₂ b₂ l l.party j, tl T₁ T₂ b₂ l j l.party)) _ fun j hj => ?_, funext fun i => ?_⟩
  · have hoj := (others_of hn ho).1 (List.mem_filter.1 hj).1
    exact arc_seq z lo _ _ (arc_walk2 z lo hP hn hr (hm j) l.party j fun hp u hu => (hq j hoj hp u hu).1)
      (arc_walk2 z lo hP hn hr (hm j) j l.party fun hp u hu => (hq j hoj hp u hu).2)
  · rw [arc_lookup fun j => (tl T₁ T₂ b₂ l l.party j, tl T₁ T₂ b₂ l j l.party), namedOf]
    by_cases e : i = l.party <;> simp [others_of hn ho, e, h1]
end MoulinMajority.ByteMove.PkWit.Pass.Mach
