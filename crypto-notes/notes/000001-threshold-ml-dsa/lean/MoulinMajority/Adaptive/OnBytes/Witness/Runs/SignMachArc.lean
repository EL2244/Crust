import MoulinMajority.Adaptive.OnBytes.Witness.Runs.SignPlan
import MoulinMajority.Adaptive.OnBytes.Witness.Run.MachArc
import MoulinMajority.Witness.SigningOnBytes.MachTable
/-! # The vault at a table with marked run keys -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs.Sign
open Classical Finset Function Shared.Games Common Moulin.Proof
open MoulinMajority.Adaptive.Witness (three three_members spent Blind)
open MoulinMajority.ByteMove.Run (Tri Sit Streams Plain side namedOf drawnOf Nice)
open MoulinMajority.Adaptive.OnBytes.Witness.Run
open Moulin.Proof.Box (Ora X)
open MoulinMajority.ByteMove.Run.Sign (mark)
open MoulinMajority.ByteMove.Run.Sign.Mach (pickT streams2 gs2 serve_pad serve_spot mark_lead mark_length lead_encode gs2_dither zero_streams)
variable {T₁ T₂ : MoulinMajority.Table Tri} {b₂ : Fin 256} {v : Sit → Fin 4 → Stream} {g : MoulinMajority.Oracles} {h : Bytes → Dig} {l : Link three}
  (z : Stand three) (lo : (Lows kit).σ)

abbrev tl (T₁ T₂ : MoulinMajority.Table Tri) (b₂ : Fin 256) (l : Link three) : MoulinMajority.Table Tri := pickT T₁ T₂ b₂ (l.sid.getD 0 0)
theorem number_of (hn : l.task.receivers = ∅) (j : Party three) : l.task.number j = three.point j := by rw [Task.number, hn, if_neg (notMem_empty _)]
theorem part_of (hn : l.task.receivers = ∅) (j : Party three) : l.task.part j = le 1 (three.point j) := by rw [Task.part, if_pos hn, number_of hn]
theorem others_of (hn : l.task.receivers = ∅) (ho : l.task.parties = univ) {o : Party three} : o ∈ l.others ↔ o ≠ l.party := by
  have e : l.task.receiverList = [] := by simp [Task.receiverList, hn]
  rw [Link.others, e, List.append_nil, List.Nodup.mem_erase_iff (l := l.task.partyList) (sort_nodup ..)]
  simp [Task.partyList, ho]
section
variable (hP : Plain (tl T₁ T₂ b₂ l)) (hn : l.task.receivers = ∅) (hr : l.sid.length = 64)
include hP hn hr
theorem arc_one2 {o : Party three} (hp : o ∈ l.task.partners l.party) {ys} (hm : lo.1.names.getD (l.runs o) [] = mark (l.sid :: ys))
    (i j : Party three) (u : Use) (b : Bool) : VWalk kit (machTab (streams2 T₁ T₂ b₂ v) g h) (z, lo)
      (if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] b)
        else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u b)) else pure 0)
      (fun n => side b (tl T₁ T₂ b₂ l i j u.down n)) (z, lo) := by
  by_cases hu : u = .online
  · rw [if_pos hu, hu, part_of hn, part_of hn,
      show (fun n => side b (tl T₁ T₂ b₂ l i j Use.online.down n)) = _ from (funext fun n => serve_pad T₁ T₂ b₂ i j l.sid b n hr).symm]
    exact arc_late (S := streams2 T₁ T₂ b₂ v) z lo _ _ b
  · rw [if_neg hu, if_pos hp]
    unfold Link.streamId
    rw [number_of hn, number_of hn]
    have w := arc_draws (S := streams2 T₁ T₂ b₂ v) (g := g) (h := h) z lo (l.runs o) (u, b, .ofNat _ (three.point i), .ofNat _ (three.point j))
    have hb : (lo.1.names.getD (l.runs o) []).getD 0 0 = l.sid.getD 0 0 := by rw [hm, mark_lead, lead_encode _ hr]
    have hl : (lo.1.names.getD (l.runs o) []).length = 64 := by rw [hm]; exact mark_length _
    cases e : StreamId.input (u, b, .ofNat _ (three.point i), .ofNat _ (three.point j)) with
    | some y =>
      rw [e] at w
      show VWalk _ _ _ _ (fun n => side b (pickT T₁ T₂ b₂ (l.sid.getD 0 0) i j u.down n)) _
      rw [← hb, show (fun n => side b (pickT T₁ T₂ b₂ ((lo.1.names.getD (l.runs o) []).getD 0 0) i j u.down n)) = _ from
        (funext fun n => serve_spot T₁ T₂ b₂ v i j u.down b _ hl y n ((input_down ..).symm.trans e)).symm]
      exact w
    | none =>
      rw [e] at w
      have : (fun n => side b (tl T₁ T₂ b₂ l i j u.down n)) = (0 : Drawn) := by
        funext n
        cases u <;> cases b <;> first | exact absurd rfl hu | cases e
        exact (congrArg ZMod.val (hP.2 i j _ n)).trans ZMod.val_zero
      rw [this]
      exact w
theorem arc_walk2 {o : Party three} (hp : o ∈ l.task.partners l.party) {ys} (hm : lo.1.names.getD (l.runs o) [] = mark (l.sid :: ys)) (i j : Party three) :
    VWalk kit (machTab (streams2 T₁ T₂ b₂ v) g h) (z, lo) (l.streamsFor o i j) (fun u => tl T₁ T₂ b₂ l i j u.down) (z, lo) := by
  unfold Link.streamsFor
  refine vw_bind (arc_mapM z lo _ _ (fun u => tl T₁ T₂ b₂ l i j u.down) uses fun u _ => ?_) ?_
  · have e : tl T₁ T₂ b₂ l i j u.down = fun n => (((side false (tl T₁ T₂ b₂ l i j u.down n) : ℕ) : Moulin.Fp), ((side true (tl T₁ T₂ b₂ l i j u.down n) : ℕ) : Fq)) := by
      funext n
      simp [side]
    rw [e]
    exact arc_seq z lo _ _ (arc_one2 (g := g) (h := h) z lo hP hn hr hp hm i j u false) (arc_one2 (g := g) (h := h) z lo hP hn hr hp hm i j u true)
  · have e : (fun u => (uses.map fun u : Use => tl T₁ T₂ b₂ l i j u.down).getD (uses.idxOf u) 0) = fun u => tl T₁ T₂ b₂ l i j u.down := by
      funext u
      have : uses.idxOf u < uses.length := List.idxOf_lt_length_iff.2 (by simp [uses])
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    rw [e]
    exact vwalk_ret kit _ _ _
theorem arc_all2 (ho : l.task.parties = univ) (h1 : l.n = 1) (hp : ∀ o, o ≠ l.party → o ∈ l.task.partners l.party ∧
    ∃ ys, lo.1.names.getD (l.runs o) [] = mark (l.sid :: ys)) : ∃ nl,
    VWalk kit (machTab (streams2 T₁ T₂ b₂ v) g h) (z, lo) (stepArcs l) nl (z, lo) ∧
      (fun i => nl.lookup i) = fun i => (namedOf (tl T₁ T₂ b₂ l) l.party i).map upPair := by
  refine ⟨_, arc_mapM z lo _ _ (fun j => (j, upPair (tl T₁ T₂ b₂ l l.party j, tl T₁ T₂ b₂ l j l.party))) _ fun j hj => ?_, funext fun i => ?_⟩
  · obtain ⟨a, ys, b⟩ := hp j ((others_of hn ho).1 (List.mem_filter.1 hj).1)
    exact arc_seq z lo _ _ (arc_walk2 z lo hP hn hr a b _ _) (arc_walk2 z lo hP hn hr a b _ _)
  · refine (arc_lookup (fun j : Party three => upPair (tl T₁ T₂ b₂ l l.party j, tl T₁ T₂ b₂ l j l.party)) i _).trans ?_
    show _ = Option.map upPair (if i = l.party then none else _)
    by_cases e : i = l.party <;> simp [others_of hn ho, e, h1]
end
theorem arc_none (tab : Tab kit) (hn : l.n ≠ 1) : VWalk kit tab (z, lo) (stepArcs l) [] (z, lo) := by
  unfold stepArcs
  simp only [hn, false_and, decide_false, List.filter_false]
  exact vwalk_ret kit _ _ _
set_option maxHeartbeats 4000000 in
theorem dith_point (n : ℕ) (y : List Bytes) : VWalk kit (machTab (streams2 T₁ T₂ b₂ v) g h) (z, lo) (safely (.dither n y (Tri.roundingRow 0))) 0 (z, lo) := by
  refine Gives.walk (x := .dither n y (Tri.roundingRow 0)) ((PMF.mem_support_pure_iff _ _).2 ?_) z
  have e (j : Fin 8) := gs2_dither T₁ T₂ b₂ v (lo.1.names.getD n [] :: y) j
  refine Prod.ext (Prod.ext (zero_streams.choose_spec.symm.trans (congrArg (fun s => MoulinMajority.ditherOf (Tri.roundingRow 0) (Moulin.Engine.nth s))
    (funext fun j => ?_))) rfl) rfl
  refine (e j).symm.trans ?_
  fin_cases j <;> rfl
theorem vault_two (r p e) (he : l.runBelow = .inl e) (hn : l.n = 2) (hw : l.wide = none) : Vault.answer false (.step l r p) = stepArcs l >>= fun nl =>
    (l.seeds.zipIdx.mapM fun x => safely (.dither x.1 (l.dither x.2) l.task.roundingRow)) >>= fun d =>
      bare (.reply e r { p with named := (nl.lookup ·) } (d.getD · 0) 0) := by
  simp only [Vault.answer, he, Sum.elim_inl]
  refine congrArg _ (funext fun nl => ?_)
  rw [if_pos ⟨hn, by simp⟩, hw]
theorem arc_audit {S : Streams} (l : Link three) (b : Message three) : VWalk kit (machTab S g h) (z, lo) (Vault.answer false (.audit l b))
    (((l.audited.sort (· ≤ ·)).map fun c => lo.1.names.getD (l.seeds.getD c 0) []).flatten) (z, lo) := by
  refine vw_map _ (arc_mapM z lo _ _ _ _ fun c _ => ?_)
  exact Gives.walk (x := .disclose _ _) ((PMF.mem_support_pure_iff _ _).2 rfl) z
end MoulinMajority.Adaptive.OnBytes.Witness.Runs.Sign
