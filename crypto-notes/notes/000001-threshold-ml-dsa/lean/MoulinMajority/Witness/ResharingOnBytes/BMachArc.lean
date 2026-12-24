import MoulinMajority.Witness.OnBytes.HandSec
import MoulinMajority.Witness.ResharingOnBytes.BMachTable
import MoulinMajority.Witness.ResharingOnBytes.MSStop2
import MoulinMajority.Witness.ResharingOnBytes.MT
noncomputable section
namespace MoulinMajority.ByteMove.Hand.Mach
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.Hand (Tri Sit kit machTab side machs_vwalk_bind Plain namedOf act tK tH)
variable {T : Table Tri} {b₂ : Fin 256} {v : Sit → Fin 4 → Stream} {g : Oracles} {h : Bytes → Dig} {l : Link Tri}
  (z : GameState Tri) (lo : (Lows kit).σ)

theorem arc_mapM {α β : Type} (tab : Wit.Tab kit) (f : α → Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) β) (d : α → β) :
    ∀ L : List α, (∀ a ∈ L, VWalk kit tab (z, lo) (f a) (d a) (z, lo)) → VWalk kit tab (z, lo) (L.mapM f) (L.map d) (z, lo)
  | [], _ => vwalk_ret kit tab _ _
  | a :: L, hf => by
    rw [List.mapM_cons]
    exact machs_vwalk_bind tab (hf a (List.mem_cons_self ..))
      (machs_vwalk_bind tab (arc_mapM tab f d L fun b hb => hf b (List.mem_cons_of_mem _ hb)) (vwalk_ret kit tab _ _))

theorem arc_seq {α β γ : Type} (tab : Wit.Tab kit) (f : α → β → γ) {p : Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) α}
    {p' : Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) β} {a b} (ha : VWalk kit tab (z, lo) p a (z, lo))
    (hb : VWalk kit tab (z, lo) p' b (z, lo)) : VWalk kit tab (z, lo) (f <$> p <*> p') (f a b) (z, lo) := by
  rw [seq_eq_bind_map]
  exact machs_vwalk_bind tab (machs_vwalk_map tab f ha) (machs_vwalk_map tab _ hb)

def drawnOf (b : Bool) (u : Stream) : Drawn := fun i => u.draw (modulus b) i

theorem arc_late (tab : Wit.Tab kit) (n : ℕ) (y : List Bytes) (b : Bool) : VWalk kit tab (z, lo) (safely (.onlinePad n y b))
    (drawnOf b (prfV kit tab (lo.1.pairs.getD n []) "pad" (y ++ [le 8 (modulus b)]))) (z, lo) := by
  refine (PMF.mem_support_pure_iff _ _).2 ?_
  dsimp only [drawnOf, prfV, funAt, Function.comp]
  rfl

theorem arc_draws (tab : Wit.Tab kit) (n : ℕ) (x : StreamId) : VWalk kit tab (z, lo) (safely (.draws n x))
    (x.input.elim 0 fun y => drawnOf x.2.1 (gV kit tab y.1 (lo.1.names.getD n [] :: y.2))) (z, lo) := by
  obtain ⟨u, b, i, j⟩ := x
  cases u <;> cases b <;> refine (PMF.mem_support_pure_iff _ _).2 ?_ <;>
    dsimp only [drawnOf, gV, funAt, Function.comp, StreamId.input, Option.elim] <;> rfl

theorem arc_lookup {β : Type} (f : Sit → β) (i : Sit) : ∀ L : List Sit,
    (L.map fun j => (j, f j)).lookup i = if i ∈ L then some (f i) else none
  | [] => by simp
  | a :: L => by
    by_cases e : i = a
    · simp [e]
    · simp [List.lookup_cons, beq_false_of_ne e, arc_lookup f i L, e]

theorem on_zero_iff (j : Sit) : j ∈ Tri.members 0 ↔ j.val < 3 := by
  simp only [Setup.members, mem_filter, mem_univ, true_and]; show j.val / 3 = 0 ↔ _; omega
theorem e3_of {j : Sit} (hj : j ∈ Tri.members 0) : e3 ⟨j.val, (on_zero_iff j).1 hj⟩ = j := rfl
theorem point_e3 (a : Fin 3) : Tri.point (e3 a) = a.val + 1 := by
  show a.val % 3 + 1 = _; have := a.2; omega
theorem act_tK : act tK = Tri.members 0 := by simp [act, Task.parties, Task.receivers]
theorem part_tK (a : Fin 3) : tK.part (e3 a) = le 1 (a.val + 1) := by simp [Task.part, Task.number, Task.receivers, point_e3]
theorem number_tK (a : Fin 3) : tK.number (e3 a) = a.val + 1 := by simp [Task.number, Task.receivers, point_e3]
theorem others_tK {j o : Sit} : o ∈ (tK.partyList ++ tK.receiverList).erase j ↔ o ∈ Tri.members 0 ∧ o ≠ j := by
  have e : tK.receiverList = [] := by simp [Task.receiverList, Task.receivers]
  rw [e, List.append_nil, List.Nodup.mem_erase_iff (l := tK.partyList) (sort_nodup ..)]
  simp [Task.partyList, Task.parties, and_comm]
theorem partners_tK {j : Sit} (hj : j ∈ Tri.members 0) {o : Sit} (ho : o ∈ (tK.partyList ++ tK.receiverList).erase j) : o ∈ tK.partners j := by
  have d : tK.dealers = tK.partyList := by
    show (tK.partyList).take (2 * tK.f + 1) = tK.partyList
    exact List.take_of_length_le (by simp [Task.partyList, Task.parties, Task.f, Setup.f, Tri, trio]; decide)
  rw [Task.partners, if_pos (.inl (by rw [d]; simpa [Task.partyList, Task.parties] using hj))]; exact ho
theorem act_tH (key : KeyInfo) : act (tH key) = univ := by
  ext j; simp only [act, Task.parties, Task.receivers, mem_union, mem_univ, iff_true, on_zero_iff]
  simp only [Setup.members, mem_filter, mem_univ, true_and]; show j.val < 3 ∨ j.val / 3 = 1; have := j.2; simp only [Tri, trio] at this; omega
theorem others_tH (key : KeyInfo) {j o : Sit} : o ∈ ((tH key).partyList ++ (tH key).receiverList).erase j ↔ o ≠ j := by
  have nd : ((tH key).partyList ++ (tH key).receiverList).Nodup := by
    refine List.Nodup.append (sort_nodup ..) (sort_nodup ..) ?_
    intro a ma mb
    simp only [Task.partyList, Task.receiverList, Task.parties, Task.receivers, mem_sort, Setup.members, mem_filter, mem_univ, true_and] at ma mb
    rw [ma] at mb; cases mb
  rw [List.Nodup.mem_erase_iff nd]
  have : o ∈ (tH key).partyList ++ (tH key).receiverList := by
    have := (act_tH key).symm ▸ mem_univ o
    simpa [Task.partyList, Task.receiverList, act] using this
  simp [this]

theorem arc_k (hP : Plain tK T) (hr : l.sid.length = 64) (hb : l.sid.getD 0 0 ≠ b₂) (ht : l.task = tK) {o : Sit} (hp : o ∈ l.task.partners l.party)
    (hm : lo.1.names.getD (l.runs o) [] = mark (l.sid :: (l.ends o).map l.task.part)) (a c : Fin 3) (u : Use) (b : Bool) :
    VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo)
      (if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part (e3 a), l.task.part (e3 c)] b)
        else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId (e3 a) (e3 c) u b)) else pure 0)
      (fun n => side b (T (e3 a) (e3 c) u n)) (z, lo) := by
  by_cases hu : u = .online
  · rw [if_pos hu, hu, ht, part_tK, part_tK, ← funext fun n => serve_pad T b₂ a c l.sid b n hr hb]
    exact arc_late z lo _ _ _ b
  · rw [if_neg hu, if_pos hp, Link.streamId, ht, number_tK, number_tK]
    have w := arc_draws z lo (machTab (streams2 T b₂ v) g h) (l.runs o) (u, b, .ofNat _ (a.val + 1), .ofNat _ (c.val + 1))
    have hb' : (lo.1.names.getD (l.runs o) []).getD 0 0 ≠ b₂ := by rw [hm, mark_lead, lead_encode _ hr]; exact hb
    have hl : (lo.1.names.getD (l.runs o) []).length = 64 := by rw [hm]; exact mark_length _
    cases e : StreamId.input (u, b, .ofNat _ (a.val + 1), .ofNat _ (c.val + 1)) with
    | some y =>
      rw [e] at w
      rw [← funext fun n => serve_spot T b₂ v a c u b _ hl hb' y n e]
      exact w
    | none =>
      rw [e] at w
      have : (fun n => side b (T (e3 a) (e3 c) u n)) = (0 : Drawn) := by
        funext n
        cases u <;> cases b <;> first | exact absurd rfl hu | cases e
        simp [side, hP.2]
      rw [this]
      exact w
theorem arc_h {key : KeyInfo} (hr : l.sid.length = 64) (hb : l.sid.getD 0 0 = b₂) (ht : l.task = tH key) {o : Sit}
    (hm : o ∈ l.task.partners l.party → lo.1.names.getD (l.runs o) [] = mark (l.sid :: (l.ends o).map l.task.part)) (i j : Sit) (u : Use) (b : Bool) :
    VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo)
      (if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] b)
        else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u b)) else pure 0)
      (fun _ => 0) (z, lo) := by
  by_cases hu : u = .online
  · rw [if_pos hu]
    have : (fun _ : Fin (2 ^ 21) => (0 : ℕ)) = drawnOf b (Wit.prfV kit (machTab (streams2 T b₂ v) g h)
        (lo.1.pairs.getD (l.keys o) []) "pad" ([l.sid, l.task.part i, l.task.part j] ++ [le 8 (modulus b)])) := by
      funext n; exact (pad_zero T b₂ l.sid hr hb _ _ b n).symm
    rw [this]
    exact arc_late z lo _ _ _ b
  · rw [if_neg hu]
    by_cases hp : o ∈ l.task.partners l.party
    · rw [if_pos hp]
      have w := arc_draws z lo (machTab (streams2 T b₂ v) g h) (l.runs o) (l.streamId i j u b)
      have hb' : (lo.1.names.getD (l.runs o) []).getD 0 0 = b₂ := by rw [hm hp, mark_lead, lead_encode _ hr]; exact hb
      have hl : (lo.1.names.getD (l.runs o) []).length = 64 := by rw [hm hp]; exact mark_length _
      cases e : (l.streamId i j u b).input with
      | some y =>
        rw [e] at w
        have : (fun _ : Fin (2 ^ 21) => (0 : ℕ)) = drawnOf (l.streamId i j u b).2.1 (Wit.gV kit (machTab (streams2 T b₂ v) g h) y.1
            (lo.1.names.getD (l.runs o) [] :: y.2)) := by funext n; exact (spot_zero T b₂ v _ hl hb' e n).symm
        rw [this]; exact w
      | none => rw [e] at w; exact w
    · rw [if_neg hp]; exact vwalk_ret kit _ _ _
end MoulinMajority.ByteMove.Hand.Mach
