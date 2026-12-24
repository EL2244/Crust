-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.HandTurn`.
import MoulinHelped.Adaptive.Static.Proof.Redraw.Turn
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} (X : Scene G)

theorem hand_of_new {t : Task G} (ht : t.Ok) (hn : t.receivers ≠ ∅) : ∃ S k ρ, t = .reshare S k ρ := by
  by_contra h
  exact hn ((new_eq_empty ht).2 fun S k ρ e => h ⟨S, k, ρ, e⟩)
theorem hand_dealers {t : Task G} (ht : t.Ok) (hn : t.receivers ≠ ∅) : t.dealers.toFinset = t.parties := by
  obtain ⟨S, k, ρ, rfl⟩ := hand_of_new ht hn
  simp [Task.dealers, Task.parties]
theorem hand_seats {t : Task G} (hn : t.receivers ≠ ∅) : (t.dealtTo true).toFinset = t.receivers := by simp [Task.dealtTo, hn]
theorem hand_count (P : Plan) {t : Task G} (ht : t.Ok) (hn : t.receivers ≠ ∅) :
    P.count t false = (0, 0) ∧ P.count t true = (5976, 2736) := by
  obtain ⟨S, k, ρ, rfl⟩ := hand_of_new ht hn
  exact ⟨rfl, rfl⟩
def Scene.part (T : Table G) (j : Party G) : Vals := X.P.outputs X.d.task true [j] fun _ => (X.crew.holds T j).curve X.d.task j true 0
theorem Scene.part_congr {T T' : Table G} (h : SameAt (.point true) T T') : X.part T' = X.part T := by
  funext j; simp only [Scene.part, h.curve]
theorem pad_late_named (S : SessionView G) (s : Finset (Party G)) (T π : Table G) {j : Party G} (hj : j ∈ s \ G.corrupt) :
    padOver j s (S.holds (T + lateOf π) j).streams .online = padOver j s (S.holds T j).streams .online +
      padOver j {i ∈ s \ G.corrupt | i = j ∨ (S.own j).1.named i = none} (fun i => (π j i, π i j)) .online := by
  have m : j ∈ ({i ∈ s \ G.corrupt | i = j ∨ (S.own j).1.named i = none} : Finset (Party G)) := mem_filter.2 ⟨hj, .inl rfl⟩
  simp only [padOver, if_pos m, if_pos (mem_sdiff.1 hj).1]
  rw [show ({i ∈ s \ G.corrupt | i = j ∨ (S.own j).1.named i = none} : Finset (Party G)).erase j =
    (s.erase j).filter fun k => (S.own j).1.named k = none ∧ k ∉ G.corrupt from by ext; simp; tauto, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [holds_add]
  by_cases h : (S.own j).1.named k = none ∧ k ∉ G.corrupt
  · simp only [if_pos h, if_true, Prod.fst_add, Prod.snd_add, Pi.add_apply, lateOf, nth_add_fun]
    split_ifs <;> abel
  · simp only [if_neg h, add_zero]
structure Scene.Handed (δ : Vals) (π T T' : Table G) : Prop where
  entry : ∀ j ∉ G.corrupt, ∀ b, X.P.entry X.d.task j (X.crew.holds T' j) b = X.P.entry X.d.task j (X.crew.holds T j) b
  points : ∀ j ∉ G.corrupt, j ∈ X.d.task.dealtTo true → X.P.points X.d.task j (X.crew.holds T' j) true =
    X.P.points X.d.task j (X.crew.holds T j) true + vanishing (X.d.task.land true) j • cut (X.P.count X.d.task true) δ
  late : ∀ j ∈ X.d.task.parties \ G.corrupt, padOver j X.d.task.parties (X.crew.holds T' j).streams .online =
    padOver j X.d.task.parties (X.crew.holds T j).streams .online + padOver j (X.d.task.parties \ G.corrupt) (fun i => (π j i, π i j)) .online +
      (X.part T' j - X.part T j) - if j = X.h then cut (X.P.count X.d.task true) δ else 0
  fresh : ∀ j ∈ X.d.task.receivers \ G.corrupt, padOver j X.d.task.receivers (X.crew.holds T' j).streams .online =
    padOver j X.d.task.receivers (X.crew.holds T j).streams .online + padOver j (X.pads j) (fun i => (π j i, π i j)) .online
theorem Scene.handTurns (hs : Shifts) (hG : G.Ok) (hX : X.Ended) (hn : X.d.task.receivers ≠ ∅) :
    ∃ turn : Vals → Table G → Table G → Table G, (∀ δ π T, (X.Doomed → δ = 0) → X.Handed δ π T (turn δ π T)) ∧
      ∀ δ π T, turn (-δ) (-π) (turn δ π T) = T := by
  obtain ⟨sh, off, spec⟩ := hs G X.d.task true hG hX.ok
  have lead := (leads_mem hG hX.ok hX.leads).1
  let mv := movePads X.d.task.parties .online X.h
  have mvOff (v i j u) (h : u ≠ .online) : mv v i j u = 0 := by
    simp only [mv, movePads_apply, moveArc, if_neg h]
  have hD := hand_dealers hX.ok hn
  let gap (δ : Vals) (T : Table G) : Party G → Vals := X.part (T + sh δ) - X.part T
  let turn (δ : Vals) (π T : Table G) := T + sh δ + mv (gap δ T) + lateOf π
  have rest (δ π T u) (h : u ≠ .online) : SameAt u (T + sh δ) (turn δ π T) :=
    ((SameAt.refl u _).add fun i j => mvOff _ i j u h).add fun i j => lateOf_off π i j h
  have plain (δ T u) (h1 : u ≠ .point true) (h2 : u ≠ .deal true) : SameAt u T (T + sh δ) :=
    (SameAt.refl u _).add fun i j => off _ i j u h1 h2
  have moved (δ : Vals) (T : Table G) (hδ : X.Doomed → δ = 0) :
      (∀ j ∉ G.corrupt, X.P.entry X.d.task j (X.crew.holds (T + sh δ) j) true = X.P.entry X.d.task j (X.crew.holds T j) true ∧
        (j ∈ X.d.task.dealtTo true → X.P.points X.d.task j (X.crew.holds (T + sh δ) j) true =
          X.P.points X.d.task j (X.crew.holds T j) true + vanishing (X.d.task.land true) j • cut (X.P.count X.d.task true) δ)) ∧
      ∑ j ∈ X.d.task.parties \ G.corrupt, X.part (T + sh δ) j = ∑ j ∈ X.d.task.parties \ G.corrupt, X.part T j + cut (X.P.count X.d.task true) δ := by
    by_cases dm : X.Doomed
    · have z : cut (X.P.count X.d.task true) 0 = 0 := (cutL _).map_zero
      have z' : T + sh 0 = T := by
        rw [sh.map_zero]; funext i j u n; simp only [Pi.add_apply, Pi.zero_apply, add_zero]
      rw [hδ dm, z']
      simp [z]
    · have := spec X.crew rfl hX.fits ((not_not.1 dm).mono hD.le (hand_seats hn).le) T δ
      rw [hD] at this
      exact this
  have late (δ π T) : SameAt .online (T + mv (gap δ T) + lateOf π) (turn δ π T) := fun i k => by
    simp only [turn, Pi.add_apply, off _ i k .online (by simp) (by simp), add_zero]
  refine ⟨turn, fun δ π T hδ => ⟨fun j hj b => ?_, fun j hj hb => ?_, fun j hj => ?_, fun j hj => ?_⟩, fun δ π T => ?_⟩
  · rw [(rest δ π T (.point b) (by simp)).entry (rest δ π T (.deal b) (by simp))]
    cases b
    · exact (plain δ T _ (by simp) (by simp)).entry (plain δ T _ (by simp) (by simp)) ..
    · exact ((moved δ T hδ).1 j hj).1
  · rw [(rest δ π T (.point true) (by simp)).points (rest δ π T (.deal true) (by simp))]
    exact ((moved δ T hδ).1 j hj).2 hb
  · have small (x y : Vals) : cut (2 ^ 21, 2 ^ 21) (cut (5976, 2736) x - cut (5976, 2736) y) = cut (5976, 2736) x - cut (5976, 2736) y := by
      rw [← cutL_apply (2 ^ 21, 2 ^ 21), map_sub, cutL_apply, cutL_apply, cut_cut, cut_cut]; rfl
    have gapCut (i) : cut (2 ^ 21, 2 ^ 21) (gap δ T i) = gap δ T i := by
      simp only [gap, Pi.sub_apply, Scene.part, Plan.outputs, (hand_count X.P hX.ok hn).2, small]
    have total : ∑ i ∈ X.d.task.parties \ G.corrupt, gap δ T i = cut (X.P.count X.d.task true) δ := by
      simp only [gap, Pi.sub_apply, sum_sub_distrib, (moved δ T hδ).2, add_sub_cancel_left]
    rw [(late δ π T).pad, pad_late X.crew hX.keyed _ π hj, movePads_pad lead X.crew hX.keyed T _ j hj,
      X.part_congr (rest δ π T (.point true) (by simp))]
    show _ = _ + _ + gap δ T j - _
    split_ifs with h
    · subst h
      rw [← total, ← add_sum_erase _ _ hj, ← cutL_apply, map_neg, map_sum]
      simp only [cutL_apply, gapCut]; abel
    · rw [gapCut]; abel
  · have jn := (mem_sdiff.1 hj).1
    have out {i} (hi : i ∈ X.d.task.receivers) : i ∉ X.d.task.parties := fun h => disjoint_left.1 (disjoint_old_new hX.ok) h hi
    rw [(late δ π T).pad, pad_late_named X.crew _ _ π hj, Scene.pads, Task.side_new jn]
    congr 1
    · simp only [padOver, if_pos jn]
      refine sum_congr rfl fun k hk => ?_
      rw [holds_add, show mv (gap δ T) j k = 0 from movePads_out lead _ (out jn) k,
        show mv (gap δ T) k j = 0 from movePads_out lead _ (out (mem_of_mem_erase hk)) j]
      simp only [Prod.mk_zero_zero, ite_self, add_zero]
    · simp only [jn, true_implies]; rfl
  · have back : turn δ π T + sh (-δ) = T + mv (gap δ T) + lateOf π := by
      simp only [turn, lin_neg]
      funext i j u n; simp only [Pi.add_apply, Pi.neg_apply]; ring
    have p : gap (-δ) (turn δ π T) = -gap δ T := by
      have home : SameAt (.point true) T (turn δ π T + sh (-δ)) := by
        rw [back]; exact ((SameAt.refl _ _).add fun i j => mvOff _ i j _ (by simp)).add fun i j => lateOf_off π i j (by simp)
      simp only [gap, X.part_congr home, X.part_congr (rest δ π T (.point true) (by simp)), neg_sub]
    show turn δ π T + sh (-δ) + mv (gap (-δ) (turn δ π T)) + lateOf (-π) = T
    rw [back, p, lin_neg, lateOf_neg]
    funext i j u n; simp only [Pi.add_apply, Pi.neg_apply]; ring
end MoulinHelped.Adaptive
