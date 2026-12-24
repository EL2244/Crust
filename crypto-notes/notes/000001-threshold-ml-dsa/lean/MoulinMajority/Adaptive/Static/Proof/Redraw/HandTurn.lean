-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.HandTurn`.
import MoulinMajority.Adaptive.Static.Proof.Redraw.Turn
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} (X : Scene G)

theorem hand_of_new {t : Task G} (ht : t.Ok) (hn : t.receivers ≠ ∅) : ∃ S k ρ, t = .reshare S k ρ := by
  by_contra h
  exact hn ((new_eq_empty ht).2 fun S k ρ e => h ⟨S, k, ρ, e⟩)
theorem hand_dealers {t : Task G} (ht : t.Ok) (hn : t.receivers ≠ ∅) : t.dealers.toFinset = t.parties := by
  obtain ⟨S, k, ρ, rfl⟩ := hand_of_new ht hn
  simp [Task.dealers, Task.parties]
theorem hand_seats {t : Task G} (hn : t.receivers ≠ ∅) : (t.holders true).toFinset = t.receivers := by simp [Task.holders, hn]
theorem hand_count (P : Plan) {t : Task G} (ht : t.Ok) (hn : t.receivers ≠ ∅) :
    P.count t false = (32, 64) ∧ P.count t true = (2960, 1312) := by
  obtain ⟨S, k, ρ, rfl⟩ := hand_of_new ht hn
  exact ⟨rfl, rfl⟩
def Scene.part (T : Table G) (j : Party G) : Vals := X.P.outputs X.d.task true [j] fun _ => (X.crew.holds T j).curve X.d.task j true 0
theorem Scene.part_congr {T T' : Table G} (h : SameAt (.point true) T T') : X.part T' = X.part T := by
  funext j; simp only [Scene.part, h.curve]
structure Scene.Handed (δ : Bool → Vals) (π T T' : Table G) : Prop where
  entry : ∀ j ∉ G.corrupt, ∀ b, X.P.entry X.d.task j (X.crew.holds T' j) b = X.P.entry X.d.task j (X.crew.holds T j) b
  points : ∀ j ∉ G.corrupt, ∀ b, j ∈ X.d.task.holders b → X.P.points X.d.task j (X.crew.holds T' j) b =
    X.P.points X.d.task j (X.crew.holds T j) b + vanishing (X.d.task.land b) j • cut (X.P.count X.d.task b) (δ b)
  late : ∀ j ∈ X.d.task.parties \ G.corrupt, padOver j X.d.task.parties (X.crew.holds T' j).streams .online =
    padOver j X.d.task.parties (X.crew.holds T j).streams .online + padOver j (X.d.task.parties \ G.corrupt) (fun i => (π j i, π i j)) .online +
      (X.part T' j - X.part T j) - if j = X.h then cut (X.P.count X.d.task true) (δ true) else 0
theorem Scene.handTurns (hs : Shifts) (hp : PadsMove) (hG : G.Ok) (hX : X.Ended) (hn : X.d.task.receivers ≠ ∅) :
    ∃ turn : (Bool → Vals) → Table G → Table G → Table G, (∀ δ π T, (X.Doomed → δ true = 0) → X.Handed δ π T (turn δ π T)) ∧
      ∀ δ π T, turn (-δ) (-π) (turn δ π T) = T := by
  choose sh off spec using fun b => hs G X.d.task b hG hX.ok
  have lead := (leads_mem hG hX.ok hX.leads).1
  obtain ⟨mv, mvOff, mvSpec⟩ := hp G _ .online _ lead
  have hD := hand_dealers hX.ok hn
  let sft (δ : Bool → Vals) (T : Table G) := T + sh false (δ false) + sh true (δ true)
  let gap (δ : Bool → Vals) (T : Table G) : Party G → Vals := X.part (sft δ T) - X.part T
  let turn (δ : Bool → Vals) (π T : Table G) := sft δ T + mv (gap δ T) + lateOf π
  have rest (δ π T u) (h : u ≠ .online) : SameAt u (sft δ T) (turn δ π T) :=
    ((SameAt.refl u _).add fun i j => mvOff _ i j u h).add fun i j => lateOf_off π i j h
  have one (δ T b u) (hu : u = .point b ∨ u = .deal b) : SameAt u (T + sh b (δ b)) (sft δ T) := fun i j => by
    cases b
    · simp only [sft, Pi.add_apply, off true _ i j u (by rcases hu with rfl | rfl <;> simp) (by rcases hu with rfl | rfl <;> simp), add_zero]
    · simp only [sft, Pi.add_apply, off false _ i j u (by rcases hu with rfl | rfl <;> simp) (by rcases hu with rfl | rfl <;> simp), add_zero]
  have moved (δ : Bool → Vals) (T : Table G) (b : Bool) (hδ : X.Doomed → δ true = 0) :
      (∀ j ∉ G.corrupt, X.P.entry X.d.task j (X.crew.holds (T + sh b (δ b)) j) b = X.P.entry X.d.task j (X.crew.holds T j) b ∧
        (j ∈ X.d.task.holders b → X.P.points X.d.task j (X.crew.holds (T + sh b (δ b)) j) b =
          X.P.points X.d.task j (X.crew.holds T j) b + vanishing (X.d.task.land b) j • cut (X.P.count X.d.task b) (δ b))) ∧
      (b = true → ∑ j ∈ X.d.task.parties \ G.corrupt, X.part (T + sh true (δ true)) j =
        ∑ j ∈ X.d.task.parties \ G.corrupt, X.part T j + cut (X.P.count X.d.task true) (δ true)) := by
    cases b
    · exact ⟨(spec false X.crew rfl hX.fits (hX.keyed.mono hD.le hD.le) T (δ false)).1, fun h => nomatch h⟩
    by_cases dm : X.Doomed
    · have z : cut (X.P.count X.d.task true) 0 = 0 := (cutL _).map_zero
      have z' : T + sh true 0 = T := by
        rw [(sh true).map_zero]; funext i j u n; simp only [Pi.add_apply, Pi.zero_apply, add_zero]
      rw [hδ dm, z']
      simp [z]
    · have := spec true X.crew rfl hX.fits ((not_not.1 dm).mono hD.le (hand_seats hn).le) T (δ true)
      rw [hD] at this
      exact ⟨this.1, fun _ => this.2⟩
  refine ⟨turn, fun δ π T hδ => ⟨fun j hj b => ?_, fun j hj b hb => ?_, fun j hj => ?_⟩, fun δ π T => ?_⟩
  · rw [(rest δ π T (.point b) (by simp)).entry (rest δ π T (.deal b) (by simp)), (one δ T b _ (.inl rfl)).entry (one δ T b _ (.inr rfl))]
    exact ((moved δ T b hδ).1 j hj).1
  · rw [(rest δ π T (.point b) (by simp)).points (rest δ π T (.deal b) (by simp)), (one δ T b _ (.inl rfl)).points (one δ T b _ (.inr rfl))]
    exact ((moved δ T b hδ).1 j hj).2 hb
  · have e : SameAt .online (T + mv (gap δ T) + lateOf π) (turn δ π T) := fun i k => by
      simp only [turn, sft, Pi.add_apply, off _ _ i k .online (by simp) (by simp), add_zero]
    have small (x y : Vals) : cut (2 ^ 21, 2 ^ 21) (cut (2960, 1312) x - cut (2960, 1312) y) = cut (2960, 1312) x - cut (2960, 1312) y := by
      rw [← cutL_apply (2 ^ 21, 2 ^ 21), map_sub, cutL_apply, cutL_apply, cut_cut, cut_cut]; rfl
    have gapCut (i) : cut (2 ^ 21, 2 ^ 21) (gap δ T i) = gap δ T i := by
      simp only [gap, Pi.sub_apply, Scene.part, Plan.outputs, (hand_count X.P hX.ok hn).2, small]
    have total : ∑ i ∈ X.d.task.parties \ G.corrupt, gap δ T i = cut (X.P.count X.d.task true) (δ true) := by
      simp only [gap, Pi.sub_apply, sum_sub_distrib, X.part_congr (one δ T true _ (.inl rfl)), (moved δ T true hδ).2 rfl,
        add_sub_cancel_left]
    rw [e.pad, pad_late X.crew hX.keyed _ π hj, mvSpec X.crew hX.keyed T _ j hj, X.part_congr (rest δ π T (.point true) (by simp))]
    show _ = _ + _ + gap δ T j - _
    split_ifs with h
    · subst h
      rw [← total, ← add_sum_erase _ _ hj, ← cutL_apply, map_neg, map_sum]
      simp only [cutL_apply, gapCut]; abel
    · rw [gapCut]; abel
  · have back : sft (-δ) (turn δ π T) = T + mv (gap δ T) + lateOf π := by
      simp only [sft, turn, Pi.neg_apply, lin_neg]
      funext i j u n; simp only [Pi.add_apply, Pi.neg_apply]; ring
    have p : gap (-δ) (turn δ π T) = -gap δ T := by
      have home : SameAt (.point true) T (sft (-δ) (turn δ π T)) := by
        rw [back]; exact ((SameAt.refl _ _).add fun i j => mvOff _ i j _ (by simp)).add fun i j => lateOf_off π i j (by simp)
      simp only [gap, X.part_congr home, X.part_congr (rest δ π T (.point true) (by simp)), neg_sub]
    show sft (-δ) (turn δ π T) + mv (gap (-δ) (turn δ π T)) + lateOf (-π) = T
    rw [back, p, lin_neg, lateOf_neg]
    funext i j u n; simp only [Pi.add_apply, Pi.neg_apply]; ring
end MoulinMajority.Adaptive
