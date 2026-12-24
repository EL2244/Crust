import MoulinMajority.Adaptive.Proof.LightReads
import MoulinMajority.Adaptive.Proof.PatchTailDefs
/-! # The light simulator: the patch of the draws of one session -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Patch
variable {G : Setup} {s : Finset (Party G)} {t : Task G} {T T' U Δ : Table G}

/-- The streams T for the pairs of s, and U for all others. -/
def pick (s : Finset (Party G)) (T U : Table G) : Table G := fun a b => if a ∈ s ∧ b ∈ s then T a b else U a b
/-- The table is 0 outside the pairs of s. -/
def Inside (s : Finset (Party G)) (Δ : Table G) : Prop := ∀ a b, ¬ (a ∈ s ∧ b ∈ s) → Δ a b = 0
theorem pick_add (h : Inside s Δ) : pick s T U + Δ = pick s (T + Δ) U := by
  funext a b
  simp only [pick, Pi.add_apply]
  split_ifs with c
  · rfl
  · rw [h a b c, add_zero]
theorem Inside.add {Δ' : Table G} (h : Inside s Δ) (h' : Inside s Δ') : Inside s (Δ + Δ') := fun a b c => by
  rw [Pi.add_apply, Pi.add_apply, h a b c, h' a b c, add_zero]
theorem inside_within (D : Finset (Party G)) (d : Transcript G) (T : Table G) : Inside (seats d.task) (within D d T) := fun _ _ c =>
  if_neg fun q => c ⟨seat_old (mem_sdiff.1 q.1).1, seat_old (mem_sdiff.1 q.2).1⟩
theorem inside_pads [Bad] {r : Finset (Party G)} {h : Party G} (hr : r ⊆ s) (hh : h ∈ s) (u : Use) (v : Party G → Vals) :
    Inside s (movePads r u h v) := fun a b c => by
  funext u'
  simp only [movePads_apply, moveArc]
  split_ifs with x y z
  · exact (c ⟨hr (mem_sdiff.1 (mem_of_mem_erase y.2.1)).1, y.1 ▸ hh⟩).elim
  · exact (c ⟨z.1 ▸ hh, hr (mem_sdiff.1 (mem_of_mem_erase z.2.1)).1⟩).elim
  all_goals rfl
theorem pads_congr [Bad] {r : Finset (Party G)} {h : Party G} {u : Use} {v v' : Party G → Vals} (e : ∀ a ∈ r, v a = v' a) :
    movePads r u h v = movePads r u h v' := by
  funext a b u'
  simp only [movePads_apply, moveArc]
  split_ifs with x y z
  · rw [e a (mem_sdiff.1 (mem_of_mem_erase y.2.1)).1]
  · rw [e b (mem_sdiff.1 (mem_of_mem_erase z.2.1)).1]
  all_goals rfl

/-- Two views of a session agree on all that concerns its parties. -/
def Views (t : Task G) (o o' : Party G → Private G × (ℕ → Pair)) : Prop := ∀ j ∈ seats t,
  (∀ i ∈ seats t, (o j).1.named i = (o' j).1.named i) ∧ (o j).1.received = (o' j).1.received ∧ (o j).2 = (o' j).2
theorem view_near [Bad] {S S' : SessionView G} (v : Views t S'.own S.own) {i : Party G} (m : i ∈ seats t) (T U : Table G) :
    Near t (S'.holds (pick (seats t) T U) i) (S.holds T i) := by
  refine ⟨fun j hj => ?_, (v i m).2.1, (v i m).2.2⟩
  simp only [SessionView.holds, pick, (v i m).1 j hj, m, hj, and_self, if_true]
variable {D : Finset (Party G)} {j h : Party G} {S S' : SessionView G} {d : Transcript G} {κ : PrepResult G} {δ : Bool → Vals}
  {e e' : Party G → Fin 64 → Pair}
theorem holds_near (v : Views d.task S'.own S.own) (he : ∀ i ∈ seats d.task, e' i = e i) {i : Party G} (m : i ∈ seats d.task) (T U : Table G) :
    Near d.task (holds D S' d (pick (seats d.task) T U) e' i) (holds D S d T e i) :=
  let n := @view_near G _ (Bad.of D) S S' v i m T U
  ⟨n.keys, n.handed, by simp only [holds, he i m]⟩
theorem source_seat {i : Party G} (m : i ∈ seats d.task) : source D j d i ∈ seats d.task := by
  have l (E : Finset (Party G)) {x} (q : x ∈ ((d.task.parties \ E).sort (· ≤ ·)).take (d.task.f + 1)) : x ∈ seats d.task :=
    seat_old (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take q))).1
  unfold source
  dsimp only
  split_ifs
  · rcases List.mem_cons.1 (List.getLastD_mem_cons (l := ((d.task.parties \ insert j D).sort (· ≤ ·)).take (d.task.f + 1)) (a := i)) with q | q
    · rw [q]; exact m
    · exact l _ q
  · rw [List.getD_eq_getElem?_getD]
    cases q : (((d.task.parties \ D).sort (· ≤ ·)).take (d.task.f + 1))[List.idxOf i _]? with
    | none => exact m
    | some x => exact l _ (List.mem_of_getElem? q)
  all_goals exact m
theorem source_out {i : Party G} (m : i ∉ seats d.task) : source D j d i = i := by
  have l (E : Finset (Party G)) {x} (q : x ∈ ((d.task.parties \ E).sort (· ≤ ·)).take (d.task.f + 1)) : x ∈ seats d.task :=
    seat_old (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take q))).1
  unfold source
  dsimp only
  split_ifs with a b c
  · exact (m (b ▸ l _ a)).elim
  · exact (m (l _ c)).elim
  all_goals rfl

section
variable (v : Views d.task S'.own S.own) (he : ∀ i ∈ seats d.task, e' i = e i) (hh : h ∈ seats d.task)
include v in
theorem mid_pick : mid D j S' d κ h δ (pick (seats d.task) T U) = pick (seats d.task) (mid D j S d κ h δ T) U := by
  let _ := Bad.of D
  have sh : pick (seats d.task) T U + shift D j d δ = pick (seats d.task) (T + shift D j d δ) U := pick_add (inside_within _ _ _)
  have al (T : Table G) (x : ℕ) : Packed.along d.task (Scene.on ⟨d, d.task.plan, S'.own, h, κ⟩ (pick (seats d.task) T U)) x =
      Packed.along d.task (Scene.on ⟨d, d.task.plan, S.own, h, κ⟩ T) x := by
    funext b n
    unfold Packed.along
    exact congrArg (fun z : Vals => (z n).1) (through_congr fun i hi => pack_points (view_near (S := ⟨d.task, d.task.plan, S.own⟩) (S' := ⟨d.task, d.task.plan, S'.own⟩) v
      (seat_old (pack_seat (List.mem_of_mem_filter (List.mem_of_mem_take (List.mem_toFinset.1 hi))))) T U) b)
  unfold mid
  dsimp only
  split_ifs
  · exact sh
  · rw [sh]
    refine Eq.trans (congrArg _ (congrArg _ (congrArg _ ?_))) (pick_add (inside_within _ _ _))
    funext x
    simp only [Scene.veilMove, al]
include v he
theorem speech_pick {i : Party G} (m : i ∈ seats d.task) (n : ℕ) : speech D S' d (pick (seats d.task) T U) e' i n = speech D S d T e i n := by
  unfold speech
  cases q : ((d.task.plan.party d.task i).sent d.gots)[n - 1]? with
  | none => rfl
  | some x => exact local_party.sent d.gots (holds_near v he m T U) x (List.mem_of_getElem? q)
include hh
theorem third_pick : third D j S' d κ h δ (pick (seats d.task) T U) e' = pick (seats d.task) (third D j S d κ h δ T e) U := by
  let _ := Bad.of D
  have sub (n : ℕ) : side d.task n ⊆ seats d.task := (side_subset _ _).trans subset_union_left
  unfold third
  rw [mid_pick v, ← pick_add fun a b c => by
    simp only [Finset.sum_apply]; exact sum_eq_zero fun n _ => inside_pads (sub n) hh _ _ a b c]
  refine congrArg _ (sum_congr rfl fun n _ => pads_congr fun a ha => ?_)
  simp only [Patch.gap, speech_pick v he (sub n ha)]
theorem fourth_pick : fourth D j S' d κ h δ (pick (seats d.task) T U) e' = pick (seats d.task) (fourth D j S d κ h δ T e) U := by
  let _ := Bad.of D
  have sub : d.task.rounders ⊆ seats d.task := fun _ m => seat_old (old_of_rounder m)
  unfold fourth
  dsimp only
  rw [third_pick v he hh, ← pick_add (inside_pads sub hh _ _)]
  refine congrArg _ (pads_congr fun a ha => congrArg _ (congrArg _ (funext fun n => ?_)))
  have o : origin D j d n a ∈ seats d.task := by unfold origin; split_ifs; exacts [source_seat (sub ha), sub ha]
  rw [additive_eq (holds_near v he o T U), additive_eq (holds_near v he (sub ha) _ U)]
omit v hh in
theorem turned_seat : ∀ i ∈ seats d.task, turned D j d e' i = turned D j d e i := fun i m => by
  funext c; simp only [turned, he i m, he _ (source_seat m)]
theorem fifth_pick : fifth D j S' d κ h δ (pick (seats d.task) T U) e' = pick (seats d.task) (fifth D j S d κ h δ T e) U := by
  let _ := Bad.of D
  have sub : d.task.rounders ⊆ seats d.task := fun _ m => seat_old (old_of_rounder m)
  unfold fifth
  dsimp only
  rw [fourth_pick v he hh, ← pick_add (inside_pads sub hh _ _)]
  refine congrArg _ (pads_congr fun a ha => ?_)
  rw [field_eq (holds_near v he (sub ha) T U), field_eq (holds_near v (turned_seat he) (sub ha) _ U)]
end

theorem role_seat (r : Role D j d) : j ∈ seats d.task := seat_old (mem_sdiff.1 (mem_of_min r.2)).1
theorem coins_merge (v : Views d.task S'.own S.own) (y : Moved G) (ω u : Coins G) :
    coins D j S' d κ y (merge (seats d.task) ω u) = merge (seats d.task) (coins D j S d κ y ω) u := by
  cases q : (d.task.parties \ insert j D).min with
  | top => simp only [coins, q]; rfl
  | coe h =>
    let _ := Bad.of D
    have hh : h ∈ seats d.task := seat_old (mem_sdiff.1 (mem_of_min q)).1
    have he : ∀ i ∈ seats d.task, (merge (seats d.task) ω u).dith i = ω.dith i := fun i m => if_pos m
    have hw : (merge (seats d.task) ω u).wide h = ω.wide h := if_pos hh
    have la : late D j d h y (merge (seats d.task) ω u) = late D j d h y ω := by
      unfold late
      dsimp only
      rw [hw]
      congr 1
      funext a b
      split_ifs with c
      · funext x
        simp only [lateOf, merge, seat_old (mem_sdiff.1 c.1).1, seat_old (mem_sdiff.1 c.2.1).1, and_self, if_true]
      · rfl
    have li : Inside (seats d.task) (late D j d h y ω) := by
      refine Inside.add (fun a b c => if_neg fun x => c ⟨seat_old (mem_sdiff.1 x.1).1, seat_old (mem_sdiff.1 x.2.1).1⟩) ?_
      split_ifs
      exacts [inside_pads subset_union_left hh _ _, fun _ _ _ => rfl]
    rw [coins_eq _ _ q, coins_eq _ _ q, patched, la]
    have e₁ : fifth D j S' d κ h (delta d y.total) (merge (seats d.task) ω u).T (merge (seats d.task) ω u).dith + late D j d h y ω =
        pick (seats d.task) (fifth D j S d κ h (delta d y.total) ω.T ω.dith + late D j d h y ω) u.T :=
      (congrArg (· + _) (fifth_pick v he hh)).trans (pick_add li)
    have e₂ : turned D j d (merge (seats d.task) ω u).dith = fun i => if i ∈ seats d.task then turned D j d ω.dith i else u.dith i := by
      funext i
      split_ifs with m
      · exact turned_seat he i m
      · funext c; simp only [turned, source_out m, ite_self, merge, if_neg m]
    have e₃ : (if Role D j d then (merge (seats d.task) ω u).wide ∘ Equiv.swap j h else (merge (seats d.task) ω u).wide) =
        fun i => if i ∈ seats d.task then (if Role D j d then ω.wide ∘ Equiv.swap j h else ω.wide) i else u.wide i := by
      split_ifs with r
      · funext i
        have hj := role_seat r
        simp only [comp, merge, Equiv.swap_apply_def]
        split_ifs <;> simp_all
      · rfl
    rw [e₁, e₂, e₃]
    rfl
theorem handOver_merge (y : Moved G) (ω u : Coins G) (i : Party G) (o : OutputShares) :
    handOver D j t y (merge (seats t) ω u) i o = handOver D j t y ω i o := by
  unfold handOver
  cases q : (t.parties \ insert j D).min with
  | top => rfl
  | coe h =>
    have hw : (merge (seats t) ω u).wide h = ω.wide h := if_pos (seat_old (mem_sdiff.1 (mem_of_min q)).1)
    show Option.elim (some h) _ _ = Option.elim (some h) _ _
    simp only [Option.elim, hw]
end MoulinMajority.Adaptive.Light
