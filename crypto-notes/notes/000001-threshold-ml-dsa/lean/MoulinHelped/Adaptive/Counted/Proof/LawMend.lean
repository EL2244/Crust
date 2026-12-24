import MoulinHelped.Adaptive.Counted.Proof.LawBase
import MoulinHelped.Adaptive.Proof.PatchTailDefs
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawVeil
import MoulinHelped.Adaptive.Static.Proof.Packed.ShapeAll
/-! # The patch of one session moves no cover, and reads the parties that stand alone -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Patch
variable {G : Setup} {D : Finset (Party G)} {j h i : Party G} {S S' : SessionView G} {d : Transcript G} {κ : PrepResult G}

/-- In a packed batch the relation under each cover reads plain values alone, so no cover moves while the plain points stay. -/
theorem veil_zero [Bad] {X : Scene G} (F : Packed.Facts X.d.task) {T T' : Table G} (e : SameAt (.point false) T T') : X.veilMove T T' = 0 := by
  funext x n
  have v {m : ℕ} {z : Affine} (p : Packed.Plain X.d.task m z) :
      read (Packed.along X.d.task (X.on T') x) z = read (Packed.along X.d.task (X.on T) x) z :=
    p _ _ fun k _ _ => by simp only [Packed.along, show X.on T' false = X.on T false from funext (e.pointsK _ _)]
  have u : onPoints (read (Packed.along X.d.task (X.on T') x)) (Packed.Redraw.under X.d.task X.d.reply n) =
      onPoints (read (Packed.along X.d.task (X.on T) x)) (Packed.Redraw.under X.d.task X.d.reply n) := by
    have z (a a' : Dealt) : onPoints (read a') ([], 0) = onPoints (read a) ([], 0) := rfl
    rcases Packed.Redraw.under_cases (t := X.d.task) (γ := X.d.reply) n with ⟨-, u⟩ | ⟨p, c, u⟩ <;> rw [u]
    · exact z ..
    · rcases q : (Packed.showsAt X.d.task (X.d.reply 3) p.1)[p.2]? with _ | y
      · exact z ..
      · have s := F.shows Packed.coins_prof X.d.reply _ c.1 y (List.mem_of_getElem? q)
        exact Packed.Redraw.onPoints_congr (fun z hz => ⟨v (s.2 z hz).1, v (s.2 z hz).2⟩) (v s.1)
  simp only [Scene.veilMove, ofP, u, sub_self]
  rfl
theorem shift_plain (k : d.task.slots ≠ 0) (total : OutputShares) (a b : Party G) : shift D j d (delta d total) a b (.point false) = 0 := by
  have one (E : Finset (Party G)) : shiftAt D j d E (delta d total) a b (.point false) = 0 := by
    let _ := Bad.of E
    have r (x : ℕ) : Packed.raw d.task (delta d total) false x = 0 := by
      funext n; simp [Packed.raw, delta, k, Packed.Solve.solution]
    simp only [shiftAt, if_neg k]
    show ite _ (toArc (Packed.dealMove _ _ _ _ _ _)) 0 = 0
    split_ifs
    · funext g; simp only [toArc, Packed.dealMove, r, map_zero]; rfl
    · rfl
  unfold shift within
  split_ifs
  · simp only [Pi.sub_apply, one, sub_zero]
  · rfl
theorem mid_eq (hG : G.Fit) (ht : d.task.Ok) (total : OutputShares) (T : Table G) :
    mid D j S d κ h (delta d total) T = shifted D j d total T := by
  let _ := Bad.of D
  unfold mid
  dsimp only
  split_ifs with k
  · rfl
  · rw [veil_zero (X := ⟨d, d.task.plan, S.own, h, κ⟩) (@Packed.Ok.facts (Bad.of (G := G) ∅) G _ (@Packed.Ok.mk (Bad.of (G := G) ∅) G _ hG ht k))
      ((SameAt.refl _ T).add (shift_plain k total)), LinearMap.map_zero, show within D d 0 = 0 from funext₂ fun _ _ => ite_self _]
    exact funext₂ fun _ _ => add_zero _

/-- A party that stands holds the same whether or not its streams with the fallen parties are written out. -/
theorem holds_frozen (w : World G) (m : i ∉ D) (T : Table G) (e) :
    holds D ((w.frozen D D).sessionView Task.plan d) d T e i = holds D (w.sessionView Task.plan d) d T e i := by
  let _ := Bad.of D
  simp only [holds, SessionView.holds, World.sessionView, World.peerRun, World.frozen, List.find?_map, comp_def]
  rcases q : List.find? _ w.runs with _ | a
  · rfl
  · have p := List.find?_some q
    obtain rfl : a.party = i := (of_decide_eq_true p).1
    simp only [Option.map_some, Option.elim, PartyState.mk.injEq, and_true]
    funext x
    by_cases c : x ∈ D <;> simp [World.own, corrupt_of, c, m]
    split_ifs <;> rfl
theorem pads_congr {r : Finset (Party G)} {u : Use} {v v' : Party G → Vals} (e : ∀ a ∉ D, v a = v' a) :
    @movePads (Bad.of D) G r u h v = @movePads (Bad.of D) G r u h v' := by
  funext a b u'
  simp only [movePads_apply, moveArc, corrupt_of]
  split_ifs with x y z
  · rw [e a (mem_sdiff.1 (mem_of_mem_erase y.2.1)).2]
  · rw [e b (mem_sdiff.1 (mem_of_mem_erase z.2.1)).2]
  all_goals rfl
theorem source_stands (m : i ∉ D) : source D j d i ∉ D := by
  have l (E : Finset (Party G)) {x} (q : x ∈ ((d.task.holders \ E).sort (· ≤ ·)).take (d.task.f + 1)) : x ∉ E :=
    (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take q))).2
  unfold source
  dsimp only
  split_ifs
  · rcases List.mem_cons.1 (List.getLastD_mem_cons (l := ((d.task.holders \ insert j D).sort (· ≤ ·)).take (d.task.f + 1)) (a := i)) with q | q
    · rwa [q]
    · exact fun c => l _ q (mem_insert_of_mem c)
  · rw [List.getD_eq_getElem?_getD]
    cases q : (((d.task.holders \ D).sort (· ≤ ·)).take (d.task.f + 1))[List.idxOf i _]? with
    | none => exact m
    | some x => exact l _ (List.mem_of_getElem? q)
  all_goals exact m

/-- The patch of one session as it is written equals the patch that moves no cover and reads the runs as they stand. -/
theorem mends (w : World G) (y) (ω : Coins G) (π r) (hG : G.Fit) (ht : d.task.Ok) :
    coins D j ((w.frozen D D).sessionView Task.plan d) d κ y { ω with T := π, round := r } =
      { mended D j (w.sessionView Task.plan d) d { y with k := 0 } ω π with round := r } := by
  cases q : (d.task.holders \ insert j D).min with
  | top => simp only [coins, mended, q]; rfl
  | coe h =>
    have e {i} (m : i ∉ D) := holds_frozen (d := d) w m
    generalize (w.frozen D D).sessionView Task.plan d = S' at e
    generalize w.sessionView Task.plan d = S at e
    have e₃ : third D j S' d κ h (delta d y.total) π ω.dith = repadded D S d h ω.dith π (shifted D j d y.total π) := by
      unfold third repadded
      rw [mid_eq hG ht]
      exact congrArg _ (sum_congr rfl fun n _ => pads_congr fun a m => by simp only [Patch.gap, speech, e m])
    have e₅ : fifth D j S' d κ h (delta d y.total) π ω.dith =
        rerounded D j S d h ω.dith π (repadded D S d h ω.dith π (shifted D j d y.total π)) := by
      unfold fifth fourth rerounded
      dsimp only
      rw [e₃]
      have o {i} (m : i ∉ D) (n : ℕ) : origin D j d n i ∉ D := by unfold origin; split_ifs; exacts [source_stands m, m]
      rw [pads_congr (D := D) (u := .rounding) (v := fun _ => cut _ _) fun a m => by simp only [e (o m _), e m]; rfl]
      exact congrArg _ (pads_congr fun a m => by rw [e m, e m]; rfl)
    rw [coins_eq _ _ q, patched]
    dsimp only
    rw [e₅]
    simp only [mended, q, WithTop.some, Option.elim_some]
    unfold late relate
    dsimp only
    rw [← add_assoc]
    by_cases u : Role D j d.task
    · rw [if_pos u, if_pos u, if_pos (c := Patch.Role D j d) u, if_pos (c := Patch.Role D j d) u]; rfl
    · rw [if_neg u, if_neg u, if_neg (c := Patch.Role D j d) u, if_neg (c := Patch.Role D j d) u]; rfl
end MoulinHelped.Adaptive.Stored
