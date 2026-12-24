-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyCheckWeigh`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheckRound
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyParts
import MoulinMajority.Adaptive.Static.Proof.Soundness.Count
open Cost Moulin MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums weightAt)
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
theorem tabulate_made : Made 100 fun g => ∀ (α : Type) E (r : _root_.Cost.Rep α) (y : α) [Blank r y] (l : List α) u, many r (2 ^ 22) l u →
    Ev E u (fun n => l.getD n y) (table r) g (2 ^ 30) := by
  apply Exists.intro; refine ⟨fun α E r y hy l u p => ?_, ?_⟩
  · have h1 := fun (z : Held (_root_.Cost.both (upto (2 ^ 22)) (table r : _root_.Cost.Rep (ℕ → α)))) (x : Held r) =>
      seek E (pair (pair u z.w) x.w) (z.a.1 + 1, Function.update z.a.2 z.a.1 x.a)
    refine (((ev_id p).walk (x := ((0 : ℕ), fun _ : ℕ => y)) (s₀ := fun _ s => s = pair (num 0) (num 0)) (c' := .pair (.num 0) (.num 0)) (m' := 3)
      (e := (l.length, fun n => l.getD n y)) (s₁ := _root_.Cost.both any (table r))
      (fun d s => _root_.Cost.both (upto (2 ^ 22)) (table r) (d.length, fun n => d.getD n y) s) ⟨_, _, rfl, rfl, le_rfl⟩
      (fun s e => e ▸ ⟨⟨rfl, by simp⟩, fun _ => (get_zero _).symm ▸ hy.out⟩) (fun d x t e w s q q' =>
        (h1 ⟨_, s, q'⟩ ⟨x, w, q⟩).as fun _ g => ⟨⟨by rw [List.length_append]; exact g.1.1, by have := done_lt e p.1; simp; omega⟩, fun n => ?_⟩)
      fun _ q => ⟨trivial, q.2⟩).comp (c' := .snd) (m' := 1) fun _ q => ⟨_, _, rfl, q.2, le_rfl⟩).le (by decide +kernel)
    have : r (Function.update (fun n => d.getD n y) d.length x n) _ := g.2 n
    show r ((d ++ [x]).getD n y) _
    rcases lt_trichotomy n d.length with h | rfl | h
    · rwa [Function.update_of_ne h.ne, ← List.getD_append _ [x] _ _ h] at this
    · simpa using this
    · rw [Function.update_of_ne h.ne', List.getD_eq_default _ _ h.le] at this
      rwa [List.getD_eq_default _ _ (by simpa using h)]
  · exact Sized.out.trans (by decide +kernel)

abbrev Seen := (List (Fp × Fp) × Fp) × Fp
abbrev seen : _root_.Cost.Rep Seen := _root_.Cost.both (_root_.Cost.both (many (_root_.Cost.both fp fp) 127) fp) fp
def spread (p : Kp) (y : Seen) : List (Kp × Kp) := y.1.1.map fun z => (z.1 • p, algebraMap Fp Kp z.2)
def flat (r : Kp) (L : List Seen) : List (Kp × Kp) := L.zipIdx.flatMap fun y => spread (r ^ (y.2 + 1)) y.1
def target (r : Kp) (L : List Seen) : Kp := (L.zipIdx.map fun y => (y.1.2 - y.1.1.2) • r ^ (y.2 + 1)).sum
theorem flat_snoc (r : Kp) (d : List Seen) (y : Seen) : flat r (d ++ [y]) = flat r d ++ spread (r ^ (d.length + 1)) y := by
  simp [flat, List.zipIdx_append]
theorem target_snoc (r : Kp) (d : List Seen) (y : Seen) : target r (d ++ [y]) = target r d + (y.2 - y.1.2) • r ^ (d.length + 1) := by
  simp [target, List.zipIdx_append]
theorem flat_length (r : Kp) (L : List Seen) : (flat r L).length = (L.map fun y => y.1.1.length).sum := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton d y ih => simp [flat_snoc, ih, spread]
theorem weighed_xy (a : Affine → Fp) (r : Kp) (l : List OpenedRelation) :
    xy (combined a r l) = fun n => (flat r (l.map (evalShown a))).getD n 0 := by
  funext n
  have : flat r (l.map (evalShown a)) = (l.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·)).map
      fun z => (a z.2.1 • r ^ (z.1 + 1), algebraMap Fp Kp (a z.2.2)) := by
    simp [flat, List.zipIdx_map, List.flatMap_map, List.map_flatMap, spread, evalShown, Function.comp_def]
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp only [xy, combined]; cases (l.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·))[n]? <;> rfl
theorem weighed_z (a : Affine → Fp) (r : Kp) (l : List OpenedRelation) : (combined a r l).z = target r (l.map (evalShown a)) := by
  simp [combined, target, List.zipIdx_map, evalShown, Function.comp_def]
def tagged (r : Kp) (L : List Seen) : List (Kp × Fp × Fp) := L.zipIdx.flatMap fun y => y.1.1.1.map (r ^ (y.2 + 1), ·)
theorem tagged_snoc (r : Kp) (d : List Seen) (y : Seen) : tagged r (d ++ [y]) = tagged r d ++ y.1.1.map (r ^ (d.length + 1), ·) := by
  simp [tagged, List.zipIdx_append]
theorem flat_tagged (r : Kp) (L : List Seen) : flat r L = (tagged r L).map fun z => (z.2.1 • z.1, algebraMap Fp Kp z.2.2) := by
  simp [flat, tagged, spread, List.map_flatMap, Function.comp_def]
theorem flat_made : Made 4000 fun g => ∀ E (r : Kp) (L : List Seen) u₁ u₂, Has four r u₁ → Has (many seen (2 ^ 22)) L u₂ →
    (flat r L).length ≤ 2 ^ 22 → Ev E (pair u₁ u₂) ((flat r L).reverse, target r L) (_root_.Cost.both (many (_root_.Cost.both four four) (2 ^ 22)) four) g (85 * 2 ^ 35) := by
  apply Exists.intro; refine ⟨fun E r L u₁ u₂ _ p hL => ?_, ?_⟩
  · have h1 := fun (z : Held (_root_.Cost.both four (_root_.Cost.both (many (_root_.Cost.both four (_root_.Cost.both fp fp)) (2 ^ 22)) four))) (x : Held seen) =>
      ev_pair (seek E (pair (pair (pair u₁ u₂) z.w) x.w) (z.a.1 * r)) (ev_pair
        ((seekAs E _ (x.a.1.1.map fun y => (z.a.1, y)) (many (_root_.Cost.both four (_root_.Cost.both fp fp)) 127)).revAppend (seek E _ z.a.2.1))
        (seek E _ (z.a.2.2 + (x.a.2 - x.a.1.2) • z.a.1)))
    have h2 := fun z : Held (_root_.Cost.both any (_root_.Cost.both (many (_root_.Cost.both four (_root_.Cost.both fp fp)) (2 ^ 22)) four) : _root_.Cost.Rep (Kp × List (Kp × Fp × Fp) × Kp)) =>
      seek E z.w (z.a.2.1.map fun y => (y.2.1 • y.1, algebraMap Fp Kp y.2.2), z.a.2.2)
    have len (d : List Seen) : (tagged r d).length = (flat r d).length := by rw [flat_tagged, List.length_map]
    refine (((ev_snd p.out).walk (x := (r, ([] : List (Kp × Fp × Fp)), (0 : Kp)))
      (s₀ := _root_.Cost.both four (_root_.Cost.both (many (_root_.Cost.both four (_root_.Cost.both fp fp)) (2 ^ 22)) four))
      (e := (r, (tagged r L).reverse, target r L)) (s₁ := _root_.Cost.both any (_root_.Cost.both (many (_root_.Cost.both four (_root_.Cost.both fp fp)) (2 ^ 22)) four))
      (fun d s => _root_.Cost.both four (_root_.Cost.both (many (_root_.Cost.both four (_root_.Cost.both fp fp)) (2 ^ 22)) four) (r ^ (d.length + 1), (tagged r d).reverse, target r d) s)
      (ev_pair (seek E _ r) (ev_pair evNil (seek E _ (0 : Kp)))) (fun s q => by simpa [tagged, target] using q) (fun d x t e w s q q' =>
        (h1 ⟨_, s, q'⟩ ⟨x, w, q⟩).as fun _ g => ⟨?_, ?_, ?_⟩)
      fun _ q => ⟨trivial, q.2⟩).comp fun u q => (h2 ⟨_, u, q⟩).as fun _ g => by rw [flat_tagged, ← List.map_reverse]; exact g).le (by decide +kernel)
    · simpa [pow_succ _ (d.length + 1)] using g.1
    · have : (tagged r (d ++ [x])).length ≤ 2 ^ 22 := by
        refine le_trans ?_ hL; rw [len, e, flat_length, flat_length]; simp
      rw [tagged_snoc, List.reverse_append] at *; exact g.2.1.le (by simp at this ⊢; omega)
    · rw [target_snoc]; exact g.2.2
  · exact Sized.out.trans (by decide +kernel)
theorem weighed_made : Made 5000 fun g => ∀ (G : Setup) E (x : Ctx G) (r : Kp) (l : List OpenedRelation) u₁ u₂, four r u₁ → seenAt x l u₂ →
    x.t.plan.products ≤ 2 ^ 22 → Ev E (pair u₁ u₂) (combined x.at r l) pairing g (86 * 2 ^ 35) := by
  apply Exists.intro; refine ⟨fun G E x r l u₁ u₂ p q e => ?_, ?_⟩
  · have h0 : (flat r (l.map (evalShown x.at))).length ≤ 2 ^ 22 := by
      refine le_trans ?_ (q.2.trans e); rw [flat_length, products]; simp [evalShown, Function.comp_def]
    have h1 := fun z : Held (_root_.Cost.both (many (_root_.Cost.both four four) (2 ^ 22)) four) =>
      ((seek E z.w z.a.1.reverse).comp fun u h => tabulate_made.spec _ E _ 0 _ u h).two (seek E z.w z.a.2)
    exact ((flat_made.spec E r _ u₁ u₂ ⟨p⟩ ⟨q.1⟩ h0).comp fun u h => (h1 ⟨_, u, h⟩).as (e' := combined x.at r l) (r' := pairing)
      fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨by rw [weighed_xy]; simpa [Val.fst] using g, by rw [weighed_z]; exact g'⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Early
