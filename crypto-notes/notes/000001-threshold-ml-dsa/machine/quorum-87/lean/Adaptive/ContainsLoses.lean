import Adaptive.ContainsMore
import Moulin.ContainsLoses
/-! Controls: the machine fixedKey loses the games under adaptive corruption with chance 1 and the flag down, and its twin does not lose to the
same play. No theorem on security uses them. -/
namespace Threshold.Moulin.Contains
open Skel Classical Control
open E2E (Y)
variable {W : Num → Com}

/-- The chances of the static play A, with the flag down: plain, with the coins of make revealed, and with a clock. -/
noncomputable def lateDown (m : Machine XQ Lang.Store) (W : Num → Com) (C : Clock) (A : Adv XQ) : List Rat :=
  [chance (stepA m) (W, start _, ()) (fun o s => down m s.1 (o, s.2.1)) (raised A),
    chance (shown some fun x => stepA (m.fix x)) ((W, start _, ()), fun _ => []) (fun o s => down m s.1.1 (o, s.1.2.1)) (raised A),
    chance (stepTA m C) (W, start _, {}) (fun o s => downT m s.1 C (o, s.2)) (raised (A.mapQ .base))]
theorem lateDown_eq (m : Machine XQ Lang.Store) (C : Clock) (A : Adv XQ) :
    let x := (((A.via (step m W) (start _)).bind (down m W)).run (lazy (MM.univ Y)) []).Pr (·.1)
    lateDown m W C A = [x, x, ((((A.mapQ .base).via (stepT m W C) (start _, {})).bind (downT m W C)).run (lazy (MM.univ Y)) []).Pr (·.1)] := by
  intro x
  have a : chance (stepA m) (W, start _, ()) (fun o s => down m s.1 (o, s.2.1)) (raised A) = x := by
    refine (raised_case (even0 m) _ (fin' := fun r => down m W (r.1, r.2.1)) (fun _ _ _ => rfl) A _ _ owned_start).trans ?_
    unfold step0
    rw [unit_via (step m W), Orc.map_bind']
  have b := shown_raised m (lazy (MM.univ Y)) (fun o s => down m s.1 (o, s.2.1)) A (W, start _, ()) (fun _ => []) []
  have c := raised_case (W := W) (evenT m C) (lazy (MM.univ Y)) (fin := fun r => downT m r.2.1 C (r.1, r.2.2)) (fin' := downT m W C)
    (fun _ _ _ => rfl) (A.mapQ .base) (start _, {}) [] owned_start
  exact List.cons_eq_cons.2 ⟨a, List.cons_eq_cons.2 ⟨b.trans a, List.cons_eq_cons.2 ⟨c, rfl⟩⟩⟩
/-- **A known key loses these games, and the twin does not.** -/
theorem fixedKey_late (hW : ∀ d, (W d).Fit) {p : Id} (hp : Honest W p) (M : Octets) (hM : M.nat ≠ []) (C : Clock) (l : 0 < C.life) :
    (∀ x ∈ lateDown fixedKey W C (forger W p M), 1 ≤ x) ∧ ∀ x ∈ lateDown noKey W C (forger W p M), x ≤ 0 := by
  have a := le_of (fixedKey_loses hW hp M hM).symm
  have b := noKey_stands (W := W) p M C
  simp only [lateDown_eq, List.forall_mem_cons]
  exact ⟨⟨a, a, fixedKey_clock hW hp M hM C l, nofun⟩, b.1, b.1, b.2, nofun⟩
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.fixedKey_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.fixedKey_late
