import Sylvanite.Proof.Math.Protocol.Bytes.Main
import Sylvanite.Proof.Math.Protocol.Watch
/-!
Bounds on the number of queries of lifted computations, `firstSome`, `forFin` and seeded key generation.
-/
open PMF ENNReal
namespace Sylvanite.Seeding
open Suite Bridge Privacy Suite.Watch
open Sylvanite.Comp hiding pure
variable {S : Suite} {Z : Seeding S} {α : Type} {Bq A : Type} [Fintype A] [Nonempty A]
  [DecidableEq Bq] (β : Bridge Bq A Z.Q Z.R) {Dcl Dpk} {ε : ℝ≥0∞}

namespace BW
theorem qb_lift {c : S.M α} {n} (h : c.QBound n) : (Z.lift c).QBound (3 * n) := by
  refine Cost.subst (fun q => ?_) (h.smul 3)
  by_cases hq : ∀ pk π, q ≠ .inl (.kid pk π)
  · rw [base_of hq]; exact (Cost.ask _).mono (by simp)
  · push Not at hq; obtain ⟨pk, π, rfl⟩ := hq
    exact .bind' (Cost.ask _) (fun _ => .bind' (Cost.ask _) (fun _ => Cost.ask _) (Nat.le_refl 2))
      (Nat.le_refl 3)

theorem qb_firstSome {Q R} {T : Type} {c : T → Comp Q R (Option α)} {m} (h : ∀ t, (c t).QBound m)
    (l : List T) : (firstSome c l).QBound (l.length * m) ∧ (firstSomeN c l).QBound (l.length * m) := by
  induction l with
  | nil => exact ⟨.pure _ _, .pure _ _⟩
  | cons t l ih =>
    constructor <;>
      refine .bind' (m := l.length * m) (h t) (fun o => ?_) (by simp [Nat.succ_mul, add_comm]) <;>
      cases o
    exacts [ih.1, .pure _ _, ih.2.map _, .pure _ _]

variable {cp cv cpk cvk : ℕ}

theorem qb_forFin {Q R} {n : ℕ} {c : Fin n → Comp Q R α} (h : ∀ i, (c i).QBound 1) :
    (forFin c).QBound n := (cost_forFin (w := fun _ => 1) (m := 1) h).mono (by simp)

theorem qb_keyGen (hZ : Z.Faithful Dcl Dpk ε) (hK : S.pk.Costs cpk cvk) (seed) :
    (Z.keyGen seed).QBound (S.P.keyTries * (3 * cpk + 8)) := by
  refine .bind' (m := 3 * ((List.finRange S.P.keyTries).length * (cpk + 2)))
    (.bind (qb_forFin fun _ => Cost.ask _) fun _ => qb_forFin fun _ => Cost.ask _)
    (fun ts => qb_lift (qb_firstSome (fun a => Cost.map ?_ _) _).1) (by simp; ring_nf; omega)
  refine .bind' (m := cpk + 1) (Cost.ask _) (fun r => ?_) (by omega)
  dsimp only
  split
  · split_ifs
    · split
      · refine .bind (qb_pk ((hZ.pk .. ▸ hK.prove ..).of_sample _)) fun π => ?_
        split
        exacts [.bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1), .pure _ _]
      · exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

end BW
end Sylvanite.Seeding
