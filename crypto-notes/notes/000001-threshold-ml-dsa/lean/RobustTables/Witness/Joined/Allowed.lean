import RobustTables.Witness.Joined.Met
import RobustTables.Witness.Joined.Records
import RobustTables.Proof.Joined.RowsShape

/-! # Joined accounts beside the run: caps of five levels allow each honest statement -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (flat Allowed Admitted onRun wider joinedRun)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {θ : Name → List J.Bundle} {U : Sets p.Party p.f}
  {Γ : Scheme} {n : ℕ}

/-- The rows and the folded products of the statement, in the ring of words. -/
def size (C : Finset p.Party) (S : J.Statement) : ℕ := (flat C S .word).all.length + (S .word).count
namespace KnitFits
variable (fits : KnitFits J θ C U Γ n)
include fits
theorem rounds (b : Name) : Course.Sight.rounds J.R b ≤ 6 := by
  rw [Course.Sight.rounds, fits.run.folds]; split_ifs <;> simp
/-- The account on a record with at most six messages is allowed. -/
theorem allowed (b : Name) (j : p.Party) (r : J.Record) (len : r.said.length ≤ 6) : Allowed C (J.account b j r) := by
  obtain ⟨cap, wide, deep, blocks⟩ := fits.caps
  have := fits.bundles b
  rw [fits.rule]
  refine Knots.allowed_of_room b j θ r fits.fine.ok fits.ok.toOk fits.holders len (by omega) wide.ge fun k hk pos => ?_
  rw [blocks, deep]
  exact five_levels pos (by omega)
/-- Its rows and folded products together stay under `2^17`. -/
theorem small (b : Name) (j : p.Party) (r : J.Record) (len : r.said.length ≤ 6) : size C (J.account b j r) ≤ 2 ^ 17 := by
  have rows : (flat C (J.account b j r) .word).all.length ≤ J.Y.cap := ((fits.allowed b j r len).1 .word).1
  have z : #(J.R.zone b) ≤ 9 := by have := Knots.zone_le b fits.fine.ok fits.ok.course; have := fits.fine.ok.holders.1; have := fits.holders; omega
  have count := Knots.count_joined b j θ r
  rw [fits.caps.1] at rows
  rw [size]
  rw [fits.rule] at rows ⊢
  omega
/-- The account with no shared factor is refused, on a record of a preparer with a message of round 1 for an attempt. -/
theorem refused {b a : Name} {j : p.Party} (ha : a ∈ X.attempts b) (hj : j ∈ X.crew b) (r : J.Record) {y} (hy : y ∈ r.said) (new : y.1.said = []) :
    ¬ Allowed C fun c => Groups.lone (onRun b j r c) := fun h => by
  refine (unjoined_refused (C := C) fits.ok.course ha hj r hy new (fits.caps.2.2.1.le.trans (by decide))).1 ⟨fun c => (Knots.ok_lone _ _).1 (h.1 c), ?_⟩
  have := h.2
  rwa [Knots.flat_lone] at this
end KnitFits

variable (J C) in
/-- At each end of each adversary from the first state, whatever answers its calls, the account on each record is allowed and has at most `2^18` rows and folded products, while
the account with no shared factor is refused for a preparer of a batch with an attempt. The four statements on values of the game below are allowed too. -/
def AllowsAll (U : Sets p.Party p.f) : Prop :=
  (∀ w t N key (α : Type) (A : J.Player C α), Leaves (fun y => ∀ j b r, y.2.2.1 j b = some r → Allowed C (J.account b j r) ∧ size C (J.account b j r) ≤ 2 ^ 18 ∧
      (j ∈ X.crew b → X.attempts b ≠ [] → ¬ Allowed C fun c => Groups.lone (onRun b j r c)))
    (A.serve (host U w t N key) (Knitting.first J C, fun _ _ => none, {}))) ∧
  ∀ a F j c, Allowed C fun r => Groups.lone (wider (J := J.toJoint) (Sworn.statementOf J.Y a F j c) r)
theorem KnitFits.allowsAll (fits : KnitFits J θ C U Γ n) : AllowsAll J C U := by
  refine ⟨fun w t N key _ A => Recording.lv_mono (records_short U w t N key A) fun _ h j b r e => ?_,
    fun a F j c => Knots.allowed_lone (Rowing.widerAdmitted p X J.toJoint C U.1 _ a F j c fits.fine fits.ok.toOk)⟩
  obtain ⟨len, y, hy, new⟩ := h j b r e
  have six := len.trans (fits.rounds b)
  refine ⟨fits.allowed b j r six, (fits.small b j r six).trans (by norm_num), fun hj hb => ?_⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hb
  exact fits.refused ha hj r hy new

/-- **The premises of the game with joined accounts are met, and caps of five levels refuse no honest statement,** among 4 holders beside 1 and among 25 beside 8, for each
scheme, each length of digests, each set of at most `f` corrupt holders and each list of at most 9,216 bundles a batch. The rule is the joined account of a run, and the caps are
`2^16` rows, 9 inputs and 5 levels. Each account of a run has at most `2^18` rows and folded products, the cap of specs/exact-robust.md. Its products one by one
are not bounded so. The same caps refuse the account whose
products are not joined. -/
theorem joined_premises_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)],
    ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁), (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧
      ∀ (Γ : Scheme) (n : ℕ) (C : Finset p.Party), #C ≤ p.f → ∃ (U : Sets p.Party p.f) (J : X.Joint), J.R.most = 36 ∧
        ∀ θ : Name → List J.Bundle, (∀ b, (θ b).length ≤ 9216) → KnitFits ⟨J, joinedRun θ⟩ θ C U Γ n ∧ AllowsAll ⟨J, joinedRun θ⟩ C U := fun x hx =>
  let ⟨p, d, X, i, k, e, h, all⟩ := knit_met x hx
  ⟨p, d, X, i, k, e, h, fun Γ n C hC => let ⟨U, J, fits⟩ := all Γ n C hC; ⟨U, J, fits.1, fun θ few => ⟨fits.2 θ few, (fits.2 θ few).allowsAll⟩⟩⟩

end RobustTables.Witness.Knitted
