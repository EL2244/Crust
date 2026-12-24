import RimeCapped.Proof.Any.Rejection.ToSimLink
import RimeCapped.Proof.Rejection.Shift
/-! # The response in the box is the sum of the nonces, moved by c times the rounded piece -/
noncomputable section
namespace RimeCapped.Any.Teams.Follow
open Classical Finset Function Real Common Row
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} {A : Mat} {key : Key G}

/-- The Gaussian of a sum of h nonces on a coset. -/
def onSum (ρ : Row) (h : ℕ) (A : Mat) (u : Centre) (I : Places ρ.m) (w : Vec 6 Fq) : PMF Pair := onCoset (ρ := ρ.summed h) 0 A u I w
theorem onSum_shift {ρ : Row} (F : RimeCapped.Fit ρ κ) {h : ℕ} (h0 : 0 < h) (A : Mat) (u : Centre) (I : Places ρ.m) (w : Vec 6 Fq) (s : Pair) :
    (onSum ρ h A u I w).map (· + s) = onSum ρ h A (u + cast s) I (w + image A s) := by
  obtain ⟨v1, vB, vA⟩ := F.variances
  have hr : (0 : ℝ) < h := Nat.cast_pos.2 h0
  have h1 : √((1 - 0) * (ρ.summed h).V1) ≠ 0 := (sqrt_pos.2 (by simp only [summed]; positivity)).ne'
  have h2 (p : Place) : √(var (ρ := ρ.summed h) I p - 0 * (ρ.summed h).VB) ≠ 0 := (sqrt_pos.2 (by
    have := vB.trans vA
    simp only [var, summed, zero_mul, sub_zero]; split_ifs <;> positivity)).ne'
  have e := Reject.indep₂_map_add (u1 := u.1) (u2 := u.2) (fun _ => h1) h2 s
  have t : (fun y : Pair => image A y = w) = fun y : Pair => image A (Equiv.addRight s y) = w + image A s := funext fun y => by
    rw [Equiv.coe_addRight, image_add, add_left_inj]
  unfold onSum onCoset
  rw [t]
  refine (Reject.given_map_equiv _ (Equiv.addRight s) (image A · = w + image A s)).trans ?_
  rw [Equiv.coe_addRight, e]; rfl
theorem centre_moved (ρ : Row) (c : Challenge) (x : Pair) (d : Centre) :
    turn ρ.υ1 ρ.υ2 c (real x) - turn 1 1 c (near x) + -ρ.shift c d =
      -ρ.shift c (real x + d) + cast (scale c (nearest x).1, scale c (nearest x).2) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [shift, turn, near, cast, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, scale_sub, scale_add,
      Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cast_scale] <;> ring
/-- The law that the box draws from, for the indices and refinements a of the members. -/
theorem box_law (F : Fit G κ ℓ) (R : Rests) {t : Shared G} {T : Crew G} {a : Name G → Held G.ρ} (I : Places G.ρ.m)
    (hw : ∀ l ∈ T.S.honest, ((t.log.attempts (l, T.num l)).map (·.val.w)).getD 0 = point (a (l, T.num l)).1 + modq (a (l, T.num l)).2) :
    onSum G.ρ #T.S.honest A (turn G.ρ.υ1 G.ρ.υ2 T.val (real (key.piece G.C)) - turn 1 1 T.val (near (key.piece G.C)) +
        -G.ρ.shift T.val (∑ l ∈ T.S.honest, key.shown.rest l T.S)) I
      (scale T.val (img A key) + ∑ l ∈ T.S.honest, point (a (l, T.num l)).1 + modq (∑ l ∈ T.S.honest, (a (l, T.num l)).2)) =
      (summedLaw A key t T I).map (· + lifted key T.val) := by
  have ne := honest_nonempty F T.S
  refine Eq.trans ?_ (onSum_shift F.row.1 ne.card_pos A _ I _ (lifted key T.val)).symm
  rw [centre_moved, (R G key T.S ne).1, sum_congr rfl hw, sum_add_distrib, modq_sum, lifted, image_scale, add_assoc, add_comm (scale _ _)]
theorem response_eq (F : Fit G κ ℓ) (R : Rests) (T : Crew G) (z : Pair) :
    response key T z = (z + lifted key T.val).1 + ∑ l ∈ T.S.honest, scale T.val (key.shown.answering l T.S) := by
  rw [response, ← scale_sum, ← scale_sum, (R G key T.S (honest_nonempty F T.S)).2, scale_add, ← add_assoc]; rfl
end RimeCapped.Any.Teams.Follow
