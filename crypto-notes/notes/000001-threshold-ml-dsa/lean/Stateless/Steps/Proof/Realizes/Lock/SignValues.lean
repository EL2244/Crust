import Stateless.Steps.Proof.Realizes.Lock.Rounds
import Stateless.Steps.Proof.Realizes.Lock.SignReads
import Stateless.Proof.Sessions.Respond.Link
/-! # The values of a real evaluator against the true ones

With true `g` and `w₁`, a real evaluator reads the true values on the listed attempts. Its tags are the true ones moved by the dealer's
errors, and a claim of `J` passes under the real keys exactly if the shifted claim passes under those of the game of sessions. -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak (cOf)
open Stateless.Sessions (Item Poly Tag Book label maskAt itemTags expectedTag partOf trueView claimOf seen total_eq_sum
  expectedTag_true)

variable {P : Setup} {X : Fix P} {b : Book} {x x' : Ctx} {o : Rounded} {m : Shown}
theorem exact_values (mu : Bytes) : Exact (X.values mu) where
  ok p W i ps := by
    simp only [values, Sessions.trueValues, claimOf, expectedTag]
    exact sum_congr rfl fun q hq => by rw [if_pos hq]
  one p W i cl d h k := by
    have : cl.tag + ∑ p ∈ cl.ps, d p = cl.tag := k.trans h.symm
    unfold moveTag; rw [this]
theorem xi_maskAt (l W i p) : X.xi l W (maskAt i p) p = X.xi l W i p := by
  cases p <;> simp [maskAt, xi, Sessions.itemPart, Sessions.polys]
theorem gave_eq (l W i p) : X.gave l W i p = X.G (l, W, maskAt i p) p := by cases p <;> rfl
/-- The tag that a verifier expects of `J` in the game of sessions is the real one, shifted. -/
theorem Ok.expected (hX : X.Ok) (l W i c ps v) : expectedTag (X.κ' X.J W) l i c ps v = expectedTag (X.κ X.J W) l i c ps v +
    ∑ p ∈ ps, (itemTags (X.κ' X.J W) l i (X.xi l W i) - X.gave l W i) p := by
  unfold expectedTag
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have e (y) : Sessions.applyChi (X.κ X.J W) p y = Sessions.applyChi (X.κ' X.J W) p y := by
    unfold Sessions.applyChi; rw [(hX.lasting W).1]
  rw [hX.masks, xi_maskAt, e, e, (hX.lasting W).2, Pi.sub_apply, gave_eq, itemTags]
  abel
theorem shown_attempts {s : Sess} (k : s.kind = .attempts) (mu : Bytes) : X.shown s.blank mu =
    (fun i k => if s.S.Lists i then ((X.values mu).w1 i k).val else 0, fun i => if s.S.Lists i then
      if X.J = s.S.E₁ then itemTags (X.κ' X.J s.S.E₂) (label mu) i (X.xi (label mu) s.S.E₂ i)
      else if X.J = s.S.E₂ then itemTags (X.κ' X.J s.S.E₁) (label mu) i (X.xi (label mu) s.S.E₁ i) else 0 else 0) := by
  unfold shown; rw [show s.blank.kind = .attempts from k]; rfl
/-- The two evaluators and the dealer are three parties. -/
theorem roles {s : Sess} (v : s.S.Distinct) {y : Place} (hy : y ≠ 0) : s.party (across y) ≠ s.party y ∧ s.S.D ≠ s.party (across y) ∧
    ((s.party y = s.S.E₁ ∧ s.party (across y) = s.S.E₂) ∨ (s.party y = s.S.E₂ ∧ s.party (across y) = s.S.E₁)) := by
  obtain rfl | rfl : y = 1 ∨ y = 2 := by revert y; decide
  exacts [⟨v.2.2.symm, v.2.1, .inl ⟨rfl, rfl⟩⟩, ⟨v.2.2, v.1, .inr ⟨rfl, rfl⟩⟩]
variable (X) in
/-- The values of the real evaluator. -/
abbrev own (x : Ctx) (o : Rounded) := ownValues X.H X.A X.pk X.key X.F X.κ x o
variable (X) in
/-- The move of the other evaluator's claims: the shift if it is `J`, and else none. -/
def moveOf (x : Ctx) (m : Shown) : Item → Poly → Tag := if x.sess.party (across x.me) = X.J then X.shift x m else 0

theorem Agree.mirrors (hX : X.Ok) (h : X.Agree b x x' o m) : Mirrors x.sess.S (x.sess.party x.me) (x.sess.party (across x.me))
    (X.own x o) (X.values (muOf X.H X.pk x.sess.S.msg)) (dealerErrors X.A X.J X.n x') (X.moveOf x' m) := by
  obtain ⟨y, s, l, g, tags⟩ := x
  obtain ⟨y', s', l', g', tags'⟩ := x'
  obtain ⟨same, place, valid, kind, lab, honest, hg, shw, out, htags, -⟩ := h
  dsimp only at *
  obtain ⟨rfl, rfl, rfl⟩ := same
  subst lab shw
  obtain ⟨ne, neD, ro⟩ := roles valid.1 place
  have w1 (i) (hi : s'.S.Lists i) : o.w1 i = (trueView X.H X.A X.s X.F (muOf X.H X.pk s'.S.msg) i).1 := by
    funext k
    simp only [Rounded.w1, out i (Sess.mem_list.2 hi), shown_attempts kind, if_pos hi, ZMod.natCast_val, ZMod.cast_id', id]
    rfl
  have κe := (hX.named _ honest).1.trans (hX.named _ honest).2.symm
  refine ⟨w1, fun i hi => hg i (Sess.mem_list.2 hi), fun i hi cl => ?_, fun i hi ps => ?_, fun i j hj => if_neg hj, fun i hi cl => ?_⟩
  · have e := total_eq_sum X.H X.A X.s X.key X.F X.κ' (muOf X.H X.pk s'.S.msg) i hX.sum
    rw [← add_sum_erase _ _ (mem_univ (s'.party y'))] at e
    funext p
    unfold seen values
    rw [e]
    simp only [ownValues, if_true, w1 i hi, hg i (Sess.mem_list.2 hi), Pi.add_apply, Pi.zero_apply, Sessions.trueValues, Fix.g,
      Sessions.Session.label]
    abel
  · simp only [claimOf, moveTag, ownValues, if_neg ne, w1 i hi, values, Sessions.trueValues, Sessions.Claim.mk.injEq, true_and]
    rw [expectedTag_true _ _ _ _ _ (partOf _ _ _ _ _ _ _) (X.xi (s'.S.label X.H X.pk) (s'.party (across y')) i) (X.key (s'.party (across y')))
      fun _ _ => rfl, ← sum_add_distrib, κe]
    refine sum_congr rfl fun p _ => ?_
    unfold dealerErrors
    dsimp only
    split_ifs at htags ⊢ with hD
    · have hW := hD ▸ neD.symm
      rw [htags, ← hX.nonce _ _ _ hW, ← hX.attempt _ _ _ _ hW, ← (hX.named _ honest).2, Pi.sub_apply]
      unfold xi Sessions.Session.label
      abel
    · rw [htags i (Sess.mem_list.2 hi), Pi.zero_apply, add_zero, ← κe]; rfl
  · simp only [moveTag, ownValues, w1 i hi, values, Sessions.trueValues, moveOf]
    split_ifs with hW
    · rw [hW, hX.expected, shift]
      dsimp only
      rw [(valid.place (Sess.mem_list.2 hi)).2, shown_attempts kind]
      dsimp only
      rw [if_pos hi]
      rcases ro with ⟨a, c⟩ | ⟨a, c⟩
      · rw [if_neg (a ▸ honest.symm), if_pos (hW.symm.trans c), ← a]; exact (add_left_inj _).symm
      · rw [if_pos (hW.symm.trans c), ← a]; exact (add_left_inj _).symm
    · rw [(hX.named _ hW).1, (hX.named _ hW).2]; simp [Sessions.Session.label]
end Stateless.Steps.Ops.Fix
