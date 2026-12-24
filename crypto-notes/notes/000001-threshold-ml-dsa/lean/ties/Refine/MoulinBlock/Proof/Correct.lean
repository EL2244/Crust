import Refine.MoulinBlock.Proof.HonestSign
import Block.Proof.Core.AlgebraTry
import Moulin.Correct.Main
/-! # Signing on true shares is correct -/
noncomputable section
namespace Refine.MoulinBlock.Honest
open Common _root_.Moulin Classical Finset
open _root_.MoulinUnaided (Attempt keyVec offsetVec unitAt assemble attemptClaims vCoef vConst AttemptRow)
open Refine.MoulinUnaided (Gives gives_pick)
open Refine.MoulinUnaided.Wire hiding signing outcome outcomes Finishes Possible Begin
open _root_.Block (Fetched packed pubDigits Try.errors_eq_zero Try.sum_test row_scales)

theorem list_sum {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ((List.range n).map f).sum = ∑ j : Fin n, f j := by
  rw [← sum_range]; induction n <;> simp [List.range_succ, sum_range_succ, *]
theorem first_sum {M : Type} [AddCommMonoid M] {n : ℕ} (h : 0 < n) (x : M) :
    ∑ j : Fin n, (if decide (j.val = 0) = true then x else 0) = x := by
  rw [sum_eq_single (⟨0, h⟩ : Fin n) (fun j _ e => if_neg fun c => e (Fin.ext (of_decide_eq_true c))) (by simp)]; simp
theorem sum_shares {κ α : Type} [Fintype κ] {n : ℕ} (h : 0 < n) (c : κ → Fp) (T : Fin n → κ → Fp) (x : Fp) (o : Fin n → Option (α × Fp)) (p)
    (e : ∀ j, o j = some (p, ∑ k, c k * T j k + if decide (j.val = 0) = true then x else 0)) :
    ∑ j, ((o j).map (·.2)).getD 0 = x + ∑ k, c k * ∑ j, T j k := by
  simp only [e, Option.map_some, Option.getD_some, sum_add_distrib, first_sum h, mul_sum]
  rw [sum_comm, add_comm]
theorem app_unitAt (A : Mat) (j) : A.app (unitAt j) = column A j := by
  funext c
  simp only [Mat.app, ringMul, unitAt, column, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and]
  simp
attribute [local irreducible] ranked sampleInBall take in
theorem pick_is {H A mu w p} (h : Gives H (pick call A mu w) (some p)) :
    p.ct = take 48 (H (mu ++ w1Encode (bucket (offsetBy A w p.offset)))) ∧ p.c = sampleInBall (H p.ct) := by
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 (h.unique (gives_pick A mu w)).symm
  exact ⟨rfl, rfl⟩
attribute [local irreducible] weight hintsFor size sampleInBall take scale centred offsetVec bucket phase pick liftVec
  linearForm cross gram Moulin.Accepts embed reduce vCoef vConst Finset.sum in
theorem correct : Correct := by
  intro set H rho A s msg n me ks β pub a fc u p ρ pk x y W y₀ z σ n0 n1 hb hp hk e1 e2 e3 hpick acc b1 b2 b3
  let d := keyVec s - β.M.1
  simp only [sum_range] at hb hk
  have part {M : Type} [AddCommMonoid M] (φ : Block.BatchShare →+ M) : ∑ j : Fin n, φ (me j).batch = φ (β.total ρ) := by
    rw [← hb, map_sum]
  have hS : ∑ j : Fin n, ((me j).batch.2.2 a).1 = Moulin.total (x.carried ρ β.M.1) x.Δ :=
    part ⟨⟨fun b => (b.2.2 a).1, rfl⟩, fun _ _ => rfl⟩
  have hT (k) : ∑ j : Fin n, ((me j).batch.2.2 a).2.1 k = x.test ρ β.M.1 k := part ⟨⟨fun b => (b.2.2 a).2.1 k, rfl⟩, fun _ _ => rfl⟩
  have hW : ∑ j : Fin n, ((me j).batch.2.2 a).2.2 = x.mw := part ⟨⟨fun b => (b.2.2 a).2.2, rfl⟩, fun _ _ => rfl⟩
  have mu (f : Fixed) (e : f.pk = pk) : f.mu H msg = Correct.mu H pk msg := by
    rw [Fixed.mu, e]; exact value_eq ((Gives.call _).bind ((Gives.call _).bind (.pure _)))
  have share (f : Fixed) (t : Item) (e : f.pk = pk) (e' : t.a.pub = pubDigits A pub) : shareV H f msg t W =
      some (p, ∑ k, vCoef (rowOf f.k) p.c f.d k * t.a.test k + if f.first then vConst (rowOf f.k) p.c f.d else 0) := by
    rw [shareV, Attempt.openV, e', mu f e, e, ← mu fc e1]
    exact value_eq (hpick.bind (.pure _))
  let v := vConst ρ p.c d + ∑ k, vCoef ρ p.c d k * x.test ρ β.M.1 k
  let claims := attemptClaims ρ d p.c x.mw v
  have clean : x.errors ρ β.M.1 d p.c x.mw v = 0 := (Try.errors_eq_zero ..).2
    ⟨rfl, rfl, by rwa [show v = _ from Try.sum_test x (row_scales (kit := kitOf set.size)) p.c (add_sub_cancel ..)]⟩
  have main := honest_attempt H (rho, A) s msg (Fin n) (fun j => y j) (fun j => ks j) 3
    ![A.app y₀.1 + y₀.2, rot (p.offset.val : ZMod 512) (column A 0), rot ((p.offset.val / 512 : ℕ) : ZMod 512) (column A 1)]
    (y₀.1 + offsetVec p.offset) y₀.2 AttemptRow AttemptRow.Mask _ _ (fun j => ((me j).batch.2.2 a).1) claims (by simpa using n1) le_rfl hk
    (by unfold offsetVec; simp only [Fin.sum_univ_three, app_add, app_rot, app_unitAt]; simp; abel) hS (congrFun clean)
  have w₁ : Correct.committed (n := 3) A (fun j : Fin n => y j) ![A.app y₀.1 + y₀.2, rot (p.offset.val : ZMod 512) (column A 0),
      rot ((p.offset.val / 512 : ℕ) : ZMod 512) (column A 1)] = bucket (offsetBy A (unpack W + pubDigits A pub) p.offset) := by
    simp only [Correct.committed, offsetBy, Fin.sum_univ_three, W, sum_range, add_assoc]; rfl
  obtain ⟨hct, hc⟩ := pick_is hpick
  rw [mu fc e1] at hct
  dsimp only at main
  rw [w₁, show Correct.challenge H _ msg _ = p.c by rw [hc, hct]; rfl] at main
  obtain ⟨ez, ok⟩ := main
  have ez' : z = _ := (congrArg (· + _ + _) (sum_range _)).trans ez.symm
  have sig : Correct.signature H pk msg (bucket (offsetBy A (unpack W + pubDigits A pub) p.offset)) z = σ := by
    simp only [Correct.signature, Correct.challenge, Correct.commitHash, σ, ← hct, ← hc]
  rw [← ez', sig] at ok
  replace ok : Gives H (accepts call 55 pk msg σ) True := ok b1 (by simpa only [sum_range] using b2) b3
  have eW : ∑ j : Fin n, Fixed.shareW ⟨true, j.val = 0, set.size, pk, d, ks j⟩ ⟨W - x.mw, y₀.1, (me j).attempt (j.val = 0) A a⟩ = W := by
    simp only [Fixed.shareW, Attempt.openW, Fetched.attempt, sum_add_distrib, hW, first_sum n0, add_sub_cancel]
  have eV : ∑ j : Fin n, ((shareV H ⟨true, j.val = 0, set.size, pk, d, ks j⟩ msg ⟨W - x.mw, y₀.1, (me j).attempt (j.val = 0) A a⟩ W).map
      (·.2)).getD 0 = v := by
    have one (j : Fin n) := share ⟨true, j.val = 0, set.size, pk, d, ks j⟩ ⟨W - x.mw, y₀.1, (me j).attempt (j.val = 0) A a⟩ rfl
      (congrArg (pubDigits A) (hp j j.2))
    exact (sum_shares n0 (vCoef ρ p.c d) (fun j => ((me j).batch.2.2 a).2.1) (vConst ρ p.c d) _ p one).trans
      (congrArg (vConst ρ p.c d + ·) (sum_congr rfl fun k _ => congrArg _ (hT k)))
  simp only [outcome, list_sum]
  simp only [d] at eW eV
  rw [eW, share fc u e1 e2, Option.bind_some]
  dsimp only
  rw [eV, Fixed.signature, e1, e2, e3]
  refine value_eq ?_
  unfold assemble
  dsimp only
  rw [add_assoc, show reduce _ + _ = z by
    rw [ez']; simp only [Correct.response, Fixed.shareZ, Attempt.respond, shareCheck, Attempt.openCheck, Fetched.attempt, sub_sub_cancel]; rfl]
  exact ok.bind (by rw [if_pos trivial]; exact .pure _)
end Refine.MoulinBlock.Honest
