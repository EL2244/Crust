import Refine.PingoHelped.Proof.Honest.Base
import Refine.Pingo.Proof.Fold.Check
import Refine.Pingo.Proof.Fold.Down
import Refine.Pingo.Proof.Claim
import Pingo.Folding.Main
import Pingo.Relation.Main
import Pingo.Squares.Main
/-! # An honest folding has the check value zero -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo Refine.Pingo.Witness
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
variable {Γ : Family}

open Folding Common.Threshold.Witness
namespace Hz
theorem two_ne : (2 : F) ≠ 0 := fun h => by
  have : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
  exact absurd ((ZMod.natCast_eq_zero_iff 2 prime).1 this) (by decide +kernel)
theorem foldL_length : ∀ n l X Y μ h, (foldL n l X Y μ h).length = 2 * n + 1
  | 0, _, _, _, _, _ => rfl
  | n + 1, _, _, _, _, _ => by simp only [foldL, List.length_cons, foldL_length n]; omega
/-- Point on the prover's own values, with the coins that these values give, is zero on a true claim. -/
theorem zero (h0 : Dig) (V μ : ℕ → F × F) (x γ : F) : ∀ n l (c : Triple F), c.Holds (2 ^ n) →
    (∀ j < n, V (l + j) = ((foldL n l c.X c.Y μ (digests h0 V l))[2 * j]!, (foldL n l c.X c.Y μ (digests h0 V l))[2 * j + 1]!)) →
    x = (foldL n l c.X c.Y μ (digests h0 V l))[2 * n]! →
    point n (fun i => V (l + i)) (fun i => coinAt h0 V (l + i)) x γ (fun i => μ (l + i)) c = 0
  | 0, l, c, hc, _, hx => by
    have := holds_one.1 hc
    show γ * (c.X 0 - x) + x * c.Y 0 - c.Z = 0
    rw [hx, ← this]; simp [foldL]
  | n + 1, l, c, hc, hv, hx => by
    have t : ∀ {α : Type} (u : ℕ → α), Fin.tail (fun i : Fin (n + 1) => u (l + i)) = fun i : Fin n => u (l + 1 + i) :=
      fun u => funext fun i => by simp only [Fin.tail, Fin.val_succ]; congr 1; omega
    have v0 : V l = sent (2 ^ n) c.X c.Y (μ l) := by simpa [foldL] using hv 0 (by omega)
    have e : foldL (n + 1) l c.X c.Y μ (digests h0 V l) = (V l).1 :: (V l).2 :: foldL n (l + 1)
        (halve (2 ^ n) (coinAt h0 V l) c.X) (halve (2 ^ n) (coinAt h0 V l) c.Y) μ (digests h0 V (l + 1)) := by
      rw [foldL, ← v0]; rfl
    rw [point, t, t, t]
    refine zero h0 V μ x γ n (l + 1) _ ?_ (fun j hj => ?_) ?_
    · have := step_holds two_ne (k := 2 ^ n) (c := c) (by rwa [← pow_succ']) (coinAt h0 V l) (μ l)
      rwa [← v0] at this
    · have := hv (j + 1) (by omega)
      rw [e, show l + (j + 1) = l + 1 + j by omega, show 2 * (j + 1) = 2 * j + 1 + 1 by ring] at this
      simpa [Folding.step] using this
    · rw [hx, e, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]; simp [Folding.step]
theorem folding_eq (r P nm s masked μ) : let a := folds 0 (.first ⟨nm, P.sent.val, masked⟩); let g := claimOf r P s μ[18]! a.2
    folding r P nm s masked μ = foldL 9 0 g.X g.Y (fun l => (μ[2 * l]!, μ[2 * l + 1]!)) a.1 := by
  intro a g
  obtain ⟨t, b, e, ht⟩ := fixed_fold 9 0 g.X g.Y (fun l => (μ[2 * l]!, μ[2 * l + 1]!)) a.1
  simp only [Nat.zero_add] at e
  unfold Refine.Pingo.folding
  dsimp only
  rw [sure_pure (a := t) (by rw [fixed_map]; exact (congrArg (PMF.map Prod.fst) e).trans (PMF.pure_map ..)), listed, ht]
theorem check_eq (r P nm masked) (v : List F) : let a := folds 0 (.first ⟨nm, P.sent.val, masked⟩); ∃ γ, ∀ s μ, checkPoint r P nm s masked v μ =
    point 9 (pairs v) (fun i => coinAt a.1 (fun l => (v[2 * l]!, v[2 * l + 1]!)) i) v[18]! γ (pairs μ) (claimOf r P s μ[18]! a.2) := by
  intro a
  have lv := fixed_levels a.1 (fun l => (v[2 * l]!, v[2 * l + 1]!)) 9 0
  simp only [Nat.zero_add] at lv
  have e : Common.fixed (folds 0) (Folding.coins (S := shape 0) ⟨⟨nm, P.sent.val, masked⟩, pairs v, v[18]!⟩) = pure
      ⟨fun i => digests a.1 (fun l => (v[2 * l]!, v[2 * l + 1]!)) i, a.2, fun i => coinAt a.1 (fun l => (v[2 * l]!, v[2 * l + 1]!)) i,
        folds 0 (.last (digests a.1 (fun l => (v[2 * l]!, v[2 * l + 1]!)) 9) v[18]!)⟩ := by
    have : Common.fixed (folds 0) (Folding.coins (S := shape 0) ⟨⟨nm, P.sent.val, masked⟩, pairs v, v[18]!⟩) =
        Common.fixed (folds 0) (Folding.levels (S := shape 0) 9 0 a.1 (pairs v) >>= _) := rfl
    rw [this, fixed_bind]
    exact (congrArg (PMF.bind · _) lv).trans (PMF.pure_bind ..)
  exact ⟨_, fun s μ => by simp only [checkPoint, sure_pure e]; rfl⟩
/-- Points of true values and of the masks give points of zero. -/
theorem shares_zero {T f : ℕ} (π : Places T F) (r P nm masked) (s : Relation.Shared F) (hs : Relation.Holds r P s) (y : Fin T → Relation.Shared F)
    (hy : Relation.Shared.Shares π Finset.univ f y s) (μ : ℕ → F) (μ' : Fin T → ℕ → F) (hμ : ∀ i, π.Shares Finset.univ f (μ' · i) (μ i)) :
    let v := folding r P nm s masked ((range 19).map μ)
    v.length = 19 ∧ π.Shares Finset.univ f (fun j => checkPoint r P nm (y j) masked v ((range 19).map (μ' j))) 0 := by
  intro v
  have ev := folding_eq r P nm s masked ((range 19).map μ)
  obtain ⟨γ, ec⟩ := check_eq r P nm masked v
  dsimp only at ev ec
  generalize folds 0 (.first ⟨nm, P.sent.val, masked⟩) = a at ev ec
  have g (u : ℕ → F) (i) (h : i < 19) : ((range 19).map u)[i]! = u i := by rw [getElem!_pos _ _ (by simpa using h)]; simp
  have vv : v = _ := ev
  refine ⟨by rw [vv, foldL_length], ?_⟩
  obtain ⟨E, e1, -, e3⟩ := (Folding.fromRelation' r P s).1 ((range 19).map μ)[18]! 0
  have z := zero a.1 (fun l => (v[2 * l]!, v[2 * l + 1]!)) (fun l => (((range 19).map μ)[2 * l]!, ((range 19).map μ)[2 * l + 1]!)) v[18]! γ 9 0 _
    (e1 ▸ (Folding.weights' E).1 (e3.2 hs) a.2) (fun j _ => by rw [Nat.zero_add]; exact vv ▸ rfl) (vv ▸ rfl)
  simp only [Nat.zero_add] at z
  simp only [ec]
  rw [← z]
  have c := Relation.carries T F π Finset.univ f r P y s (fun ρ => a.2 (.ofNat _ ρ.index)) (μ' · 18) (μ 18) hy (hμ 18)
  refine Folding.affine' π _ f 9 _ _ _ γ _ _ (fun j => pairs ((range 19).map (μ' j))) (fun j => claimOf r P (y j) ((range 19).map (μ' j))[18]! a.2)
    (fun i hi => ?_) (fun i hi => ?_) ?_ fun l => ?_
  · simp only [claimOf, g _ 18 (by omega), dif_pos (show i < 512 from hi)]; exact (c.1 _).1
  · simp only [claimOf, dif_pos (show i < 512 from hi)]; exact (c.1 _).2
  · exact c.2
  · have := l.2
    simp only [Refine.Pingo.pairs, g _ (2 * l.val) (by omega), g _ (2 * l.val + 1) (by omega)]
    exact ⟨hμ _, hμ _⟩
end Hz

end Refine.PingoHelped
