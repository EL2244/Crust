import HelpedWhiteout.Witness.RunClaims
import HelpedWhiteout.Proof.Base
import HelpedWhiteout.Proof.Shares
import ShortLived.Proof.Rounding
import Common.Tools.Verify
/-! # The algebra of an honest run -/
noncomputable section
namespace HelpedWhiteout.Wit
open Common Common.Hop Classical Finset Function
variable {G : Setting}

/-! ## Sums of responses and corrections -/
theorem signed_cancel {n : ℕ} {V : Type} [AddCommGroup V] (S : Finset (Fin n)) (m : Fin n → Fin n → V) :
    ∑ i ∈ S, signed S i (fun j => m (min i j) (max i j)) = 0 := by
  simp only [signed, sum_sub_distrib, sum_filter]
  rw [sub_eq_zero, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [min_comm, max_comm]
theorem modp_add (u v : Vec 5 ℤ) : modp (G := G) (u + v) = modp u + modp v := funext fun i => by simp [modp]
theorem modp_sum {ι : Type} (S : Finset ι) (v : ι → Vec 5 ℤ) : modp (G := G) (∑ i ∈ S, v i) = ∑ i ∈ S, modp (v i) :=
  funext fun i => by simp [modp]
theorem modp_scale (c : Challenge) (v : Vec 5 ℤ) : modp (G := G) (scale c v) = scale c (modp v) := funext fun i => cast_scale c v i
/-- Pads, masks and weights cancel in the sum. -/
theorem sum_parts (h : G.N < G.p) (hT : 0 < G.T) (s₁ : Vec 5 ℤ) (a) {M S : Finset (Party G)} (hS : G.T ≤ #S) (hM : S ⊆ M) (c : Challenge)
    (y : Party G → Vec 5 ℤ) (u m : Party G → Party G → Share G) :
    ∑ i ∈ S, (modp (y i) + scale c (lagrange S i • shares (modp s₁) a i) +
      (∑ j ∈ M \ S, u j i + signed S i fun j => m (min i j) (max i j))) + ∑ j ∈ M \ S, (modp (y j) - ∑ i ∈ S, u j i) =
      modp (scale c s₁ + ∑ i ∈ M, y i) := by
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [signed_cancel, ← scale_sum, rebuilds G h hT _ a S hS, sum_comm (s := S), modp_add, modp_scale, modp_sum, ← sum_sdiff hM]
  abel
variable (g : (x : Point G) → x.Ans)
/-- The value at a cell, under the key that goes with it. -/
def cellAt (key : Party G × Party G → Key) (x : Cell G) : x.Ans := g (.keyed (key x.ends) x)
/-- The value of an Answer. -/
def answerAt (p : ℕ) (i : Party G) (β : Shape G) (rq : Request G) (sd : Party G → Seed) (s : Secrets G) : Option (Challenge × Share G) :=
  (challengeAt s.A (fun y => g (.h y)) (fun x o => g (.com x o)) β.S rq sd).map fun x => (x.2, if G.Peak x.2 then
    (s.token (p, rq.rid, rq.k, i)).1 + scale x.2 (lagrange β.S i • s.share i) + (∑ j ∈ β.M \ β.S, cellAt g s.key (.hand (rq.rid, rq.k, j) i) +
      signed β.S i fun j => cellAt g s.key (.mask rq x.1 (min i j) (max i j))) else 0)
/-- The value of a helper's vector and correction. -/
def lendAt (j : Party G) (β : Shape G) (k : ℕ) (s : Secrets G) : Pad G.b × Share G :=
  (enc G.b (image s.A (G.draw (cellAt g s.key (.piece (β.rid, k, j))))),
    modp (G.draw (cellAt g s.key (.piece (β.rid, k, j)))).1 - ∑ i ∈ β.S, cellAt g s.key (.hand (β.rid, k, j) i))
theorem noDraw_cell (s : Secrets G) (x : Cell G) : NoDraw (call (Point.keyed (s.key x.ends) x) : Prog _ Point.Ans x.Ans) :=
  noDraw_call (Point.keyed (s.key x.ends) x)
theorem fixed_answer (p i β rq sd s) : fixed g (real (.answer p i β rq sd) s) = .pure (answerAt g p i β rq sd s, s) := by
  have e := eval_challenged g s.A (fun y => call (Point.h y)) (fun x o => call (Point.com x o)) β.S rq sd
  simp only [eval_call] at e
  rw [real, fixed_bind, fixed_eval g (noDraw_challenged _ (fun _ => noDraw_call _) (fun _ _ => noDraw_call _) ..), PMF.pure_bind, e, answerAt]
  rcases challengeAt s.A (fun y => g (.h y)) (fun x o => g (.com x o)) β.S rq sd with _ | ⟨ct, c⟩
  · rfl
  · by_cases k : G.Peak c
    · simp only [if_pos k, Option.map_some]
      rw [fixed_bind, fixed_eval g (noDraw_handsIn (noDraw_cell s) _ _ _ _ _), PMF.pure_bind, eval_handsIn]; rfl
    · simp only [if_neg k, Option.map_some]; rfl
theorem fixed_lend (j β k s) : fixed g (real (.lend j β k) s) = .pure (lendAt g j β k s, s) := by
  rw [real, fixed_eval g (noDraw_map _ (noDraw_lent _ (noDraw_cell s) _ _)), eval_map, eval_lent]; rfl
theorem recombines : Recombines := by
  intro G h hT g A s₁ a key tok β rq sd p c y z hS hM e k s hz hv
  rcases o : challengeAt A (fun y => g (.h y)) (fun x o => g (.com x o)) β.S rq sd with _ | ⟨ct, c'⟩
  · obtain ⟨i, hi⟩ := card_pos.1 (hT.trans_le hS)
    obtain ⟨-, s', r⟩ := hz i hi
    rw [fixed_answer, PMF.mem_support_pure_iff] at r
    simp [answerAt, s, o] at r
  rw [← sum_parts h hT s₁ a hS hM c y (fun j i => cellAt g key (.hand (rq.rid, rq.k, j) i)) fun lo hi => cellAt g key (.mask rq ct lo hi),
    ← sum_sdiff hM, add_comm]
  refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun j hj => ?_)
  · obtain ⟨t, s', r⟩ := hz i hi
    rw [fixed_answer, PMF.mem_support_pure_iff] at r
    simp only [answerAt, s, o, Prod.mk.injEq, Option.map_some, Option.some.injEq] at r
    obtain ⟨⟨rfl, r⟩, -⟩ := r
    rw [r, if_pos k, t]
  · obtain ⟨t, v, s', r⟩ := hv j hj
    rw [fixed_lend, PMF.mem_support_pure_iff] at r
    simp only [lendAt, s, Prod.mk.injEq, ← e] at r
    rw [r.1.2, ← t, e]; rfl

/-! ## The verifier -/
theorem app_offset (A : Mat) (a : ZMod 512 × Fin 16) : A.app (modq (offset a)) = shift A a := by
  have e (k : Fin (5 * 256)) : modq (Pi.single k 1 : Vec 5 ℤ) = Pi.single k 1 := funext fun i => by
    simp only [modq, Pi.single_apply]; split_ifs <;> simp
  have one : A.app (Pi.single 256 1) = fun c => A c.divNat 1 c.modNat := by
    funext c
    have h0 : (256 : Fin (5 * 256)) = finProdFinEquiv ((1 : Fin 5), (0 : Fin 256)) := rfl
    simp only [Mat.app, ringMul, h0, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one,
      mul_zero, ite_and]
    simp
  rw [offset, modq_add, modq_rot, modq_rot, app_add, app_rot, app_rot, e, e, app_one, one, shift]
theorem size_offset (a : ZMod 512 × Fin 16) : size (offset a) ≤ 2 := by
  have e (k : Fin (5 * 256)) : size (Pi.single k 1 : Vec 5 ℤ) ≤ 1 := size_le_iff.2 fun i => by
    simp only [Pi.single_apply]; split_ifs <;> simp
  exact (size_add_le ..).trans (by rw [size_rot, size_rot]; exact add_le_add (e _) (e _))
theorem passes : Passes := by
  intro G H pk msg w u ct c hz hg
  have e : w1At pk (combine pk ct c w u) (H ct) = G.steer pk.A w := w1At_of_close hg
  have v : verify (fun x => (pure (H x) : Closed Out)) pk msg (combine pk ct c w u) = pure True := by
    rw [verify_fixed]
    refine congrArg pure (eq_true ⟨(size_centred_modq _).trans_lt hz, ?_⟩)
    exact congrArg (fun x => take 48 (H (_ ++ w1Encode x))) e.symm
  exact ⟨v, fun h => by rw [accepts, v]; exact congrArg (fun x : Prop => (pure x : Closed Prop)) (eq_true (And.intro trivial h))⟩
theorem gaps : Gaps := by
  intro G a s c M y Y t w u h
  have z : total a.2 w u = scale c s.1 + Y.1 + offset (G.pick a.2 w) := by
    refine congrArg (· + _) (funext fun i => ?_)
    have := natAbs_le_size (scale c s.1 + Y.1) i
    have : NeZero G.p := ⟨G.prime.ne_zero⟩
    rw [ZMod.valMinAbs_spec]
    exact ⟨rfl, by omega, by omega⟩
  have e : a.2.app (modq (total a.2 w u)) - scale c t = image a.2 Y + shift a.2 (G.pick a.2 w) - modq (scale c s.2 + Y.2) := by
    simp only [z, t, Common.image, modq_add, modq_scale, app_add, app_scale, scale_add, app_offset]
    abel
  refine ⟨z, e, ?_, ?_⟩
  · rw [gap, point]
    simp only [PK.of]
    rw [verifier_point, e, modq_sub, modq_scale c (low t)]
    abel
  · have := ShortLived.dec_sum_enc G.b (M.toList.map fun i => image a.2 (y i))
    rw [List.map_map, sum_map_toList, sum_map_toList, List.length_map, length_toList, ← image_sum] at this
    exact this
end HelpedWhiteout.Wit
