import Block.Engine.Proof.FormAlgMid
import Block.Engine.Proof.FormClaimSum
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (Hiding.Claim.moved_add Hiding.Claim.pos_const)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hiding
open Classical Finset
variable {G : Setup} {D : Scene G} {j : Party G} {a : Draws G} {m : Field G → O} {R : Slot G → O}
attribute [local irreducible] co poly lift fold uncell cell onCo strand pos cen upload Scene.weigh Scene.J
  Scene.values moved Form.on Scene.pairs Scene.cts
namespace Claim

theorem co_weigh_add (D : Scene G) (l d : ℕ) (J J' : Fin 728 → O) (ph ph' : Fin 656 → O) :
    co (D.weigh l d (J + J') (ph + ph')) 0 = co (D.weigh l d J ph) 0 + co (D.weigh l d J' ph') 0 := by
  rw [weigh_add, co_add]
theorem co_lane (h : Read D j a m R) (g : Fin 2 → O) (l d : ℕ) : let x := a.sec j
    co (D.weigh l d (D.J (x.w .sk) fun r => keyed x g (.lk r)) fun k => -(D.s.a k * x.w .sk)) 0 ≡
      co (D.weigh l d (wp D R + big D R (cross R a.b + g)) fun i => -((π0 : ℤ) • m (.ct i))) 0 +
        (co (D.weigh l d (cr D R (D.phase x)) (D.phase x)) 0 + co (D.weigh l d (ow D x) 0) 0) [ZMOD Q] := by
  intro x
  rw [← co_weigh_add, ← co_weigh_add]
  refine co_weigh_congr D l d (fun p hp => cong_iff_red.2 ((J_own h g hp).trans (congrArg _ ?_))) fun k hk => ?_
  · simp only [Pi.add_apply]; ring
  · have e : m (.ct k) = upload (D.s.a k * x.w .sk + x.nz k + 0) := h.msg ▸ if_pos hk
    have e' := cong_iff_red.1 (upload_cong (D.s.a k * x.w .sk + x.nz k))
    rw [add_zero] at e
    simp only [cong_iff_red, Pi.add_apply, Pi.zero_apply, Scene.phase, e, map_add, map_neg, map_sub, e', map_zero]
    ring
theorem crL_phase (D : Scene G) (R : Slot G → O) (a : Draws G) (ga : Fin 24 → ℤ) (l : Fin 3) (d : Fin 8) : let x := a.sec j
    nth (crL D R a.n + ga - crL D R (res D x)) (8 * l + d) =
      nth ga (8 * l + d) + co (D.weigh l d (cr D R (D.phase x)) (D.phase x)) 0 := by
  intro x
  have hz : 8 * l.val + d.val < 24 := by omega
  have e1 : ((⟨_, hz⟩ : Fin 24) / 8 : ℕ) = l := by show (8 * l.val + d.val) / 8 = l.val; omega
  have e2 : ((⟨_, hz⟩ : Fin 24) % 8 : ℕ) = d := by show (8 * l.val + d.val) % 8 = d.val; omega
  have e3 : a.n = D.phase x + res D x := funext fun k => (sub_add_cancel _ _).symm
  have e4 : cr D R a.n = cr D R (D.phase x) + cr D R (res D x) := by rw [← cr_phase, sub_add_cancel]
  rw [nth_lt _ hz, nth_lt _ hz, Pi.sub_apply, Pi.add_apply, crL, crL, e1, e2, e4]
  conv_lhs => rw [e3]
  rw [co_weigh_add]; ring
theorem lanes_eq (hl : Lanes D) (R : Slot G → O) (a : Draws G) (cu : Fin 3 → Fin 8 → ℤ) (ga : Fin 24 → ℤ) (l : Fin 3) :
    let x := a.sec j
    lanes D R (shares D x) (crL D R a.n + ga - crL D R (res D x))
        (cu + fun (l : Fin 3) (d : Fin 8) => co (D.weigh l d (ow D x) 0) 0) l =
      moved (cu l + fun d : Fin 8 => nth ga (8 * l + d)) 0 +
        fun d : Fin 8 => co (D.weigh l d (cr D R (D.phase x)) (D.phase x)) 0 + co (D.weigh l d (ow D x) 0) 0 := by
  intro x
  rw [← moved_add, lanes]
  refine congrArg₂ moved (funext fun d => ?_) ?_
  · rw [crL_phase D R a ga l d]; simp only [Pi.add_apply]; ring
  · rw [lane_on hl l (J := cr D R (D.phase x) + ow D x + wp D R) (ph := D.phase x + 0 + 0) (fun k _ c => ?_) fun p hp c => ?_]
    · rw [← sum_sub_distrib, ← Fin.sum_univ_eq_sum_range (fun d => 45 ^ d * _ - 45 ^ d * _)]
      refine sum_congr rfl fun d _ => ?_
      rw [co_weigh_add, co_weigh_add, Int.cast_add _ (co (D.weigh l d (wp D R) 0) 0)]; ring
    · rw [add_zero, add_zero, Sum.elim_inl, Function.comp_apply, shares, Sum.elim_inl]
    · rw [Sum.elim_inr, Function.comp_apply, values_pair, dot_total D x R hp, Pi.add_apply, Pi.add_apply, add_rotate]
      rw [add_rotate]
end Claim
open MoulinBlock.Engine.Hiding.Claim in
theorem claim_form (h : Read D j a m R) (hl : Lanes D) (g : Fin 2 → O) (ym : Fin 3 → Fin 256 → ℤ) (cu : Fin 3 → Fin 8 → ℤ)
    (ga : Fin 24 → ℤ) (u : Fin 36 → O) (u' : Field G → O) :
    let x := a.sec j
    (∀ c, u' (.line (.cl c)) =
      pos (Relation.cl (G := G) c).mod (D.Ξ c (six ym) (view D x) (x.w .sk) (fun r => keyed x g (.lk r)) + u c)) →
    clOwn D x g ym (masks cu (fun l d => nth ga (8 * l + d)) u) =
      claim u' (const D R m (cross R a.b + g) (ym + D.proj (view D x)) (lanes D R (shares D x)
        (crL D R a.n + ga - crL D R (res D x)) (cu + fun (l : Fin 3) (d : Fin 8) => co (D.weigh l d (ow D x) 0) 0))) := by
  intro x hu
  funext c
  rw [clOwn, claim, hu c, masks]
  refine pos_const _ _ _ _ ?_
  rw [const]
  beta_reduce
  by_cases hc : c.val < 12
  · rw [if_pos hc, if_pos hc, add_zero, co_bridge D c hc]
  · have hm : (Relation.cl (G := G) c).mod = Q :=
      (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg hc))
    have h6 : (c.val - 12) / 8 < 3 := by omega
    have h4 : (c.val - 12) % 8 < 8 := by omega
    rw [if_neg hc, if_neg hc, hm, Scene.Ξ, if_neg hc]
    dsimp only
    rw [nth_lt _ h6, nth_lt _ h6, nth_lt _ h4, nth_lt _ h4, lanes_eq hl, Pi.add_apply, add_comm (moved _ _ _), ← add_assoc]
    exact (co_lane h g _ _).add_right _
end MoulinBlock.Engine.Hiding
