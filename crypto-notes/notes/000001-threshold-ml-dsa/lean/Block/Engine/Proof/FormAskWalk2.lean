import Block.Engine.Proof.FormAskWalk
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (Hiding.paid_b3 Hiding.paid_c1)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)

attribute [local irreducible] Scene.exchange Scene.products Scene.middle toss covers Hidden.times closing Scene.first
  Scene.rest family elt interval flat Common.Coin.unif
theorem proper_b (hn : Hint (Steps G) (Fin 656)) (hc : Hint (Steps G) (Fin 44)) (n : Fin 656 → O) (b : Fin 4 → O)
    (c : Fin 44 → O) :
    Proper (fun _ : Fin 4 => 1) 1 [0.0006, 0.0006, 0.0026, 0.0035]
      (Ops.whole D ⟨upA, upH hn, asked, upH hc⟩ j n b c).run [] 98560 := by
  unfold Ops.whole Ops.run
  refine proper_up (ends_true _) fun loose _ => ?_
  refine proper_up (ends_true _) fun k _ => ?_
  refine proper_up (ends_true _) fun cuL _ => ?_
  refine proper_up (ends_true _) fun cu _ => ?_
  refine proper_up (ends_true _) fun _ _ => ?_
  refine proper_up (ends_true _) fun u _ => ?_
  refine proper_up (ends_fly D j 1 _) ?_
  rintro ⟨r1, D1⟩ h1
  dsimp only at h1
  subst h1
  dsimp only
  cases r1.rest with
  | none => exact proper_last _
  | some keys =>
  dsimp only
  refine proper_up (ends_guard _) fun _ hg => ?_
  refine proper_up (ends_true _) fun c3 _ => ?_
  refine proper_ask (by simp) (by simp) (paid_b0 _ _ hg)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; norm_num) fun lf => ?_
  refine proper_up (ends_true _) fun c1 _ => ?_
  refine proper_up (ends_fly _ j 2 _) ?_
  rintro ⟨r2, D2⟩ h2
  dsimp only at h2
  subst h2
  dsimp only
  refine proper_up (ends_guard _) fun _ _ => ?_
  unfold ints
  refine proper_bind_map _ _ _ _ _ ?_
  refine proper_up (ends_true _) fun p0 _ => ?_
  refine proper_bind_map _ _ _ _ _ ?_
  refine proper_ask (by simp) (by simp) (paid_b2 _ j)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; norm_num) fun p1 => ?_
  refine proper_bind_map _ _ _ _ _ ?_
  refine proper_up (ends_true _) fun p2 _ => ?_
  refine proper_up (ends_true _) fun hp _ => ?_
  refine proper_up (ends_true _) fun held _ => ?_
  refine proper_up (ends_products _ j _ _) ?_
  rintro ⟨r3, D3⟩ h3
  dsimp only at h3
  subst h3
  dsimp only
  refine proper_up (ends_middle _ j _ _ _ _) ?_
  rintro ⟨kept, D4⟩ h4
  dsimp only at h4 ⊢
  refine proper_bind_map _ _ _ _ _ ?_
  refine proper_up (ends_true _) fun hl _ => ?_
  refine proper_ask (by simp) (by simp) (paid_b3 c3.2.2)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; norm_num) fun zb => ?_
  refine proper_up (ends_true _) fun zc _ => ?_
  refine proper_up (ends_true _) fun zk _ => ?_
  refine proper_ask (by simp) (by simp) (paid_b1 _ _ c3.2.2 hg)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; norm_num) fun zl => ?_
  exact proper_last _
theorem proper_c (hn : Hint (Steps G) (Fin 656)) (hb : Hint (Steps G) (Fin 4)) (n : Fin 656 → O) (b : Fin 4 → O)
    (c : Fin 44 → O) :
    Proper (fun _ : Fin 44 => 16) 1 [0.0004, 0.0035]
      (Ops.whole D ⟨upA, upH hn, upH hb, asked⟩ j n b c).run [] 45312 := by
  unfold Ops.whole Ops.run
  refine proper_up (ends_true _) fun loose _ => ?_
  refine proper_up (ends_true _) fun k _ => ?_
  refine proper_up (ends_true _) fun cuL _ => ?_
  refine proper_up (ends_true _) fun cu _ => ?_
  refine proper_up (ends_true _) fun _ _ => ?_
  refine proper_up (ends_true _) fun u _ => ?_
  refine proper_up (ends_fly D j 1 _) ?_
  rintro ⟨r1, D1⟩ h1
  dsimp only at h1
  subst h1
  dsimp only
  cases r1.rest with
  | none => exact proper_last _
  | some keys =>
  dsimp only
  refine proper_up (ends_guard _) fun _ hg => ?_
  refine proper_up (ends_true _) fun c3 _ => ?_
  refine proper_up (ends_true _) fun lf _ => ?_
  refine proper_up (ends_true _) fun c1 _ => ?_
  refine proper_up (ends_fly _ j 2 _) ?_
  rintro ⟨r2, D2⟩ h2
  dsimp only at h2
  subst h2
  dsimp only
  refine proper_up (ends_guard _) fun _ _ => ?_
  unfold ints
  refine proper_bind_map _ _ _ _ _ ?_
  refine proper_up (ends_true _) fun p0 _ => ?_
  refine proper_bind_map _ _ _ _ _ ?_
  refine proper_up (ends_true _) fun p1 _ => ?_
  refine proper_bind_map _ _ _ _ _ ?_
  refine proper_ask (by simp) (by simp) (paid_c0 _ j)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; norm_num) fun p2 => ?_
  refine proper_up (ends_true _) fun hp _ => ?_
  refine proper_up (ends_true _) fun held _ => ?_
  refine proper_up (ends_products _ j _ _) ?_
  rintro ⟨r3, D3⟩ h3
  dsimp only at h3
  subst h3
  dsimp only
  refine proper_up (ends_middle _ j _ _ _ _) ?_
  rintro ⟨kept, D4⟩ h4
  dsimp only at h4 ⊢
  refine proper_bind_map _ _ _ _ _ ?_
  refine proper_up (ends_true _) fun hl _ => ?_
  refine proper_up (ends_true _) fun zb _ => ?_
  refine proper_ask (by simp) (by simp) (paid_c1 c3.2.2)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; norm_num) fun zc => ?_
  refine proper_up (ends_true _) fun zk _ => ?_
  refine proper_up (ends_true _) fun zl _ => ?_
  exact proper_last _
end MoulinBlock.Engine.Hiding
