import Block.Engine.Proof.FormAskVia
import Block.Engine.Proof.FormNorm
import Block.Engine.Proof.FormNormProj
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)

attribute [local irreducible] Scene.exchange Scene.products Scene.middle toss covers Hidden.times closing Scene.first
  Scene.rest family elt interval flat Common.Coin.unif
theorem proper_bind_map {ι : Type} [Fintype ι] {d : ι → ℕ} {a : ℕ} {μ : List ℝ} {α β γ : Type} (p : AskM G ι α) (f : α → β)
    (g : β → AskM G ι γ) (used : List ℕ) (n : ℕ) (h : Proper d a μ (p >>= fun x => g (f x)).run used n) :
    Proper d a μ ((f <$> p) >>= g).run used n := by rwa [bind_map_left]
theorem proper_n (hL : D.L.Fits D.t) (hb : Hint (Steps G) (Fin 4)) (hc : Hint (Steps G) (Fin 44)) (n : Fin 656 → O)
    (b : Fin 4 → O) (c : Fin 44 → O) :
    Proper (fun _ : Fin 656 => 1) q [0.0324, 0.0035, 0.0004]
      (Ops.whole D ⟨upA, asked, upH hb, upH hc⟩ j n b c).run [] 11927832 := by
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
  refine proper_ask (by simp) (by simp) (paid_n0 { after (after D 1 r1) 2 r2 with c1 := r2.coin.1 } j hL)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; norm_num) fun p0 => ?_
  refine proper_bind_map _ _ _ _ _ ?_
  refine proper_up (ends_true _) fun p1 _ => ?_
  refine proper_bind_map _ _ _ _ _ ?_
  refine proper_up (ends_true _) fun p2 _ => ?_
  have hg2 := good_later (D' := { after (after D 1 r1) 2 r2 with c1 := r2.coin.1 })
    ⟨rfl, rfl, rfl, fun f hf => by simp [after, hf]⟩ hg
  refine proper_ask (by simp) (by simp) (paid_n1 { after (after D 1 r1) 2 r2 with c1 := r2.coin.1 } _ hL hg2)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; norm_num) fun hp => ?_
  refine proper_up (ends_true _) fun held _ => ?_
  refine proper_up (ends_products _ j _ _) ?_
  rintro ⟨r3, D3⟩ h3
  dsimp only at h3
  subst h3
  dsimp only
  refine proper_up (ends_middle _ j _ _ _ _) ?_
  rintro ⟨kept, D4⟩ h4
  dsimp only at h4 ⊢
  have hL4 : D4.L.Fits D4.t := by rw [h4]; exact hL
  have hg4 := good_later (D' := D4) (by rw [h4]; exact ⟨rfl, rfl, rfl, fun f hf => by simp [after, hf]⟩) hg
  refine proper_bind_map _ _ _ _ _ ?_
  refine proper_ask (by simp) (by simp) (paid_n2 _ _ hL4 hg4)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; norm_num) fun hl => ?_
  refine proper_up (ends_true _) fun zb _ => ?_
  refine proper_up (ends_true _) fun zc _ => ?_
  refine proper_up (ends_true _) fun zk _ => ?_
  refine proper_up (ends_true _) fun zl _ => ?_
  exact proper_last _
end MoulinBlock.Engine.Hiding
