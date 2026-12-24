import SeedEngine.Setup.Proof.Hybrid
import SeedEngine.Setup.Proof.Strong
/-! The claim for uniform pair keys under a PRF. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Setting
open scoped ENNReal
variable {G : Setting} {O α : Type}

theorem onKeys_law (E : Env (G.Keyed O) Keyed.Ans) (A : Player G O α) :
    (onKeys E).law A = E.law (Prod.fst <$> (play A).via hashed) := by
  rw [play, via_serve]; exact (Env.law_serve ..).symm

theorem keys_of (h : Realizes) : Keys := fun G ok O _ F A k hk => by
  have a := hybrid (O := O) ok F _ A Prod.fst k (hk.imp_right fun c => ⟨by rwa [Nat.card_eq_fintype_card], inferInstance⟩)
  have b := (le_abs_self _).trans ((abs_apply_sub_le ((G.real O).law A) ((G.ideal O).law A) True).trans (h G ok O _ A))
  rw [← real_mean A ind, mean_ind_true] at a
  rw [Env.Pr, onKeys_law, ← Env.Pr]
  refine a.trans_le ?_
  rw [Env.Pr]
  linarith

end SeedEngine.Setup.Proof
