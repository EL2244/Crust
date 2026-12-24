import Refine.Pingo.Proof.Programs.Values
/-! # The code's own draws meet Agree at the model's programs -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Dr Pg in
theorem at_programs : AtPrograms := by
  rintro _ hw ⟨row, places, tw, dr, X, deal, rules⟩ W D vec S hd
  dsimp only at vec hd
  subst hd
  intro h ht hS
  have fixed {f i x j} (e : (W.onPrograms vec S).O.fix f i = some (x, j)) : ∃ y, fixAt f i = some y ∧ IsFixed x y.1 ∧
      ∑ t, y.1.1 t ^ 2 ≤ (2 ^ 80 + 18) ^ 2 ∧ x.u.val < 2 ^ 32 := by
    obtain ⟨⟨d, hd⟩, e'⟩ := of_stream e
    obtain ⟨y, e0, e1⟩ := Option.map_eq_some_iff.1 e'
    obtain ⟨r, h1, -, h2, -, h3⟩ := runs_some (fixes hw d f i hd) e0
    cases e1
    rw [← fixed_eq h1]
    exact ⟨y, e0, h1, h2, h1.2.2 ▸ h3⟩
  have leaf {x y} (h : IsFixed x y) : Signer.leafOf x = Pingo.leafOf y.2.1 y.2.2 := funext fun e => by
    cases e
    exacts [congrFun (fn_of h.2.1) _, congrArg Nat.cast h.2.2]
  refine ⟨h.row, h.layout, h.tr, h.part, h.twist, h.steer, h.room, h.start, h.goes, h.coins, fun f i x j e => ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, e1, h1, -⟩ := fixed e
    exact ⟨(y.1.1, 0, 0), leaf h1 ▸ fix_at _ _ _ _ _ _ _ e1, ⟨f, i, j, e⟩, heq_of_eq (by rw [← fn_of h1.1])⟩
  · rintro x h' w f i l i' n y i'' ha ⟨tr, b, k, p, hw'⟩ ⟨⟨f₀, i₀, j₀, e₀⟩, hh⟩ el en
    obtain ⟨y₀, -, h1, h2, h3⟩ := fixed e₀
    obtain ⟨h4, h5⟩ := ht tr b k p w hw'
    obtain ⟨⟨d, hd⟩, el'⟩ := of_stream el
    obtain ⟨q, eq, e1⟩ := Option.map_eq_some_iff.1 el'
    clear el el'
    rw [fn_of h1.1] at eq
    obtain ⟨r, a1, -⟩ := runs_some (latents hw d f i x w _ _ hd h1.1 h2 h3 h4 h5) eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    rw [← latent_eq a1] at en ⊢
    obtain ⟨z, ez, e2⟩ := Option.map_eq_some_iff.1 en
    obtain ⟨rfl, -⟩ := Prod.mk.inj e2
    rw [fn_of a1.2.2, show S _ = _ from hS n ha] at ez
    rw [← (h.twist tr b k p w hw').1, h1.2.2] at eq
    cases (eq_of_heq hh).trans (show _ = (y₀.1.1, (0 : ℤ), (0 : Fin 257 → ℤ)) by rw [← fn_of h1.1])
    refine ⟨z.1, (y₀.1.1, q.1.2.1, q.1.2.2), leaf h1 ▸ commit_programs _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq ez, ⟨y₀.1.1, heq_of_eq
      (Prod.ext rfl (Prod.ext a1.2.1.symm (fn_of a1.2.2).symm))⟩, rfl⟩
  · rintro l h' n c f i v i' - - ⟨hat, hh⟩ e
    cases eq_of_heq hh
    obtain ⟨h'', m, k1, k2⟩ := score_programs _ D tw vec _ l (hat, _, _) c f i v i' ⟨rfl, rfl⟩ e
    exact ⟨h'', m, h''.1, heq_of_eq (Prod.ext rfl (Prod.ext k1 k2))⟩
  · rintro l h' ⟨hat, hh⟩
    cases eq_of_heq hh
    exact radius_programs _ D tw vec l (hat, _, _) ⟨rfl, rfl⟩

end Refine.Pingo
