import Rime.Mldsa87.Masked.Model.Signing
import Rime.Mldsa87.Masked.Witness.Live.Hash
import Rime.Mldsa87.Witness.Live.KeyZero
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Live
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower toyScheme toyKem toyScheme_binds sizes)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each take_const msgOf byte)
open Rime.Mldsa87.Live (Width fine zeroStr toyF use_id use_piece use_nonce use_coins use_abort toyWorld toyTable Toy)
open Rime.Mldsa87.Live.Sign (ballOf chal w1_length key_length)
attribute [local irreducible] keyCheck gaussianSample
abbrev rowToy (ρ : Row) (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (F : Prf) : Toy :=
  ⟨ρ.n, ρ.t, ρ.dist, true, fun i S C => if i ∉ C then ρ.L / #(S \ C) else 0,
    fun _ _ => keyCheck ρ.nb ρ.nom ρ.tilt ρ.off, ρ.keeps, C, h, F⟩
theorem rowToy_fit : ∀ ρ ∈ rows.take 2, ∀ C h (F : Prf), (∀ K lab, F.use K (.piece lab) = zeroStr ((ρ.vp1, 256), ρ.vp2, 256)) →
    (∀ K c lab, F.use K (.id c lab) = (0 : Dig)) → (rowToy ρ C h F).Fit := by
  intro ρ he C h F h₁ h₂
  obtain ⟨a, b, c, -⟩ := first_rows ρ he
  obtain ⟨-, x, w⟩ := piece_rows ρ (allowed_of_listed (List.mem_of_mem_take he))
  obtain ⟨g, w⟩ := w.resolve_left (first_gauss ρ he)
  exact ⟨fun K lab => (by rw [h₁, Live.draw_gauss g]; exact Sign.samp_zeroStr _ (w (.inl ⟨a, c⟩))), h₂, (a ▸ one_le_two :), (a ▸ b :), c.trans (by decide),
    fun _ _ => keyCheck_zero _ _ _ _ x, by simp only [Row.keeps, keyCheck_zero _ _ _ _ x, Bool.or_true]⟩
theorem masked_given (ρ W msg x) : ¬ (Masked.signer ρ W).Released [] msg x := fun ⟨_, _, _, ⟨_, h⟩, _⟩ => by simp at h
end Rime.Mldsa87.MaskedForm.Live
