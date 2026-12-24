import Gyre.Party.Many.Statement.Claim
import Gyre.Party.Bridge.Proof.Encodes
/-! # The encoding of signed texts is one to one -/
namespace Gyre.Party.Many
open Common
open Gyre.Party.Bridge (digestBytes digestBytes_injective)

theorem text_useText_injective : Function.Injective fun u => text (useText u) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (exfalso; simp [useText, text] at h; done) |
    (exfalso; simp [useText, text] at h; exact absurd h.1 (by decide))
theorem enc_injective : Function.Injective enc := by
  rintro ⟨u, d⟩ ⟨u', d'⟩ h
  have h' : (0 : Fin 256) :: byte (text (useText u)).length :: (text (useText u) ++ digestBytes d) =
      0 :: byte (text (useText u')).length :: (text (useText u') ++ digestBytes d') := h
  obtain ⟨-, h'⟩ := List.cons.inj h'
  obtain ⟨hl, h''⟩ := List.cons.inj h'
  have lt : ∀ v, (text (useText v)).length < 256 := fun v => by cases v <;> simp [useText, text]
  have hlen : (text (useText u)).length = (text (useText u')).length := by
    have := congrArg Fin.val hl
    rwa [val_byte (lt u), val_byte (lt u')] at this
  obtain ⟨h1, h2⟩ := List.append_inj h'' hlen
  rw [text_useText_injective h1, digestBytes_injective h2]
end Gyre.Party.Many
