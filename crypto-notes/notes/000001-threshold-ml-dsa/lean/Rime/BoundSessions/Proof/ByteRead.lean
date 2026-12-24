import Rime.BoundSessions.Model.Encoding
import Rime.BoundSessions.Proof.HashBytes.OrderBase
import Rime.BoundSessions.Proof.HashBytes.Read
import Rime.BoundSessions.Proof.Sessions.ByteRead
import Rime.Proof.HashBytes.Read
open Common Rime.BoundSessions.Masked
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (MaskedForm Wire frame sess)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Whole

end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Whole
export Rime.Whole (bits_range rows_small)
end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Finset Function Shared.Games Rime.BoundSessions.Encoding Rime.BoundSessions.Whole
variable {ρ : Row} {W : World ρ.n}
theorem sessionMasked {pre : String} (h : MaskedForm pre) (x : Masked.Point ρ W) : let k := noMasked (sess pre) x
    (45 ≤ k ∧ k < 71 ∧ (k < 53 ∨ 63 ≤ k)) ∧ ∃ p, inputMasked pre x = frame (head k) p := by
  rcases h with rfl | rfl
  · rw [show sess "rime/masked-65/" = 45 from if_neg (by decide)]
    cases x <;> exact ⟨by simp [noMasked], _, rfl⟩
  · rw [show sess "rime/flags-65/" = 63 from if_pos rfl]
    cases x <;> exact ⟨by simp [noMasked], _, rfl⟩
def allMasked (w : Wire (Masked.setting ρ W)) : Point (Masked.setting ρ W) ⊕ Masked.Point ρ W → Bytes := Sum.elim (input w) (inputMasked w.pre)
theorem oneMasked (hρ : ρ ∈ allowed) (w : Wire (Masked.setting ρ W)) (f : w.Fits) (hp : MaskedForm w.pre) :
    Set.InjOn (allMasked w) {x | Sum.elim Sized SizedMasked x ∧ (allMasked w x).length < 2 ^ 64} := by
  intro x ⟨sx, lx⟩ y ⟨sy, _⟩ e
  obtain ⟨hn, ht, hK⟩ := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 5 ∧ 0 < ρ.t ∧ ρ.K < 1000) ρ hρ
  rcases x with x | x <;> rcases y with y | y
  · obtain ⟨a, p, u⟩ := framedMasked hp x (not_other sx); obtain ⟨b, q, v⟩ := framedMasked hp y (not_other sy)
    rw [key_inj f hn _ (role_cases w.pre) sx sy (same_head (by omega) (by omega) (u.symm.trans (e.trans v))) lx e]
  · obtain ⟨a, p, u⟩ := framedMasked hp x (not_other sx); obtain ⟨b, q, v⟩ := sessionMasked hp y
    have := same_head (by omega) (by omega) (u.symm.trans (e.trans v)); omega
  · obtain ⟨a, p, u⟩ := sessionMasked hp x; obtain ⟨b, q, v⟩ := framedMasked hp y (not_other sy)
    have := same_head (by omega) (by omega) (u.symm.trans (e.trans v)); omega
  · obtain ⟨a, p, u⟩ := sessionMasked hp x; obtain ⟨b, q, v⟩ := sessionMasked hp y
    rw [masked_inj hn ht hK sx sy (same_head (by omega) (by omega) (u.symm.trans (e.trans v))) lx e]
theorem sound (hρ : ρ ∈ allowed) (w : Wire (Masked.setting ρ W)) (f : w.Fits) (p : MaskedForm w.pre) : (codeMasked w).Sound := by
  obtain ⟨a, b⟩ := rows_small ρ hρ
  obtain ⟨c, d⟩ := bits_range a b
  have e : 192 * 1 * 4 ≤ 192 * bits ρ.t * (ρ.K + 4) := Nat.mul_le_mul (by omega) (by omega)
  have L : (codeMasked w).L = 100 + 4416 * (pieceSets (Masked.setting ρ W)).length + 32 * (Masked.setting ρ W).width +
    192 * bits ρ.t * (ρ.K + 4) := rfl
  refine sound_of _ (oneMasked hρ w f p) (fun x s => ?_) (fun x => ?_) (by omega) (by omega)
    (packsMasked (by
      have : 192 * bits 1 * (ρ.K + 4) ≤ 192 * bits ρ.t * (ρ.K + 4) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.size_le_size (by omega)))
      omega)) fun x => by cases x <;> infer_instance
  · obtain ⟨h, q, e⟩ := framedMasked p x (not_other s); exact e ▸ headed_frame (by omega) q
  · obtain ⟨h, q, e⟩ := sessionMasked p x; exact (congrArg Headed e).mpr (headed_frame (by omega) q)
end Rime.BoundSessions.Whole
