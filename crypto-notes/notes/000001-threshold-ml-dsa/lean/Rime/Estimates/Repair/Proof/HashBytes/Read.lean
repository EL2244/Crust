import Rime.Estimates.Repair.Proof.HashBytes.One
import Rime.Estimates.Repair.Proof.HashBytes.Plan
import Rime.Estimates.Repair.Proof.HashBytes.ReadShape
open Common
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
open Classical Finset Function Shared.Games Rime.Estimates.Repair.Encoding
variable {G : Setting} {T : Signer G}
theorem headed_frame {k : ℕ} (hk : k < 35) (p : List Bytes) : Headed (frame (head k) p) :=
  ⟨head k, List.mem_append_left _ (by
    rw [head, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < heads.length from hk)]; exact List.getElem_mem _),
    by rw [frame_eq, ← (heads_apart k hk).1, List.take_left]⟩
theorem sound_of (C : Coding T) (one : Set.InjOn (Sum.elim (input C.w) C.input)
      {x | Sum.elim Sized C.sized x ∧ (Sum.elim (input C.w) C.input x).length < 2 ^ 64})
    (key : ∀ x, Sized x → Headed (input C.w x)) (session : ∀ x, Headed (C.input x))
    (big : 256 + 4416 * (pieceSets G).length + 32 * G.width ≤ C.L) (out : 256 ≤ C.L)
    (packs : ∀ x, Packs (T.law x) (C.read · x) (C.pack x) C.L) (count : ∀ x, Countable (T.A x)) : C.Sound := by
  have all (z : Ora T) (h : ∀ rho, z ≠ .a rho) : Packs z.law (C.reading · z) (C.packing z) C.L := by
    cases z with
    | h x => exact packs_pt big x
    | a rho => exact absurd rfl (h rho)
    | s x => exact packs x
    | f y => exact packs_one out
  refine ⟨?_, ?_, fun z a r h => (all z h).back _ a (at_fill ((all z h).short a) r), fun z a h => (all z h).short a,
    fun z h => (all z h).law, count⟩
  · rintro (x | _ | x | _) hx (y | _ | y | _) hy e <;> try first | exact hx.elim | exact hy.elim
    · exact congrArg _ (Sum.inl.inj (one (x₁ := .inl x) (x₂ := .inl y) hx hy e))
    · exact absurd (one (x₁ := .inl x) (x₂ := .inr y) hx hy e) nofun
    · exact absurd (one (x₁ := .inr x) (x₂ := .inl y) hx hy e) nofun
    · exact congrArg _ (Sum.inr.inj (one (x₁ := .inr x) (x₂ := .inr y) hx hy e))
  · rintro (x | _ | x | _) hx
    exacts [key x hx.1, hx.elim, session x, hx.elim]
theorem sounds : Sounds := by
  intro ρ hl W w f p
  have L : (codeFlags w).L = 256 + 4416 * (pieceSets (Masked.setting ρ W)).length + 32 * (Masked.setting ρ W).width + 1920 * ρ.K := rfl
  refine sound_of _ (oneFlags ρ hl W w f p) (fun x s => ?_) (fun x => ?_) (by omega) (by omega)
    (packsFlags (by omega) (by omega)) fun x => by cases x <;> infer_instance
  · obtain ⟨h, q, e⟩ := framedFlags p x (not_other s); exact e ▸ headed_frame (by omega) q
  · obtain ⟨h, q, e⟩ := sessionFlags x; exact (congrArg Headed e).mpr (headed_frame (by omega) q)
end Rime.Estimates.Repair.Whole
