import Rime.Proof.HashBytes.Plan
import Rime.Proof.HashBytes.ReadShape
open Common
noncomputable section
namespace Rime.Whole
open Classical Finset Function Shared.Games Rime.Encoding
variable {G : Setting} {T : Signer G}
theorem headed_frame {k : ℕ} (hk : k < 71) (p : List Bytes) : Headed (frame (head k) p) :=
  ⟨head k, List.mem_append_left _ (by
    rw [head, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < heads.length from hk)]; exact List.getElem_mem _),
    by rw [frame_eq, ← (heads_apart k hk).1, List.take_left]⟩
theorem sound_of (C : Coding T) (one : Set.InjOn (Sum.elim (input C.w) C.input)
      {x | Sum.elim Sized C.sized x ∧ (Sum.elim (input C.w) C.input x).length < 2 ^ 64})
    (key : ∀ x, Sized x → Headed (input C.w x)) (session : ∀ x, Headed (C.input x))
    (big : 100 + 4416 * (pieceSets G).length + 32 * G.width ≤ C.L) (out : 256 ≤ C.L)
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
theorem lines_small : ∀ ℓ ∈ lines, 2 ≤ ℓ.t ∧ ℓ.t ≤ 5 := by decide
theorem rows_small : ∀ ρ ∈ allowed, 2 ≤ ρ.t ∧ ρ.t ≤ 5 := by decide +kernel
theorem bits_range {t : ℕ} (h : 2 ≤ t) (h' : t ≤ 5) : 1 ≤ bits t ∧ bits t ≤ 25 :=
  ⟨Nat.size_pos.2 (by omega), Nat.size_le.2 (by omega)⟩
theorem sounds : Sounds := by
  refine ⟨fun ℓ hl W w f p => ?_, fun ρ hl W w f p => ?_⟩
  · obtain ⟨a, b⟩ := lines_small ℓ hl
    obtain ⟨c, d⟩ := bits_range a b
    have e : 192 * 1 * 4 ≤ 192 * bits ℓ.t * (ℓ.K + 4) := Nat.mul_le_mul (by omega) (by omega)
    have L : (codeOpen w).L = 100 + 4416 * (pieceSets (Open.setting ℓ W)).length + 32 * (Open.setting ℓ W).width + 192 * bits ℓ.t * (ℓ.K + 4) := rfl
    refine sound_of _ (oneOpen ℓ hl W w f p) (fun x s => ?_) (fun x => ?_) (by omega) (by omega)
      (packsOpen d (by omega) (by omega)) fun x => by cases x <;> infer_instance
    · obtain ⟨h, q, e⟩ := framedOpen p x (not_other s); exact e ▸ headed_frame (by omega) q
    · obtain ⟨h, q, e⟩ := sessionOpen x; exact (congrArg Headed e).mpr (headed_frame (by omega) q)
  · obtain ⟨a, b⟩ := rows_small ρ hl
    obtain ⟨c, d⟩ := bits_range a b
    have e : 192 * 1 * 4 ≤ 192 * bits ρ.t * (ρ.K + 4) := Nat.mul_le_mul (by omega) (by omega)
    have L : (codeMasked w).L = 100 + 4416 * (pieceSets (Masked.setting ρ W)).length + 32 * (Masked.setting ρ W).width + 192 * bits ρ.t * (ρ.K + 4) := rfl
    refine sound_of _ (oneMasked ρ hl W w f p) (fun x s => ?_) (fun x => ?_) (by omega) (by omega)
      (packsMasked (by
        have : 192 * bits 1 * (ρ.K + 4) ≤ 192 * bits ρ.t * (ρ.K + 4) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.size_le_size (by omega)))
        omega)) fun x => by cases x <;> infer_instance
    · obtain ⟨h, q, e⟩ := framedMasked p x (not_other s); exact e ▸ headed_frame (by omega) q
    · obtain ⟨h, q, e⟩ := sessionMasked p x; exact (congrArg Headed e).mpr (headed_frame (by omega) q)
end Rime.Whole
