import MoulinProg.Static
import Lang.Apart
/-! Keccak itself is called only inside ML-KEM. -/
namespace Threshold.JPf
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode Threshold.KemApart

def marked (n : String) : Bool := ["kem_".toList, "spon".toList, "kecc".toList, "stor".toList ++ ['e', '_']].any (·.isPrefixOf n.toList)
/-- apart on the own text. -/
def apartHere : Stmt → Bool
  | .seq a b | .ite _ a b => apartHere a && apartHere b
  | .for _ _ _ b => apartHere b
  | .call g b .. => if ["kem_gen", "kem_enc", "kem_dec", "kem_ok"].contains g.name then noXof b else !marked g.name
  | _ => true
theorem apart_of {L : List Proc} (h2 : ∀ p ∈ L, ∀ q ∈ p.body.direct, q ∈ L) (h1 : ∀ p ∈ L, (marked p.head.name || apartHere p.body) = true)
    (s : Stmt) (hs : ∀ q ∈ s.direct, q ∈ L) (h : apartHere s = true) : KemApart.apart s = true := by
  induction s with
  | seq a b iha ihb | ite c a b iha ihb =>
    simp only [Stmt.direct, List.mem_append, apartHere, KemApart.apart, Bool.and_eq_true] at hs h ⊢
    exact ⟨iha (fun q hq => hs q (.inl hq)) h.1, ihb (fun q hq => hs q (.inr hq)) h.2⟩
  | «for» i lo hi b ih => exact ih hs h
  | call g body res x args arrs ih =>
    have m := hs _ (List.mem_singleton.2 rfl)
    unfold apartHere at h
    unfold KemApart.apart
    split
    · next c => rwa [if_pos c] at h
    · next c =>
      rw [if_neg c] at h
      have k := h1 _ m
      rw [Bool.not_eq_true'] at h
      rw [show marked g.name = false from h, Bool.false_or] at k
      exact Bool.and_eq_true_iff.2 ⟨by rw [Bool.not_eq_true']; exact h, ih (h2 _ m) k⟩
  | _ => rfl
theorem aparts : plainL.all (fun p => marked p.head.name || apartHere p.body) = true := by decide +kernel
theorem tops_apart : allE.all (apartHere ·.body) = true := by decide +kernel
theorem entry_apart (e : Moulin.Entry) : KemApart.apart (entry e).body = true :=
  apart_of inner (List.all_eq_true.1 aparts) _ (outer e) (List.all_eq_true.1 tops_apart _ (mem_all e))
theorem asm_apart : KemApart.apart j_asm.body = true := by decide +kernel
end Threshold.JPf
