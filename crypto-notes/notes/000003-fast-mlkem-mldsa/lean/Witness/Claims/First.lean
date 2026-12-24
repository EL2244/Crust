import Witness.Claims.Left
import Witness.Claims.Kem
import Witness.Claims.Dsa
import Witness.Claims.Sha3
/-! # Each of the 63 functions has valid calls with its buffers at the start of objects -/
namespace PQ.Leaving
open NistP.Edge
open Spec.Keccak (real)

def Callable (P : Program) (μ : Meaning) : Prop := ∃ g m args ins, Like μ.sig g ∧ Meaning.Admits { μ with sig := g } P m args ins ∧ g.First args

variable {t f : String} {Q : Program} {X : Outside} {Λ : Leak} {μ : Meaning}

open Kem Kem.Claims in
theorem kem_callable {K} (h : Served (api K t) Q X Λ) (a : api K t f μ) : Callable Q μ :=
  at_start (Kem.Claims.real h a).1 (kem_inside a fun P hP => by
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ [("512", Spec.Kem.p512), ("768", Spec.Kem.p768), ("1024", Spec.Kem.p1024)], s.2 = P := List.mem_map.1 hP
    obtain ⟨_, _, x, -⟩ := made_ek (h _ _ ⟨s, hs, ("prepare_ek", prepareEk _ K), by simp [functions], rfl, rfl⟩ _ (like_refl _)) ((inputs _ hP).2.1 [] (by decide)).1
      (ek_ends hP (by decide)) (ek_valid hP (by decide))
    obtain ⟨_, _, y, -⟩ := made_dk (h _ _ ⟨s, hs, ("prepare_dk", prepareDk _ K), by simp [functions], rfl, rfl⟩ _ (like_refl _))
      (dk_parts s.2 (length_H (ekWith s.2 [])) (show (zWith 0).length = 32 from rfl)).1 (dk_ends hP (length_H _) rfl) (dk_valid s.2 rfl)
    exact ⟨⟨by decide, holds_inside x⟩, by decide, holds_inside y⟩)

open Dsa Dsa.Claims Dsa.Run in
theorem dsa_callable {K} (h : Served (api K t) Q X Λ) (a : api K t f μ) : Callable Q μ :=
  at_start (valid h a) (dsa_inside a fun P hP => by
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ [("44", Spec.Dsa.mldsa44), ("65", Spec.Dsa.mldsa65), ("87", Spec.Dsa.mldsa87)], s.2 = P := List.mem_map.1 hP
    have v : Math.Dsa.Valid s.2 := by simpa [Math.Dsa.Valid] using hP
    obtain ⟨-, _, _, _, _, u, -⟩ := Dsa.Run.signing v
    obtain ⟨_, _, _, l, -, -, w, -⟩ := verifying v
    obtain ⟨-, -, _, _, x, -⟩ := made_sk (h _ _ (.inr ⟨s, hs, ("prepare_sk", prepareSk _ K), by simp [functions], rfl, rfl⟩) _ (like_refl _)) u
    obtain ⟨-, -, _, _, y, -⟩ := made_pk (h _ _ (.inr ⟨s, hs, ("prepare_pk", preparePk _ K), by simp [functions], rfl, rfl⟩) _ (like_refl _)) l w
    exact ⟨⟨by decide, holds_inside x⟩, by decide, holds_inside y⟩)

theorem sha3_callable {Is} (h : Sha3.Proper Is) (a : Sha3.api Is t f μ) : Callable Q μ := at_start (Sha3.valid h a Q) (sha3_inside a)

end PQ.Leaving
