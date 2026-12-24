import Graupel.Proof.Strong.Release.Join
import Graupel.Proof.Tamper.Strong.FrontCounts
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel after a steered key generation: the gains of an adversary below the first layers -/
noncomputable section
namespace Graupel.Tamper.Strong.Front
open Classical Common.Threshold
open Common (Gains Layer Sends)
open Graupel.OneMore (counted_under mixed_under)
variable {E : Evaluator} {Q : Type} {R : Q → Type} {o : Q → Bool} {hash : Bytes → Prog Q R Out} (n : ℕ) {M : ℕ}
  {A : Given E → Prog Q R Many} (h : Single o hash) (sends : Sends o A M)
theorem pays_raise {I α I' Q' α' : Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {w' e w a b} (p : Whole.Pays L w' e w a b) {u}
    (le : ∀ x, w x ≤ u x) : Whole.Pays L w' e u a b := ⟨p.first, fun x s => (p.host x s).mono (le x), p.last⟩
include h sends
theorem sends_sorted : Sends o ((packing E hash n).run ((sifting E hash n).run A)) M := (packs n h (sifts n h sends).1).1
theorem bounds_sorted {v : Gains} (b : v.Bounds o A) :
    ((v.under id (4 * n)).under id (7 * n)).Bounds o ((packing E hash n).run ((sifting E hash n).run A)) :=
  (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_packing n)).1 ⟨⟨0, 0, 0⟩⟩ _ _ _ (packs n h (sifts n h sends).1).2.2
    ((tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_sifting n)).1 ⟨⟨0, 0, 0⟩⟩ A v _ (sifts n h sends).2 b)
theorem counted_sorted {qH : ℕ} (b : ∀ x, Law.Calls o (A x) qH) :
    (Gains.counted (qH + 11 * n)).Bounds o ((packing E hash n).run ((sifting E hash n).run A)) := by
  have := bounds_sorted n h sends ((Pass.meets _ _ _ _ _).1 A qH b)
  rwa [counted_under, counted_under, show qH + 4 * n + 7 * n = qH + 11 * n by omega] at this
theorem mixed_sorted {q d k : ℕ} (b : (Mixed.mixed q d k).Bounds o A) (parts : Commit.Parts o A (Mixed.part q d k) fun _ _ => 0) :
    (Mixed.mixed q d (k + 11 * n)).Bounds o ((packing E hash n).run ((sifting E hash n).run A)) ∧
      Commit.Parts o ((packing E hash n).run ((sifting E hash n).run A)) (Mixed.part q d (k + 11 * n)) fun _ _ => 0 := by
  have a := bounds_sorted n h sends b
  have e (k m : ℕ) : (fun j u => Mixed.part q d k (id j) (u + j * m)) = Mixed.part q d (k + m) := by
    funext j u; unfold Mixed.part; congr 1; push_cast; simp only [id]; ring
  have c := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ (sifting E hash n) _ _ A _ _ _ ⟨⟨0, 0, 0⟩⟩ (profile_sifting n) (sifts n h sends).2 parts
  rw [e] at c
  have c' := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ (packing E hash n) _ _ _ _ _ _ ⟨⟨0, 0, 0⟩⟩ (profile_packing n)
    (packs n h (sifts n h sends).1).2.2 c
  rw [e] at c'
  rw [mixed_under, mixed_under] at a
  rw [show k + 4 * n + 7 * n = k + 11 * n by omega] at a c'
  exact ⟨a, c'⟩
end Graupel.Tamper.Strong.Front
