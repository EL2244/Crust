import Refine.LargeEngine.Proof.Honest.Pairs
import Refine.SeedEngine.Proof.Setup.Met
/-! # Seven holders play both set-ups -/
noncomputable section
namespace Refine.LargeEngine.Proof.Ends
open Classical Rust Refine.SeedEngine
open Common (Bytes)
open Refine.SeedEngine.Proof.Setup (plainKem cutTo cutTo_length cutTo_inj cutTo_cutTo)

theorem jointMatched : JointMatched := fun t k K J S => by
  have p : ∀ j < t.n.val, ∀ l < t.n.val, pairAt (K j) l = (k j).pair l := fun j hj l hl => by
    rw [pairAt, (S j hj).keys.1, (J j hj).1, List.getD_eq_getElem _ _ (by simpa)]; simp
  intro j hj
  refine ⟨(S j hj).names.1.trans (J j hj).1, (S j hj).names.2.1.trans (J j hj).2.1, fun l hl => ?_⟩
  by_cases e : l = j
  · rw [e]
  · rw [p j hj l hl, p l hl j hj, ((J j hj).2.2 l hl).2.2 e]

set_option maxRecDepth 100000 in
theorem setUpsMet : SetUpsMet := fun t L V s s' full => by
  let d (j : ℕ) : Bytes := [Fin.ofNat 256 j]
  have sized : plainKem.Sized := by
    refine ⟨cutTo_length 1568, ?_⟩
    intro k c x e
    rw [← Option.some.inj e]; exact cutTo_length 1568 c
  obtain ⟨k, h1, h2, h3⟩ := pairsAgree plainKem t d s sized V L.2.2.2 (fun j hj => (full j (L.1 ▸ hj)).1) (by
      rw [L.1]
      refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
      have := cutTo_inj (n := 1568) (by omega) e
      simp only [List.mem_range] at ha hb
      simp only [d, List.getD_cons_zero, Fin.ofNat, Fin.mk.injEq] at this
      omega)
    fun _ _ _ _ => ⟨_, rfl, congrArg some (cutTo_cutTo (by omega) _)⟩
  obtain ⟨k', g1, g2, g3⟩ := Threes.groupsAgree t k s' V L.2.2.2 (fun j hj => (full j (L.1 ▸ hj)).2) h2 h3
  rw [L.1] at h1 g1 g3
  exact ⟨plainKem, d, k, k', sized, h1, g1, g2, fun j hj => (g3 j hj).2.1⟩

end Refine.LargeEngine.Proof.Ends
