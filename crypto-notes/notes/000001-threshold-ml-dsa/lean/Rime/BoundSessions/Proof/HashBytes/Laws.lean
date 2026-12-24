import Rime.BoundSessions.Proof.HashBytes.OrderSize
import Rime.BoundSessions.Proof.HashBytes.Read
import Rime.BoundSessions.Proof.HashBytes.Spec
namespace Rime.BoundSessions.Whole
export Rime.Whole (stream)
end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Finset Shared.Games Common Rime.BoundSessions.Encoding Rime.BoundSessions.Bound
variable {G : Setting} {T : Signer G} {C : Coding T}
theorem read_law (S : C.Sound) (z : Ora T) (h : ∀ rho, z ≠ .a rho) : (unif (B C.L)).map (fun o => C.reading (stream o) z) = z.law := by
  rw [← S.law z h, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, S.fill z _ _ h]
  exact (congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _)
def sample (i : Party G) (P : PieceSet G) : List (Point G) := let vk := (G.W.identity.gen 0).1; let ek := (G.W.kem.gen 0).1
  [.identity 0, .description ⟨[], fun _ => vk⟩, .run 0 0 0, .draw 0 0 .nonce, .entry (.four []), .round 0 0 0 0, .view 0 0 [] [],
    .pair 0 0 0 0 (G.W.kem.enc ek 0).1, .pad 0, .tag 0 [], .give 0, .group 0 0 0,
    .publicValues ⟨0, 0, fun j => (0, List.replicate (if G.pairs then (above j).length else 0) 0, if G.pairs then none else some vk), 0⟩,
    .mac 0 0 0 [], .box 0 0, .certify 0 0 ([], 0), .id 0, .piece 0 P 0, .pieceKey 0 0 P, .dealDraw 0 .coin, .rootKey 0, .coin 0 i 0,
    .dealDigest 0 i i [], .rho 0 0, .pairKey 0, .image 0 i 0, .lock 0 0]
theorem tagged (i : Party G) (P : PieceSet G) (b k : ℕ) (h : k < 16 ∨ b ≤ k ∧ k < b + 10 ∨ k = 44) : ∃ x : Point G, Small x ∧ no b x = k := by
  have s : ∀ x ∈ sample i P, Small x := by
    simp only [sample, List.forall_mem_cons, Small, List.not_mem_nil, false_imp_iff, implies_true, List.length_nil]
    refine ⟨trivial, by omega, trivial, trivial, ⟨by simp, by simp, by simp⟩, by omega, by omega, by omega, trivial, by omega, trivial, trivial,
      fun j => ⟨by simp, by cases G.pairs <;> simp⟩, by omega, trivial, by omega, trivial, trivial, trivial, trivial, trivial,
      trivial, by omega, trivial, trivial, trivial, trivial, trivial⟩
  have m : k ∈ (sample i P).map (no b) := by simp only [sample, List.map, no, List.mem_cons]; omega
  obtain ⟨x, hx, e⟩ := List.mem_map.1 m
  exact ⟨x, s x hx, e⟩
theorem small_ne {x : Point G} (h : Small x) (z) : x ≠ .other z := by rintro rfl; exact h
end Rime.BoundSessions.Whole
