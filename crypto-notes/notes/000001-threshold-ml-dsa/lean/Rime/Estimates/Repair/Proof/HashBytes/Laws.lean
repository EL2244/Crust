import Rime.Estimates.Proof.HashBytes.Laws
import Rime.Estimates.Repair.Proof.Bound.Fit
import Rime.Estimates.Repair.Proof.HashBytes.CleanSize
import Rime.Estimates.Repair.Proof.HashBytes.OrderSize
import Rime.Estimates.Repair.Proof.HashBytes.Read
import Rime.Estimates.Repair.Proof.HashBytes.Spec
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Encoding Rime.Estimates.Repair.Bound
variable {G : Setting} {T : Signer G} {C : Coding T}
theorem read_law (S : C.Sound) (z : Ora T) (h : ∀ rho, z ≠ .a rho) : (unif (B C.L)).map (fun o => C.reading (stream o) z) = z.law := by
  rw [← S.law z h, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, S.fill z _ _ h]
  exact (congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _)
def sample (i : Party G) (P : PieceSet G) : List (Point G) := let vk := (G.W.identity.gen 0).1; let ek := (G.W.kem.gen 0).1
  [.identity 0, .description ⟨[], fun _ => vk⟩, .run 0 0 0, .draw 0 0 .nonce, .entry (.four none), .round 0 0 0 0, .view 0 0 [] [],
    .pair 0 0 0 0 (G.W.kem.enc ek 0).1, .pad 0, .tag 0 [], .give 0, .group 0 0 0,
    .publicValues ⟨0, 0, fun j => List.replicate (dealtBy j).length 0, 0⟩, .mac 0 0 0 [], .box 0 0, .certify 0 0 ([], 0),
    .mend 0 0 (.kem 0), .wrap 0 0 0 0 (G.W.kem.enc ek 0).1, .piece 0 P 0, .pieceKey 0 0 P, .dealDraw 0 .coin, .coin 0 i 0,
    .dealDigest 0 i i [], .rho 0 0, .partyKey 0 {i} [], .image 0 i 0]
theorem tagged (i : Party G) (P : PieceSet G) (b k : ℕ) (h : k < 18 ∨ b ≤ k ∧ k < b + 8) : ∃ x : Point G, Small x ∧ no b x = k := by
  have s : ∀ x ∈ sample i P, Small x := by simp [sample, Small, Listed]
  have m : k ∈ (sample i P).map (no b) := by simp only [sample, List.map, no, List.mem_cons]; omega
  obtain ⟨x, hx, e⟩ := List.mem_map.1 m
  exact ⟨x, s x hx, e⟩
theorem small_ne {x : Point G} (h : Small x) (z) : x ≠ .other z := by rintro rfl; exact h
export Rime.Estimates.Whole (quorum)
theorem laws : Laws := by
  intro ρ hl W C' ld _ _ _ w i
  have a := (by decide : ∀ ρ ∈ rows, ρ.n ≤ 10 ∧ ρ.K ≤ 1000 ∧ 1 ≤ ρ.K) ρ hl
  refine ⟨read_law (sounds ρ hl W w i.1 i.2.2), (sounds ρ hl W w i.1 i.2.2).fill, fun k hk => ?_⟩
  have z : Sizes w := ⟨i.1, i.2.1, a.1, by rw [i.2.2]; decide⟩
  by_cases c : k < 26
  · obtain ⟨x, s, rfl⟩ := tagged ld C' 18 k (by omega)
    obtain ⟨p, e⟩ := (framedFlags i.2.2 x (small_ne s)).2
    exact ⟨.h x, p, ⟨small_sized s, small_length z s⟩, e⟩
  · obtain ⟨S⟩ := quorum (G := Masked.setting ρ W) (row_sizes ρ hl).2.1.le
    have j : Fin ρ.K := ⟨0, a.2.2⟩
    have : ∃ x : Masked.Point ρ W, noFlags x = k ∧ SizedFlags x ∧ ∀ gid mu S cms sealed, x = .session gid mu S cms sealed → mu.length = 64 := by
      interval_cases k
      exacts [⟨.handle 0, rfl, trivial, nofun⟩, ⟨.token 0 ld 0 0, rfl, trivial, nofun⟩, ⟨.nonce 0 j, rfl, trivial, nofun⟩,
        ⟨.coin 0 0 j, rfl, trivial, nofun⟩, ⟨.mask 0 j, rfl, trivial, nofun⟩, ⟨.commit 0 ld 0, rfl, trivial, nofun⟩,
        ⟨.session 0 (List.replicate 64 0) S 0 0, rfl, trivial, by rintro _ _ _ _ _ ⟨⟩; simp⟩,
        ⟨.challenges 0 fun _ => List.replicate 48 0, rfl, fun _ => by simp, nofun⟩, ⟨.estimate 0, rfl, trivial, nofun⟩]
    obtain ⟨x, rfl, s, m⟩ := this
    obtain ⟨p, e⟩ := (sessionFlags x).2
    exact ⟨.s x, p, ⟨s, sizeFlags a.1 a.2.1 x s m⟩, e⟩
end Rime.Estimates.Repair.Whole
