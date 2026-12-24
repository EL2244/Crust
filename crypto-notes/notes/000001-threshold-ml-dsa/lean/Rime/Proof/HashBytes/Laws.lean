import Rime.Proof.Bound.Fit
import Rime.Proof.HashBytes.CleanSize
import Rime.Proof.HashBytes.OrderSize
import Rime.Proof.HashBytes.Read
import Rime.Proof.HashBytes.Spec
noncomputable section
namespace Rime.Whole
open Classical Finset Shared.Games Common Rime.Encoding Rime.Bound
variable {G : Setting} {T : Signer G} {C : Coding T}
theorem read_law (S : C.Sound) (z : Ora T) (h : ∀ rho, z ≠ .a rho) : (unif (B C.L)).map (fun o => C.reading (stream o) z) = z.law := by
  rw [← S.law z h, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, S.fill z _ _ h]
  exact (congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _)
def sample (i : Party G) (P : PieceSet G) : List (Point G) := let vk := (G.W.identity.gen 0).1; let ek := (G.W.kem.gen 0).1
  [.identity 0, .description ⟨[], fun _ => vk⟩, .run 0 0 0, .draw 0 0 .nonce, .entry (.four none), .round 0 0 0 0, .view 0 0 [] [],
    .pair 0 0 0 0 (G.W.kem.enc ek 0).1, .pad 0, .tag 0 [], .give 0, .group 0 0 0,
    .publicValues ⟨0, 0, fun j => (0, List.replicate (if G.pairs then (above j).length else 0) 0, if G.pairs then none else some vk), 0⟩,
    .mac 0 0 0 [], .box 0 0, .certify 0 0 ([], 0), .id 0, .piece 0 P 0, .pieceKey 0 0 P, .dealDraw 0 .coin, .rootKey 0, .coin 0 i 0,
    .dealDigest 0 i i [], .rho 0 0, .pairKey 0, .image 0 i 0]
theorem tagged (i : Party G) (P : PieceSet G) (b k : ℕ) (h : k < 16 ∨ b ≤ k ∧ k < b + 10) : ∃ x : Point G, Small x ∧ no b x = k := by
  have s : ∀ x ∈ sample i P, Small x := by
    simp only [sample, List.forall_mem_cons, Small, List.not_mem_nil, false_imp_iff, implies_true, List.length_nil]
    refine ⟨trivial, by omega, trivial, trivial, trivial, by omega, by omega, by omega, trivial, by omega, trivial, trivial,
      fun j => ⟨by simp, by cases G.pairs <;> simp⟩, by omega, trivial, by omega, trivial, trivial, trivial, trivial, trivial,
      trivial, by omega, trivial, trivial, trivial, trivial⟩
  have m : k ∈ (sample i P).map (no b) := by simp only [sample, List.map, no, List.mem_cons]; omega
  obtain ⟨x, hx, e⟩ := List.mem_map.1 m
  exact ⟨x, s x hx, e⟩
theorem small_ne {x : Point G} (h : Small x) (z) : x ≠ .other z := by rintro rfl; exact h
theorem quorum (h : G.t ≤ G.n) : Nonempty (SignerSet G) :=
  let ⟨S, _, e⟩ := exists_subset_card_eq (s := (univ : Finset (Party G))) (n := G.t) (by simpa); ⟨⟨S, e⟩⟩
theorem laws : Laws := by
  have a : ∀ ℓ ∈ lines, ℓ.n ≤ 5 ∧ ℓ.t ≤ 5 ∧ ℓ.K ≤ 900 := by decide
  have a' : ∀ ρ ∈ allowed, ρ.n ≤ 5 ∧ ρ.t ≤ 5 ∧ ρ.K ≤ 900 := by decide +kernel
  refine ⟨fun ℓ hl W C' ld _ _ _ w i => ⟨read_law (sounds.1 ℓ hl W w i.1 i.2.2), fun k hk => ?_⟩,
    fun ρ hl W C' ld _ _ _ w i => ⟨read_law (sounds.2 ρ hl W w i.1 i.2.2), fun k hk => ?_⟩⟩
  · have z : Sizes w := ⟨i.1, i.2.1, (a ℓ hl).1, by rw [i.2.2]; decide⟩
    rcases hk with hk | hk
    · obtain ⟨x, s, rfl⟩ := tagged ld C' 16 k (by omega)
      obtain ⟨p, e⟩ := (framedOpen i.2.2 x (small_ne s)).2
      exact ⟨.h x, p, ⟨small_sized s, small_length z s⟩, e⟩
    · obtain ⟨S⟩ := quorum (G := Open.setting ℓ W) (line_sizes ℓ hl).2.1
      have : ∃ x : Open.Point ℓ W, noOpen x = k ∧ ∀ gid mu S pick cms sealed, x = .ct gid mu S pick cms sealed → mu.length = 64 := by
        obtain ⟨_, _⟩ := hk
        interval_cases k
        exacts [⟨.offer 0 ld 0, rfl, nofun⟩, ⟨.ns 0 ld 0 0, rfl, nofun⟩, ⟨.cs 0 ld 0 0, rfl, nofun⟩, ⟨.handle 0, rfl, nofun⟩,
          ⟨.tau 0 ld 0 0 S, rfl, nofun⟩, ⟨.nonce 0 0, rfl, nofun⟩, ⟨.cm 0 ld S 0, rfl, nofun⟩,
          ⟨.ct 0 (List.replicate 64 0) S 0 0 0, rfl, by rintro _ _ _ _ _ _ ⟨⟩; simp⟩, ⟨.floor 0 ld 0, rfl, nofun⟩]
      obtain ⟨x, rfl, m⟩ := this
      obtain ⟨p, e⟩ := (sessionOpen x).2
      exact ⟨.s x, p, ⟨trivial, sizeOpen (a ℓ hl).1 (a ℓ hl).2.1 (a ℓ hl).2.2 x m⟩, e⟩
  · have z : Sizes w := ⟨i.1, i.2.1, (a' ρ hl).1, i.2.2.short⟩
    rcases or_assoc.2 hk with hk | hk
    · obtain ⟨x, s, rfl⟩ := tagged ld C' _ k hk
      obtain ⟨p, e⟩ := (framedMasked i.2.2 x (small_ne s)).2
      exact ⟨.h x, p, ⟨small_sized s, small_length z s⟩, e⟩
    · obtain ⟨S⟩ := quorum (G := Masked.setting ρ W) (row_sizes ρ hl).2.1
      have j : Fin ρ.K := ⟨0, (row_sizes ρ hl).2.2⟩
      have : ∃ x : Masked.Point ρ W, noMasked (sess w.pre) x = k ∧ SizedMasked x ∧ ∀ gid mu S cms sealed, x = .session gid mu S cms sealed → mu.length = 64 := by
        obtain ⟨m, _, rfl⟩ : ∃ m < 8, k = sess w.pre + m := ⟨k - sess w.pre, by omega, by omega⟩
        interval_cases m
        exacts [⟨.handle 0, rfl, trivial, nofun⟩, ⟨.token 0 ld 0 0, rfl, trivial, nofun⟩, ⟨.nonce 0 j, rfl, trivial, nofun⟩,
          ⟨.coin 0 0 j, rfl, trivial, nofun⟩, ⟨.mask 0 j, rfl, trivial, nofun⟩, ⟨.commit 0 ld 0, rfl, trivial, nofun⟩,
          ⟨.session 0 (List.replicate 64 0) S 0 0, rfl, trivial, by rintro _ _ _ _ _ ⟨⟩; simp⟩,
          ⟨.challenges 0 fun _ => List.replicate 48 0, rfl, fun _ => by simp, nofun⟩]
      obtain ⟨x, rfl, s, m⟩ := this
      obtain ⟨p, e⟩ := (sessionMasked i.2.2 x).2
      exact ⟨.s x, p, ⟨s, sizeMasked (a' ρ hl).1 (a' ρ hl).2.1 (a' ρ hl).2.2 z.pre x s m⟩, e⟩
end Rime.Whole
