import Refine.GlazeLasting.Proof.Argue.Tossed.Cap.Lay
/-! # Leaves and nodes, four at a time -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed.Tree
open GlazeJoined GlazeJoined.Tree
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined
open Common (Bytes)
open Fips204 Fips204.Keccak Mldsa Mldsa.Sponge
open Glaze (cshake label F)

theorem climb_spec (S : Sizes) (four : tree.Sponges) (A : Std.Array U64 25#usize) (x y : Level) (hn : four.words.val ≤ 8) (hS : S.hash = 8 * four.words.val)
    (hA : Sits (st A, 0) (cshakeHead [] (label "glaze-joined/tree-node"))) (leaf : ℕ → Bytes) (hx : Lv x.val four.words.val 64 leaf) :
    tree.climb four A x y four.words ⦃ f z _ => f.words = four.words ∧ Lv z.val four.words.val 2 (grown cshake S leaf 5) ⦄ := by
  unfold tree.climb tree.climb_loop0
  have c := coset
  step as ⟨m, hm⟩
  refine loop.spec_decr_nat (fun q => q.2.2.2.val) (fun q => q.1.words = four.words ∧ ∃ h ≤ 5, q.2.2.2.val = 2 ^ (5 - h) ∧
    Lv q.2.1.val four.words.val (2 ^ (6 - h)) (grown cshake S leaf h)) _ _ _ ?_ ⟨rfl, 0, by omega, by dsimp only; omega, hx⟩
  rintro ⟨f, lv, up, n⟩ ⟨h1, h, h5, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold tree.climb_loop0.body
  split
  · have n2 : 2 ≤ n.val := by scalar_tac
    have lt : h < 5 := by by_contra z; rw [show h = 5 by omega] at h2; omega
    have e : n.val ≤ 32 ∧ 2 ^ (6 - h) = 2 * n.val ∧ 2 ^ (6 - (h + 1)) = n.val ∧ 2 ^ (5 - (h + 1)) = n.val / 2 := by rw [h2]; interval_cases h <;> simp
    step as ⟨i, hi⟩
    rw [← h1]
    step with level_spec f A lv up i (by omega) (h1 ▸ hn) as ⟨f', z, a1, a2⟩
    step as ⟨n', hn'⟩
    refine ⟨a1, ⟨h + 1, lt, by omega, fun q hq => ?_⟩, by omega⟩
    rw [h1] at a2 ⊢
    have s : seg lv.val (q * (2 * four.words.val)) (2 * four.words.val) =
        seg lv.val (2 * q * four.words.val) four.words.val ++ seg lv.val ((2 * q + 1) * four.words.val) four.words.val := by
      rw [seg, two_mul four.words.val, List.range_add, List.map_append, List.map_map]
      exact congrArg₂ _ (List.map_congr_left fun _ _ => congrArg _ (by ring)) (List.map_congr_left fun _ _ => congrArg (V lv.val) (by ring))
    rw [a2 q (by omega), squeezed, (hA.fold _).read _ hn, cshake_eq rfl (by decide), s, wordsB, List.flatMap_append, ← wordsB, ← wordsB,
      h3 _ (by omega), h3 _ (by omega), grown, treeNode, short, hS]
  · have : h = 5 := by
      have : n.val < 2 := by scalar_tac
      rw [h2] at this; interval_cases h <;> simp at this ⊢
    subst this
    exact (spec_ok _).2 ⟨h1, h3⟩

end Refine.GlazeLasting.Argue.Tossed.Tree
