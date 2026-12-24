import Nunatak.Engine.Proof.Facts.Coins
/-! # The tags that a run decodes from the honest dealer's part -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit)

theorem decodeAttempt_of {M : EtaMac} (w : AttemptWords M) (a b : Tag) (ha : decodeTag w.1 = some a)
    (hb : decodeTag w.2.1 = some b) : decodeAttempt w = some (a, b, w.2.2) := by
  unfold decodeAttempt
  rw [ha, hb]
  rfl

theorem decode_encodeAttempt (M : EtaMac) (t : AttemptTags M) : decodeAttempt (encodeAttempt t) = some t :=
  decodeAttempt_of _ _ _ (decode_encodeTag _) (decode_encodeTag _)

theorem decode_zeroAttempt (M : EtaMac) : decodeAttempt (0 : AttemptWords M) = some 0 :=
  decodeAttempt_of _ _ _ decode_zeroTag decode_zeroTag

theorem decode_restricted {M : EtaMac} (K : ℕ) (T : Fin cap → AttemptTags M) (a : Fin cap) :
    decodeAttempt (if a.val < K then encodeAttempt (T a) else 0) = some (if a.val < K then T a else 0) := by
  split_ifs
  · exact decode_encodeAttempt M (T a)
  · exact decode_zeroAttempt M

theorem tags_inl {F : Field₂} {M : EtaMac} (p : PartOne F M) (U : Fin 256 → Tag) (T : Fin cap → AttemptTags M)
    (h1 : ∀ k, decodeTag (p.2.2.2.1 k) = some (U k)) (h2 : ∀ a, decodeAttempt (p.2.2.2.2 a) = some (T a)) :
    Part.tags F M (.inl p) = some (U, T) := by
  unfold Part.tags
  dsimp only
  simp only [h1, h2, Option.isSome_some, Option.get_some, implies_true, and_self, dite_true]

theorem tags_inr {F : Field₂} {M : EtaMac} (p : PartTwo F M) (U : Fin 256 → Tag) (T : Fin cap → AttemptTags M)
    (h1 : ∀ k, decodeTag (p.2.2.2.2.1 k) = some (U k)) (h2 : ∀ a, decodeAttempt (p.2.2.2.2.2 a) = some (T a)) :
    Part.tags F M (.inr p) = some (U, T) := by
  unfold Part.tags
  dsimp only
  simp only [h1, h2, Option.isSome_some, Option.get_some, implies_true, and_self, dite_true]

theorem sameTags : SameTags := by
  refine ⟨fun A g g' K x P hK => xi'_g A g g' K x P hK,
    fun F M A rq s own other i key a g => signingTags_attempt A rq s own other i key a g,
    decode_encodeQ, decode_encodeTag, decode_encodeAttempt, fun F M rq x U T => ?_, fun F M rq x U T => ?_⟩
  · exact tags_inl _ U _ (fun k => decode_encodeTag (U k)) (fun a => decode_restricted _ T a)
  · exact tags_inr _ U _ (fun k => decode_encodeTag (U k)) (fun a => decode_restricted _ T a)
end Nunatak.Engine.Facts
