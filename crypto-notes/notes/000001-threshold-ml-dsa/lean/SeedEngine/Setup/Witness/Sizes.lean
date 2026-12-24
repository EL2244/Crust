import SeedEngine.Setup.Witness.Serves
import SeedEngine.Setup.Witness.Hedged
import SeedEngine.Witness.ProgramAtSize
/-! # The premises on sizes of the claim from fresh bytes to the engine can be met -/
namespace SeedEngine.Setup.Witness
open Finset Function Classical Common
open GyreHelped.Links (Key Digest)
open _root_.SeedEngine.Setup.Setting Serving Keyed.Witness

set_option exponentiation.threshold 600 in
/-- **Real sizes.** Take an engine and a profile at the sizes of `AtSize`, with `f + 2` to 32 holders and sets for covers of two or more
members. Streams of bits, a set-up with keys of 32 bytes and digests of 64 bytes, a toy KEM and 64 fresh bytes then meet all premises
on types and sizes. -/
theorem fresh_premises (E : SeedEngine.Setting) [E.Chosen] (X : E.Profile) (h : SeedEngine.Witness.Close X)
    (a : E.f + 2 ≤ Fintype.card E.H) (a' : Fintype.card E.H ≤ 32) (b : ∀ B ∈ E.family, 2 ≤ #B) :
    ∃ (K : E.Keying) (P : Setting), P.Ok ∧ ∃ (_ : Serves E K P) (M : _), E.Sized 256 ∧ E.Rings 256 X.used ∧
      Premises K X {E.plus} M (q ^ 11) 1 1 (1 / 2 ^ 300) ∧ Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧
      Fintype.card P.Id ≤ 2 ^ 64 ∧ Fintype.card P.H ≤ 32 ∧ ∃ (W : P.Wiring) (D : Hedging W), W.κ.failure ≤ 1 / 2 ^ 174 ∧
      Fintype.card D.Fresh = 2 ^ 512 := by
  obtain ⟨ok, s, r, M, hM, -⟩ := h
  have : Nonempty E.H := Fintype.card_pos_iff.1 (by omega)
  have k : Fintype.card Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have d : Fintype.card Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨bitKeying E, under E (bitKeying E) (Classical.arbitrary _) Key (fun _ => 0) (fun _ => 0) fun _ => 0, under_ok a b,
    serves (Fintype.equivFinOfCardEq k), M, s, r, ⟨ok, hM, by norm_num [q], SeedEngine.Proof.least s r, .inl rfl, (bits_meet ..).1,
      mem_singleton_self _, fun U hU => ?_⟩, k, d, a'.trans (by norm_num), a', toy _ (fun _ z => Classical.choice (Label.some _ z)),
    Fresh.toyHedging _ _ Digest, ?_, d⟩
  · rw [mem_singleton.1 hU]; exact ok.within
  · show toyKem.failure ≤ _
    rw [toy_failure]; positivity

end SeedEngine.Setup.Witness
