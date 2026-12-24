import Sylvanite.Spec.Lemmas.Math.SpongeOver
import Sylvanite.Spec.Lemmas.Math.Sponge.Keccak
import Sylvanite.Spec.Lemmas.Eqns.Math.SpongeOver
/-! Over KECCAK-f, `onList` is `keccakF` on 25 words, and the sponge block is the first block of SHAKE256. -/
namespace Sylvanite.Over
open Fips202 hiding mid mid_nil absorb absorbed absorb_append absorb_one mid_block length_absorb length_mid mid_snoc absorbed_eq mid_of_dvd mid_rest
open Hash hiding midW midW_len midW_nil midW_snoc padW padW_short

theorem onList_keccak {s : List Word} (h : s.length = 25) : onList keccakState s = keccakF s := by
  have e : List.ofFn (fun i : Fin 25 => s.getD i 0) = s :=
    ext_getD 0 (by simp [h]) fun k hk => by rw [getD_of_lt _ hk, List.getElem_ofFn]
  rw [onList, ofFn_keccakState, e]

/-- Over KECCAK-f the sponge block is the first 136 bytes of SHAKE256. -/
theorem _root_.Sylvanite.spongeBlock_keccak : spongeBlock keccakState = shakeBlock := by
  funext m i
  rw [spongeBlock_eq, shakeBlock_eq, absorbed, Fips202.absorbed, absorb, Fips202.absorb]
  refine congrArg (List.getD · _ _) ?_
  generalize blocks _ _ _ = bs
  have : zeroState.length = 25 := rfl
  generalize zeroState = s at this
  induction bs generalizing s with
  | nil => rw [List.foldl_nil, List.foldl_nil]
  | cons b bs ih =>
    have hl : (xorBlock s b).length = 25 := by rw [length_xorBlock, this]
    rw [List.foldl_cons, List.foldl_cons, block, onList_keccak hl]
    exact ih _ (keccakF_length hl)

end Sylvanite.Over
