import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.Model.Protocol
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common

namespace Small
theorem sent_ne {G : Setting} (hn : G.n = G.t + 1) {j k : Party G} (h : j < k) : sent j k ≠ [] := by
  have card : #(univ \ {j, k} : Finset (Party G)) = G.t - 1 := by
    rw [card_univ_sdiff, card_pair h.ne, Fintype.card_fin]; omega
  have pow (i : Party G) : 2 ^ i.val < 2 ^ G.n := Nat.pow_lt_pow_right one_lt_two i.isLt
  have set : (univ.filter fun i : Party G => ((2 ^ G.n - 1) ^^^ 2 ^ j.val ^^^ 2 ^ k.val).testBit i) = univ \ {j, k} := by
    ext i
    have := Fin.lt_def.1 h
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, Nat.testBit_xor, Nat.testBit_two_pow,
      Nat.testBit_two_pow_sub_one, i.isLt, Fin.ext_iff]
    by_cases a : j.val = i <;> by_cases b : k.val = i <;> simp only [a, b] <;> simp <;> omega
  have part : (⟨_, card⟩ : PieceSet G) ∈ pieceSets G := by
    refine List.mem_filterMap.2 ⟨(2 ^ G.n - 1) ^^^ 2 ^ j.val ^^^ 2 ^ k.val, List.mem_range.2
      (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.sub_lt (by positivity) one_pos) (pow j)) (pow k)), ?_⟩
    simp only [set, card, dite_true]
  have first : dealer (⟨_, card⟩ : PieceSet G) = some j := by
    refine List.find?_eq_some_iff_getElem.2 ⟨by simp, j, by simp, by simp, fun i hi => ?_⟩
    have : i ≠ j.val ∧ i ≠ k.val := by have := Fin.lt_def.1 h; omega
    simp [Fin.ext_iff, this]
  exact List.ne_nil_of_mem (a := ⟨_, card⟩) (by simp [sent, dealtBy, part, first])
theorem none_empty {G : Setting} (hn : G.n = G.t + 1) (j : Party G) : (above j).filter (sent j · = []) = [] :=
  List.filter_eq_nil_iff.2 fun k hk => by simpa using sent_ne hn (by simpa [above] using hk)
end Small

end Rime.BoundSessions.Model
