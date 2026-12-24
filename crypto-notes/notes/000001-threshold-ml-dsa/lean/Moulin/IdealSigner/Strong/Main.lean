import Moulin.IdealSigner.Proof.Strong.Top
import Moulin.IdealSigner.Proof.Strong.Wrap
import Moulin.IdealSigner.Proof.Strong.Ends
import Moulin.IdealSigner.Proof.Strong.Digests
import Moulin.IdealSigner.Proof.Strong.Cheap
import Moulin.IdealSigner.Proof.Strong.Count
import Moulin.IdealSigner.Strong.Witness.Finder
/-! # The theorems on the strong form for the ideal signer -/
namespace Moulin.IdealSigner.Strong
theorem secure_classical : Classical := classical_of wraps ends digests
theorem secure_quantum : Quantum := quantum_of wraps ends digests
theorem base_positive : Positive := positive_of ends
theorem in_numbers : Figure := figure_of wraps ends digests
theorem solvers_cheap : Cheap := cheap
theorem covers_late : Stronger := stronger
theorem count_form : Count := count
theorem claim : Claim := ⟨secure_classical, secure_quantum, base_positive, in_numbers, solvers_cheap, covers_late, count_form⟩
theorem meets : Witness.Meets := Witness.meets
theorem one_loses : Witness.Once := Witness.once
theorem response_signs : Witness.Forms := Witness.forms
theorem two_win : Witness.Twice := Witness.twice
theorem long_loses : Witness.Longer := Witness.longer_loses
theorem split_loses : Witness.Split := Witness.split
theorem count_tight : Witness.Even := Witness.even
theorem other_wins : Witness.Other := Witness.other_wins
theorem rank_wins : Witness.Ranked := Witness.ranks
theorem message_wins : Witness.Moved := Witness.moved
theorem rejected_wins : Witness.Rejected := Witness.rejected
theorem finder_wins : Witness.Finds := Witness.finds
theorem solvers_gain : Witness.Gain := Witness.gain in_numbers base_positive
theorem plays : Witness.Plays := Witness.plays
end Moulin.IdealSigner.Strong
