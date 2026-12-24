import Ml87.Nilas.Statement.BoundU
import Ml87.Nilas.Witness.Vouches
-- A copy of `Nilas.Witness.Ranked` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A witness for Theorem B's premise on the output's list

The forger of `Nilas.Witness.Vouches`, on a list of distinct keys, meets `Ranked 1` and wins for sure. -/
noncomputable section
namespace Nilas.Witness
open Common ShortLived ShortLived.Witness Classical Function

/-- An identity scheme with many keys that binds nothing. -/
abbrev loose : SigScheme Bytes fun _ => Out := ⟨ℕ, Unit, Unit, pure (0, ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
/-- A committee of `T` distinct keys, the first that of party 0, a certificate for the key vector 0, and one signature. -/
def claim' (T : ℕ) (a : Rho × Mat) (σ : Sig) : Output loose :=
  ⟨⟨T, T, 0, List.range T⟩, ⟨List.range' 1 T, a.1, a.2, high 0, ⟨0, 0, []⟩, List.replicate T ()⟩, 0, [], [], [σ]⟩
def forger' (P : Params) : Adversary P loose := fun i => do
  pure (claim' P.T i.1 (← zeroSig (fun x => call (R := Move.Reply) (Move.point (.h x))) i.1 (formatted [] [])))
def WinsOnDistinctKeys : Prop := ∀ P : Params, 2 ≤ P.T → P.T ≤ 128 →
  U.Ranked 1 (forger' P) ∧ Verified.chance P loose 1 (forger' P) = 1

theorem winsOnDistinctKeys : WinsOnDistinctKeys := fun P h2 h128 => by
  refine ⟨fun i _ _ _ _ k => (by convert List.nodup_iff_count_le_one.1 (List.nodup_range (n := P.T)) k; rfl), sure _ fun g => ?_⟩
  have e : ∀ x, fixed g (hashH x : Code ℕ P.b Out) = .pure (g (.h x)) := fun _ => rfl
  have win : ∀ a : Rho × Mat, fixed g (Verified.wins P loose a (claim' P.T a (zeroAt (fun x => g (.h x)) a (formatted [] [])))
      ⟨[(0, ())], [], fun _ => none, 0, []⟩) = .pure True := fun a => by
    have pk : ∀ σ, (claim' P.T a σ).c.pk a = PK.of a 0 := fun _ => by simp [claim', Certificate.pk, PK.of]
    have key : ∀ σ j, 1 ≤ j → j ≤ P.T → (claim' P.T a σ).L.key j = some (j - 1) := fun _ j _ _ => by
      simp only [claim', Committee.key]; rw [if_neg (by omega), List.getElem?_range (by omega)]
    simp only [Verified.wins, verifier, pk]
    rw [if_neg (by simp [claim'])]
    simp only [fixed_bind, G, fixed_call, PMF.pure_bind, fixed_pure]
    rw [fixed_all g (fun x hx => by
      have := List.mem_range'_1.1 (List.of_mem_zip hx).1
      rw [key _ x.1 this.1 (by omega)]; rfl), PMF.pure_bind,
      fixed_all g (fun x hx => by rw [List.mem_singleton.1 hx]; exact accepts_zero e a _), PMF.pure_bind, PMF.pure_bind]
    congr 1
    refine eq_true ⟨⟨⟨⟨h2, le_rfl, h128, by simp [claim'], by simp [claim']⟩, rfl, by simp [claim'], List.pairwise_lt_range' ..,
      fun j hj => ?_, by simp [claim'], by simp⟩, by simp [claim'], by simp [claim'], by simp⟩, by simp [claim'], 1, ?_, 0, (0, ()), rfl,
      by simp, key _ 1 le_rfl (by omega), by simp [State.approvals, claim']⟩
    · have := List.mem_range'_1.1 hj; exact ⟨this.1, by simp only [claim']; omega⟩
    · exact List.mem_range'_1.2 ⟨le_rfl, by omega⟩
  exact (congrArg (PMF.bind (unif (Rho × Mat))) (funext win)).trans (PMF.bind_const ..)
end Nilas.Witness
