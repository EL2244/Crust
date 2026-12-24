import KeyMoves.Statement.EngineClaim
import MoulinTables.Statement.Fine

/-! # Moves of a key on rows: the calls of the key-only forger, counted by signing moves

The bounds beside the signer end at a key-only forger, so their level depends on how often it calls the hash. `ForgerAllCalls` and `ReductionCalls` charge 544
calls or more for every call of the signer, also for calls of `H₊` and looks under known seeds, which need no honest party. At `2^128` such calls these counts are
`2^137` and more. Only Commit, List and the later steps make the forger call the hash. With `h` calls of the hash and `n` such *signing moves* under all working
keys, refused ones among them, it makes at most `h + 544 n` calls over the ideal steps and `h + 1088 n` on the engine, whatever the number of other calls and
the size of batches. The cap on attempts does not bound `n`. The work beside these calls is not counted. -/
noncomputable section
namespace KeyMoves
open Common Common.KeyOnly

/-- **Many working keys,** for the forger of `UnforgeableMany`. -/
def FineMany : Prop := ∀ (ι : Type) (s : ι → Crew) (Q : ℕ) (A : Forger s (Bytes × Sig)) (h n : ℕ),
  Law.Calls Sum.isLeft A h → Law.Calls (Sum.elim (fun _ => false) (·.2.signs)) A n → MoulinTables.Asks (forgerAll s Q A) (h + 544 * n)
/-- **Beside the moves,** for the forger of `UnforgeableMoved`. -/
def FineMoved : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (ρ : Rule T) (g Q : ℕ) (A : Joint D C ρ (Bytes × Sig)) (h n : ℕ),
  Law.Calls (fun | .inl (.inl _) => true | _ => false) A h → Law.Calls (fun | .inl (.inr x) => x.2.signs | _ => false) A n →
  MoulinTables.Asks (forgerAll (ρ.crew D C) Q (Prod.fst <$> inside D C ρ 0 g A)) (h + 544 * n)
/-- **On the engine,** for the forger of `UnforgeableServed`. -/
def OnEngine.FineServed : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) (Q : ℕ) (A : Public → π.Player (Bytes × Sig)) (h n : ℕ),
  (∀ pub, (A pub).Calls (· matches .inl (.inl _)) h ∧ (A pub).Calls (fun | .inr x => x.2.signs | _ => false) n) →
  MoulinTables.Asks (forgerAll π.crew Q (π.reduction C Q A)) (h + 1088 * n)
/-- **Figures.** At `2^128` calls of the hash and `2^100` signing moves the counts pass `2^128` by less than a share `2^-17`. At `2^128` for each count, those of
`ForgerAllCalls` and `ReductionCalls` pass `2^137`, and `2^153` at batches of 512. -/
def FineFigures : Prop := (2 ^ 128 + 1088 * 2 ^ 100 : ℕ) < 2 ^ 128 + 2 ^ 111 ∧ (2 ^ 137 : ℕ) < 2 ^ 128 + 544 * 2 ^ 128 ∧
  let m' := 3 * 2 ^ 128 + 6 * 512 * 2 ^ 128; (2 ^ 153 : ℕ) < (2 ^ 128 + 544 * m') + 544 * (33 * m' + 1)

end KeyMoves
