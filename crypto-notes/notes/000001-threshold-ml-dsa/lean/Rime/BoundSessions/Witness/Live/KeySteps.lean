import Rime.BoundSessions.Witness.Live.KeyWorld
import Rime.BoundSessions.Witness.Live.KeyZero
import Rime.Witness.Live.KeySteps
namespace Rime.BoundSessions.Live
export Rime.Live (Ids Toy group0 image_zero ite_bind keys_zero listed0 mapM_some mem_parties p0 pieces_zero pub0 rec0 cert0 secret_le shareOf_zero sig0 toySeed xor_ones ids_pub0)
end Rime.BoundSessions.Live
noncomputable section
namespace Rime.BoundSessions.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable (y : Toy)
def held0 (i : Party y.G) : Held y.G := ⟨⟨i, 0, fun _ => 0⟩, 0, fun _ => 0⟩
variable {y} {T : Signer y.G} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
theorem val_payload (rs i j) : val (toyTable T sess fips) (dealSeeds rs i j) = some (.replicate (sent i j).length 0) := by
  rw [dealSeeds, val_mapM _ _ _ (fun _ => 0) fun _ _ => rfl, List.map_const']
theorem val_view (V k es) : val (toyTable T sess fips) (view V k es) =
    some (if k = 2 ∧ ∃ j, toyH (.entry (es j)) = B.take 64 (2 : Key) then 1 else 0) := by
  rw [view, val_bind, val_mapM _ _ _ (fun j => toyH (.entry (es j))) fun _ _ => rfl]
  simp [toyTable, toyH, mem_parties]
theorem val_load (hy : y.Fit) (i) (P : Public y.G) (x : List Key) : val (toyTable T sess fips) (load P i x) =
    if Ids P i ∧ ∀ C ∈ held i, 0 = P.img C then some ⟨⟨i, 0, fun _ => 0⟩, 0,
      fun j => if y.pairs ∧ j ≠ i then x.getD (1 + (others i).idxOf j) 0 else 0⟩ else none := by
  simp only [load, val_bind, val_H, val_expand, val_keyId _ hy, val_test, val_mapM', Option.bind_some, ite_bind, val_pure, val_ite,
    val_piece _ hy, mapM_some, fun C => congrFun (pieces_zero i) C, shareOf_zero, hy.check, val_all, toyTable, toyH, zeroAns, image_zero, Ids]
  simp only [ite_eq_left_iff, reduceCtorEq, imp_false, not_not, implies_true, if_true, Prod.fst_zero, Prod.snd_zero,
    eq_comm (a := (0 : Dig))]
  by_cases h : y.pairs = true <;> simp only [h, if_true, if_false, forall_true_left, Bool.false_eq_true, false_imp_iff, and_true,
    ite_and, and_assoc, true_and, false_and]
theorem held0_eq (i : Party y.G) (k : ℕ) : (⟨⟨i, 0, fun _ => 0⟩, 0,
    fun j => if y.pairs ∧ j ≠ i then (List.replicate k 0).getD (1 + (others i).idxOf j) 0 else 0⟩ : Held y.G) = held0 y i := by
  unfold held0; congr; funext j; simp
theorem val_unbox (s gid i) (x x' : Bytes) (m : Dig) (h : xorBytes x (1 : B (32 * y.G.width)).bytes = x') :
    val (toyTable T sess fips) (unbox s gid i (x, m)) = if (fun _ => x'.sum) = m then some x' else none := by
  simp only [unbox, val_bind, val_H, val_test, Option.bind_some, ite_bind, val_pure, toyTable, toyH, zeroAns, h]
theorem val_check : val (toyTable T sess fips) (check (p0 y) (rec0 y)) = some (group0 y) := by
  simp [check, val_test, val_all, toyTable, toyH, zeroAns, rec0, pub0, cert0, sig0, p0, listed0, group0]
theorem val_recover (hy : y.Fit) (i : Party y.G) : val (toyTable T sess fips) (recover (p0 y) (toySeed y.n i) i (rec0 y)) =
    some (group0 y, held0 y i) := by
  have h : 32 * secretLength i ≤ 32 * y.G.width := Nat.mul_le_mul_left _ (secret_le i)
  rw [recover, val_bind, val_check]
  simp only [val_bind, Option.bind_some, rec0, cert0]
  rw [val_unbox _ _ _ _ _ _ (xor_ones h), if_pos (by simp; rfl), Option.bind_some, keys_zero, val_load hy,
    if_pos ⟨ids_pub0 i, fun _ _ => rfl⟩, held0_eq]; rfl
end Rime.BoundSessions.Live
