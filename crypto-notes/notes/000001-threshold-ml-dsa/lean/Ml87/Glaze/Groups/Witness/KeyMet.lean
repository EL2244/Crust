import Ml87.Glaze.Groups.Statement.Met
import Ml87.Glaze.Groups.Proof.Check.Main
import Ml87.Glaze.Centred.Game.Proof.Honest.Path
/-! # The joined form on small groups: a passing deal for each key -/
noncomputable section
namespace Glaze.Game.Joined.Check
open Common hiding Vec
open Common.KeyOnly JointTest Classical Row
open Finset hiding image
variable {ρ : Row}

/-- The copies of `witness`, with the key `s` in the noise of party `o`. The top coefficient is 1 at the first place of a polynomial and where the key is zero. -/
def noises (o : Party ρ) (s : Pair) (i : Party ρ) : Pair := -entries ρ (.own i) + if i = o then (32 * ρ.m : ℤ) • s else 0
def top (s : Pair) : Response := fun k => if k.val % 256 = 0 ∨ modp s.1 k = 0 then 1 else 0
def keyed (o : Party ρ) (s : Pair) : Deal ρ := ⟨entries ρ, noises o s, fun i k => modp s.1 k + xAt i ^ (ρ.T - 1) * top s k⟩
theorem noises_secret (o : Party ρ) (s : Pair) (p) : (Deal.mk (entries ρ) (noises o s) p).secret = s := by
  have m : (0 : ℤ) < ρ.m := Nat.cast_pos.2 (Nat.succ_pos _)
  have z (v : ℤ) : (32 * ρ.m * v + 16 * ρ.m : ℤ) / (32 * ρ.m) = v := by
    rw [add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  have part (i) : (Deal.mk (entries ρ) (noises o s) p).part i = if i = o then s else 0 := by
    simp only [Deal.part, noises, add_neg_cancel_left]
    split_ifs
    · exact Prod.ext (funext fun _ => z _) (funext fun _ => z _)
    · exact Prod.ext (funext fun _ => by simpa [divided] using z 0) (funext fun _ => by simpa [divided] using z 0)
  simp [Deal.secret, part]
theorem keyed_mem (c : ρ.Class) (T : 2 ≤ ρ.T) (o : Party ρ) (s : Pair) : keyed o s ∈ (deal ρ).support := by
  have := dealt c (entries ρ) (noises o s) (Pi.single ⟨ρ.T - 2, by omega⟩ (top s))
  rwa [noises_secret, show (fun i : Party ρ => modp s.1 + ∑ e : Fin (ρ.T - 1), xAt i ^ (e.val + 1) • (Pi.single ⟨ρ.T - 2, by omega⟩ (top s) : Fin (ρ.T - 1) → Response) e) =
    fun i k => modp s.1 k + xAt i ^ (ρ.T - 1) * top s k from funext fun i => funext fun k => by
      rw [sum_eq_single ⟨ρ.T - 2, by omega⟩ (fun e _ ne => by rw [Pi.single_eq_of_ne ne, smul_zero]) (by simp)]
      simp [show ρ.T - 2 + 1 = ρ.T - 1 by omega]] at this
theorem weights_one (c : ρ.Class) (T : 2 ≤ ρ.T) : ∑ i ∈ ({i | i.val < ρ.T - 1} : Finset (Party ρ)), Groups.lagrange {i | i.val < ρ.T - 1} i = 1 := by
  have N := c.sizes.2.1
  simpa using Groups.interpolate (S := ({i | i.val < ρ.T - 1} : Finset (Party ρ))) c.sizes.2.2.1 1
    (by rw [Polynomial.natDegree_one]; exact card_pos.2 ⟨⟨0, by omega⟩, mem_filter.2 ⟨mem_univ _, show 0 < ρ.T - 1 by omega⟩⟩)
theorem keyMet : KeyMet := by
  refine ⟨Game.Path.exists_even, fun ρ h L c s => ?_⟩
  have k := Groups.keys_class h
  have n (r) := numbers _ (lineAt_mem h c r)
  have T : 2 ≤ ρ.T := (n 0).2.2.2.2
  let o : Party ρ := ⟨0, by have := k.sizes.2.1; omega⟩
  have key : (keyed o s).secret = s := noises_secret ..
  have long {S : Finset (Party ρ)} {r i} (e : #S = (lineAt ρ r).T') (m : i ∈ S) :
      ((lineAt ρ r).keyCheck (((keyed o s).heldBy i).rest S i)).isSome ∧ (lineAt ρ r).Long (((keyed o s).heldBy i).rest S i) := by
    rw [show ((keyed o s).heldBy i).rest S i = ((witness ρ).heldBy i).rest S i from rfl, rest_witness k m, e]
    exact ⟨spike_passes (n r).1 (n r).2.1 (n r).2.2.1, by
      simp only [Line.Long, spike, Pi.single_apply, ite_pow, zero_pow two_ne_zero, sum_ite_eq', mem_univ, if_true]; exact (n r).2.2.2.1⟩
  have pass : (L.dealer L.tests).pass (keyed o s) := by
    refine ⟨fun S r e _ i m => (long e m).1, fun S r e _ i m => (long e m).2, fun j => ⟨fun i => ⟨1, ?_⟩, 0, ?_⟩⟩
    · have one : ¬ (finProdFinEquiv (j, (1 : Fin 256))).val % 256 = 0 := by show ¬ (1 + 256 * j.val) % 256 = 0; omega
      simp only [keyed, top, one, false_or]
      split_ifs with z
      · rw [z, zero_add, mul_one]; exact pow_ne_zero _ (Groups.xAt_ne k.sizes.2.2.1 i)
      · rwa [mul_zero, add_zero]
    · have D : (ρ.D : ZMod 1048573) ≠ 0 := ((ZMod.isUnit_iff_coprime ..).2 (Groups.scale_prime k)).ne_zero
      have zero : top s (finProdFinEquiv (j, (0 : Fin 256))) = 1 := if_pos (.inl (show (0 + 256 * j.val) % 256 = 0 by omega))
      simp only [Groups.modp_share, key, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
      simp only [keyed, zero, mul_one, mul_add, sum_add_distrib, ← sum_mul, weights_one k T, one_mul, nsmul_eq_mul]
      simpa [D] using first_ne k T
  exact ⟨_, keyed_mem k T o s, pass, key⟩

end Glaze.Game.Joined.Check
