import Sylvanite.Spec.Sponge.Keccak
import Sylvanite.Spec.Lemmas.Math.SpongeOver
import Sylvanite.Spec.Lemmas.Eqns.Spec.SpongeOver
import Sylvanite.Spec.Lemmas.Eqns.Spec.Sponge.Shake
/-!
The SHAKE state's 17 + 8 lanes agree with its 25-lane form `lanes`, and `spongeBlock (onLanes g)` equals `sponge.hash
g`.
-/
namespace Sylvanite.Shake
open Fips202 Hash

theorem lanes_left (s : State) (j : Fin 17) : lanes s (j.castAdd 8) = s.1 j := Fin.append_left ..
theorem lanes_right (s : State) (j : Fin 8) : lanes s (j.natAdd 17) = s.2 j := Fin.append_right ..

theorem lanes_xor (s : State) {b : List Byte} (hb : b.length = 136) :
    lanes (sponge.xor s.1 fun i => wordAt b i, s.2) = xorIn (lanes s) b := by
  funext i
  refine Fin.addCases (m := 17) (n := 8) (fun j => ?_) (fun j => ?_) i
  · rw [xorIn, lanes_left, lanes_left]; rfl
  · have : wordAt b (17 + j) = 0 := by
      rw [wordAt, List.drop_of_length_le (by omega)]; rfl
    rw [xorIn, lanes_right, lanes_right, Fin.val_natAdd, this]
    exact BitVec.xor_zero.symm

/-- The code over the function `g` computes the sponge over `g`. -/
theorem spongeBlock_onLanes (g : State → State) : spongeBlock (onLanes g) = sponge.hash g := by
  funext m i
  have key : ∀ (bs : List (List Byte)) (s : State), (∀ b ∈ bs, b.length = 136) →
      bs.foldl (fun s b => onLanes g (xorIn s b)) (lanes s) =
        lanes ((bs.map fun b (i : Fin 17) => wordAt b i).foldl
          (fun s b => g (sponge.xor s.1 b, s.2)) s) := by
    intro bs
    induction bs with
    | nil => exact fun _ _ => rfl
    | cons b bs ih =>
      intro s h
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← ih _ fun c hc => h c (.tail _ hc),
        ← lanes_xor s (h b (.head _)), onLanes, Equiv.symm_apply_apply]
  have h0 : (fun _ => 0) = lanes sponge.iv := by
    funext i
    refine Fin.addCases (m := 17) (n := 8) (fun j => ?_) (fun j => ?_) i
    · exact (lanes_left sponge.iv j).symm
    · exact (lanes_right sponge.iv j).symm
  simp only [spongeBlock]
  rw [h0, key _ _ (length_blocks (Nat.div_mul_le_self _ _))]
  exact lanes_left _ i

end Sylvanite.Shake
