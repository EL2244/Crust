import Refine.MoulinMajorityFull.Proof.AbsTables
import Refine.MoulinMajorityFull.Proof.FipsBallMath
import Refine.MoulinMajorityFull.Proof.StreamXof
/-! # The steps of FIPS 204 at a fixed hash

The game writes the digest μ and verification as programs that call H. At a fixed table of H each has one value, which
this module names. H gives 256 bytes, so a SampleInBall that needs more lies outside the claims. -/
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games

/-- The table of H, which stands for the first 256 bytes of SHAKE256. -/
def Tables.H (X : Tables) (y : Bytes) : Out := X.ora (.h y)
namespace Fips
/-- The 256 bytes serve SampleInBall: after the 8 bytes of signs, they hold an accepted place for each of the 49 steps. -/
@[irreducible] def Full (o : Out) : Prop := ((List.ofFn o).drop 8 |>.foldl (fun i j => if i < 256 ∧ j.val ≤ i then i + 1 else i) 207) = 256
variable (H : Bytes → Out)
def muOf (pk : PK) (M : Bytes) : Bytes := take 64 (H (take 64 (H pk.encode) ++ M))
/-- A z - c t1 2^13, where c is SampleInBall on H(ct). -/
def nearOf (pk : PK) (ct : Bytes) (z : Vec 5 Fq) : Vec 6 Fq :=
  pk.A.app z - scale (sampleInBall (H ct)) fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)
/-- The last test of Verify_internal, on mu and a decoded signature. Each coefficient of z has a size below 2^19 - 196,
and c~ is the hash of mu and of the high bits that the hints give. -/
def Accepts (pk : PK) (mu : Bytes) (s : Sig) : Prop := size (centred s.z) < 524288 - 196 ∧
  s.ct = take 48 (H (mu ++ w1Encode fun i => useHint (s.h i) (nearOf H pk s.ct s.z i)))
/-- The signature on c~ and z whose hints mark the places at which HighBits of A z - c t1 2^13 differs from w1. -/
def hintedSig (pk : PK) (ct : Bytes) (z : Vec 5 Fq) (w1 : Vec 6 (ZMod 16)) : Sig :=
  ⟨ct, z, fun i => decide (useHint false (nearOf H pk ct z i) ≠ w1 i)⟩

variable {M : Type → Type 1} [Monad M] [LawfulMonad M]

theorem shake_H (X : Tables) (y : Bytes) : (fun i : Fin 256 => X.shake256 y i) = X.H y := funext fun i => dif_pos i.isLt
theorem first_take (X : Tables) (y : Bytes) {m : ℕ} (h : m ≤ 256) : Xof.first (X.shake256 y) m = take m (X.H y) :=
  List.ext_getElem (by simp only [Xof.first, take, List.length_take, List.length_ofFn, List.length_map, List.length_range]; omega)
    fun i _ _ => by simp only [Xof.first, take, List.getElem_take, List.getElem_ofFn, List.getElem_map, List.getElem_range, ← shake_H]
theorem take_length (m : ℕ) (h : m ≤ 256) (o : Out) : (take m o).length = m := by
  rw [take, List.length_take, List.length_ofFn]; omega
theorem next_place (t : ℕ → Fin 256) (full : (ballRun t 248).2 = 256) {n : ℕ} (h : (ballRun t n).2 < 256) :
    ∃ M, 8 + n ≤ M ∧ (t M).val ≤ (ballRun t n).2 := by
  by_contra c
  push Not at c
  have still : ∀ d, ballRun t (n + d) = ballRun t n := fun d => by
    induction d with
    | zero => rfl
    | succ d ih => rw [← Nat.add_assoc, ballRun, ih, ballStep, if_neg fun p => (c _ (by omega)).not_ge p.2]
  rcases le_total n 248 with le | le
  · rw [← Nat.add_sub_cancel' le, still] at full; omega
  · rw [← Nat.add_sub_cancel' le, ballRun_still t full] at h; omega
end Fips
end Refine.MoulinMajorityFull
