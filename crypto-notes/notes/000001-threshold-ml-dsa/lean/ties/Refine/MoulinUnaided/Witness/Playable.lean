import Refine.MoulinUnaided.Statement.Game
import Fips204.Proof.Ntt
/-! # A set-up for the game on the code exists -/
noncomputable section
namespace Refine.MoulinUnaided.Witness
open Aeneas Aeneas.Std Result Common _root_.Moulin _root_.MoulinUnaided moulin_unaided moulin_mpc Classical

/-- Calls that give zeros, and no ML-KEM. -/
@[reducible] def base : Ext :=
  { hash := 0, g := 0, prf := 0, shake256 := 0, shake128 := 0, ext_kem_public := fun _ => fail .panic,
    ext_encapsulate := fun _ _ => fail .panic, ext_decapsulate := fun _ _ => fail .panic }
@[reducible] def hashing (H : Bytes → Out) : Ext := { base with shake256 := fun y i => H y (.ofNat 256 i) }
/-- G reads the number of the weight vector from the end of its input. -/
@[reducible] def weighing (g : Weights) : Ext :=
  { base with g := fun _ y i => g (.ofNat 21 (y.reverse.getD 1 0).val) (.ofNat _ i) }
def entry (A : Mat) (r : Fin 6) (s : Fin 5) : Fips204.Rq := Fips204.ntt (Vector.ofFn (A r s))
/-- SHAKE128 writes each value of the transformed entry in three bytes. -/
def written (A : Mat) (y : Bytes) (i : ℕ) : Fin 256 :=
  .ofNat 256 (((entry A (.ofNat 6 (y.getD 33 0).val) (.ofNat 5 (y.getD 32 0).val))[Fin.ofNat 256 (i / 3)]).val / 256 ^ (i % 3))
@[reducible] def expanding (A : Mat) : Ext := { base with shake128 := written A }

theorem weighs (sid : Bytes) (sd : LateSeed) (g : Weights) : Wire.weightsOf (@Wire.calls (weighing g)) sid sd = g := by
  funext l k
  have e : (Wire.encode [sid, Wire.packMod (List.ofFn sd), Wire.le 2 l]).reverse.getD 1 0 = .ofNat 256 l := by
    have two : ∀ l : Fin 21, Wire.le 2 l = [.ofNat 256 l, 0] := by decide +kernel
    rw [two]; simp [Wire.encode]
  show g (.ofNat 21 ((Wire.encode [sid, Wire.packMod (List.ofFn sd), Wire.le 2 l]).reverse.getD 1 0).val) (.ofNat _ k) = _
  rw [e]
  congr 1
  · exact Fin.ext (by have := l.isLt; simp; omega)
  · exact Fin.ext (Nat.mod_eq_of_lt k.isLt)
theorem three (x : Fq) : Fips204.coeffFromThreeBytes (.ofNat 256 (x.val / 256 ^ 0)) (.ofNat 256 (x.val / 256 ^ 1))
    (.ofNat 256 (x.val / 256 ^ 2)) = some x := by
  have h : x.val < 8380417 := x.val_lt
  have e : 2 ^ 16 * (x.val / 256 ^ 2 % 256) + 2 ^ 8 * (x.val / 256 ^ 1 % 256) + x.val / 256 ^ 0 % 256 = x.val := by omega
  simp only [Fips204.coeffFromThreeBytes, Fin.val_ofNat]
  rw [if_neg (show ¬ x.val / 256 ^ 2 % 256 > 127 by omega), e, if_pos (show x.val < Fips204.q from h), ZMod.natCast_zmod_val]
theorem rejection (X : Fips204.Xof) (b : Fips204.Bound) (hb : b.ntt = 256) (y : Bytes) (v : Fips204.Rq)
    (h : ∀ i, X.G y i = .ofNat 256 (v[Fin.ofNat 256 (i / 3)].val / 256 ^ (i % 3))) : Fips204.rejNTTPoly X b y = some v := by
  have each (t : ℕ) : Fips204.coeffFromThreeBytes (X.G y (3 * t)) (X.G y (3 * t + 1)) (X.G y (3 * t + 2)) = some v[Fin.ofNat 256 t] := by
    simp only [h, show 3 * t / 3 = t by omega, show (3 * t + 1) / 3 = t by omega, show (3 * t + 2) / 3 = t by omega,
      show 3 * t % 3 = 0 by omega, show (3 * t + 1) % 3 = 1 by omega, show (3 * t + 2) % 3 = 2 by omega]
    exact three _
  rw [Fips204.rejNTTPoly, funext each, List.filterMap_eq_map', Fips204.first256,
    if_pos (by rw [List.length_map, List.length_range, hb])]
  refine congrArg some (Vector.ext fun j hj => ?_)
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range, hb]; exact hj), List.getElem_map,
    List.getElem_range]
  exact congrArg (fun i : Fin 256 => v[i]) (Fin.ext (Nat.mod_eq_of_lt hj) : Fin.ofNat 256 j = ⟨j, hj⟩)
theorem every_some {n α} [Inhabited α] (f : Fin n → α) : Fips204.every (fun i => some (f i)) = some (Vector.ofFn f) := by
  simp [Fips204.every, Vector.map_ofFn, Function.comp_def]
theorem expands (rho : Rho) (A : Mat) : @Expands (expanding A) rho A := by
  have one (X : Fips204.Xof) (hX : X.G = written A) (b : Fips204.Bound) (hb : b.ntt = 256) (r : Fin 6) (s : Fin 5) :
      Fips204.rejNTTPoly X b (List.ofFn rho ++ Fips204.integerToBytes s 1 ++ Fips204.integerToBytes r 1) = some (entry A r s) := by
    have a : (List.ofFn rho ++ Fips204.integerToBytes s 1 ++ Fips204.integerToBytes r 1).getD 32 0 = .ofNat 256 s := by
      simp [Fips204.integerToBytes, List.getD_eq_getElem?_getD, List.getElem?_append, -List.ofFn_succ]
    have b' : (List.ofFn rho ++ Fips204.integerToBytes s 1 ++ Fips204.integerToBytes r 1).getD 33 0 = .ofNat 256 r := by
      simp [Fips204.integerToBytes, List.getD_eq_getElem?_getD, List.getElem?_append, -List.ofFn_succ]
    have es : Fin.ofNat 5 (Fin.ofNat 256 s.val).val = s := Fin.ext (by have := s.isLt; simp; omega)
    have er : Fin.ofNat 6 (Fin.ofNat 256 r.val).val = r := Fin.ext (by have := r.isLt; simp; omega)
    exact rejection X b hb _ _ fun i => by rw [hX, written, a, b', es, er]
  refine ⟨⟨0, 0, 256, 0⟩, by norm_num, Vector.ofFn fun r : Fin 6 => Vector.ofFn fun s : Fin 5 => entry A r s, ?_, ?_⟩
  · exact (congrArg Fips204.every (funext fun r : Fin 6 =>
      (congrArg Fips204.every (funext fun s : Fin 5 => one _ rfl _ rfl r s)).trans (every_some _))).trans (every_some _)
  · funext r s k
    show (Fips204.intt (Vector.ofFn fun r : Fin 6 => Vector.ofFn fun s : Fin 5 => entry A r s)[r][s])[k] = _
    rw [Fin.getElem_fin, Fin.getElem_fin, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_ofFn, entry, Fips204.intt_ntt,
      Vector.getElem_ofFn]
theorem playable : Playable := fun b =>
  ⟨⟨b, 0, hashing, fun H y i => by show _ = H y (.ofNat 256 i); rw [Fin.ofNat_val_eq_self], fun _ _ => weighing, fun _ sd g => weighs _ sd g,
    fun _ => expanding, expands, fun R => epsilon R, fun _ h => epsilon_spec h⟩, rfl⟩
end Refine.MoulinUnaided.Witness
