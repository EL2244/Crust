import Graupel.Proof.BindSlot
import Graupel.Proof.NoiseMoveKey
import Graupel.Proof.NoiseMoveWitSpec
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsMaps
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Finset Graupel.Proof.Rows
open Graupel.RingOk (X zeta7 zeta11)

theorem levels : Levels := ⟨by decide +kernel, by decide +kernel⟩
def Power (a b : Automorphism) (m : ℕ) : Prop := a.1 ^ m % 512 = b.1 % 512 ∧ (2 ^ a.2.1) ^ m % 5 = 2 ^ b.2.1 % 5 ∧
  (3 ^ a.2.2.1) ^ m % 7 = 3 ^ b.2.2.1 % 7 ∧ (2 ^ a.2.2.2) ^ m % 11 = 2 ^ b.2.2.2 % 11
instance (a b : Automorphism) (m : ℕ) : Decidable (Power a b m) := by unfold Power; infer_instance
def Path (i : Fin 17) : Prop := let x := derived i; let n := Name.dealt x.2.1
  1 ≤ x.2.2.1 ∧ x.1.2.1 ≤ x.2.2.2 ∧ x.2.2.2 ≤ n.shape.2.1 ∧ n.sub = false ∧ (Name.made i).sub = false ∧
    (n.shape.1 = .square ∧ x.1.1 = .square ∧ x.2.2.1 = 1 ∨ ∃ a ∈ n.shape.1.move, ∃ b ∈ x.1.1.move, Power a b x.2.2.1)
instance (i : Fin 17) : Decidable (Path i) := by unfold Path; infer_instance
theorem path : ∀ i, Path i := by decide +kernel
theorem iterate_elt {μ : Auto} {a b c d : ℕ} (h5 : μ RingSk.zeta5 = RingSk.zeta5 ^ a) (hX : μ (RingSk.ofOk X) = RingSk.ofOk X ^ b)
    (h7 : μ (RingSk.ofOk zeta7) = RingSk.ofOk zeta7 ^ c) (h11 : μ (RingSk.ofOk zeta11) = RingSk.ofOk zeta11 ^ d) (v : Parts) (j : ℕ) :
    μ^[j] (RingSk.element v) = partsValue (RingSk.zeta5 ^ a ^ j) (RingSk.ofOk X ^ b ^ j) (RingSk.ofOk zeta7 ^ c ^ j) (RingSk.ofOk zeta11 ^ d ^ j) v := by
  induction j with
  | zero => simp [RingSk.element]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    refine (map_value μ.toRingHom ..).trans ?_
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_pow, h5, hX, h7, h11, ← pow_mul, ← pow_succ']
theorem of_move {k : RowKind} {a : Automorphism} (e : a ∈ k.move) : k = .moved a := by
  cases k <;> simp_all [RowKind.move]
theorem auto_power (autos : Autos) {a b : Automorphism} {m : ℕ} (oa : Odd a.1) (ob : Odd b.1) (p : Power a b m) (y : RingSk) :
    (auto a)^[m] y = auto b y := by
  obtain ⟨v, rfl⟩ := elt_surjective y
  obtain ⟨-, hX, h5, h7, h11, -⟩ := autos a oa
  rw [iterate_elt h5 hX h7 h11, (autos b ob).1, RingSk.image, pow_eq_pow_mod _ zeta5_prim.pow_eq_one, p.2.1,
    ← pow_eq_pow_mod _ zeta5_prim.pow_eq_one, pow_eq_pow_mod _ (up_prim RingOk.X_prim).pow_eq_one, p.1,
    ← pow_eq_pow_mod _ (up_prim RingOk.X_prim).pow_eq_one, pow_eq_pow_mod _ (up_prim RingOk.zeta7_prim).pow_eq_one, p.2.2.1,
    ← pow_eq_pow_mod _ (up_prim RingOk.zeta7_prim).pow_eq_one, pow_eq_pow_mod _ (up_prim RingOk.zeta11_prim).pow_eq_one, p.2.2.2,
    ← pow_eq_pow_mod _ (up_prim RingOk.zeta11_prim).pow_eq_one]
theorem path_payload (autos : Autos) (i : Fin 17) (S : RingSk) : let n := Name.dealt (derived i).2.1
    n.map^[(derived i).2.2.1 - 1] (n.payload S) = (Name.made i).payload S ∧ (1 < (derived i).2.2.1 → n.payload S = n.map S) := by
  intro n
  obtain ⟨pos, -, -, -, -, ⟨k, k', m⟩ | ⟨a, ha, b, hb, p⟩⟩ := path i
  · refine ⟨?_, fun h => absurd m h.ne'⟩
    rw [m, Name.payload, if_pos k, Name.payload, if_pos (show (Name.made i).shape.1 = _ from k')]; rfl
  · have ka : n.shape.1 = .moved a := of_move ha
    have kb : (Name.made i).shape.1 = .moved b := of_move hb
    have pay : n.payload S = n.map S := if_neg (by simp [ka])
    refine ⟨?_, fun _ => pay⟩
    rw [pay, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel pos, Name.payload, if_neg (by simp [kb]),
      Name.map, Name.map, ka, kb]
    exact auto_power autos ((shaped n).2.2.2.1 a ha).1 ((shaped (.made i)).2.2.2.1 b hb).1 p S
end Graupel.Proof.Noise.Moves
