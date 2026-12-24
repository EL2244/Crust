import MoulinCores.Proof.Circuits.Lifts

/-! # The program for a nonce gives the table -/
noncomputable section
namespace MoulinCores.Circuits
open Common Common.KeyOnly Common.Negacyclic SeedEngine SeedEngine.Proof Finset Function Classical
open scoped ENNReal
variable (T : Table 31 60)

/-- The signed magnitude. -/
def signed (s : Bit) (m : Fin 32) : ℤ := if s = 1 then -(m.val : ℤ) else m.val
theorem number_flip (c : Fin 5 → Bit) (s : Bit) : (number (fun i => c i + s) : ℤ) - 31 * s.val = if s = 1 then -(number c : ℤ) else number c := by
  revert c s; decide
theorem placeValue_true (ω : PlaceSources) :
    (placeValue ω (placeShown T ω)).valMinAbs = signed (parity (n := 16) ω.2.2) (T.pick ω.1) := by
  have e : placeValue ω (placeShown T ω) = (signed (parity (n := 16) ω.2.2) (T.pick ω.1) : ℤ) := by
    simp only [placeValue, placeShown, lifted_true, xor_val, sub_add_cancel]
    rw [weighed_bits, signed, ← T.number_chosen (a := 5) rfl, ← number_flip]; push_cast; rfl
  rw [e, ZMod.valMinAbs_spec]
  have := (T.pick ω.1).2
  refine ⟨rfl, ?_⟩
  unfold signed; split_ifs <;> constructor <;> push_cast <;> omega

/-- A sign as a bit. -/
def signEquiv : Bool ≃ Bit := ⟨fun s => if s then 1 else 0, fun b => b = 1, by decide, by decide⟩
theorem mean_place (h : T.Draws magnitudes) (G : ℤ → PlaceShown → ℝ≥0∞) :
    mean (unif PlaceSources) (fun ω => G (placeValue ω (placeShown T ω)).valMinAbs (placeShown T ω)) =
      mean entry fun x => mean placeNoise (G x) := by
  simp only [placeValue_true, entry, placeNoise, mean_bind', mean_pure']
  rw [mean_unif_prod, ← h, ← T.mean_pick (a := 5) rfl]
  refine mean_congr _ fun π _ => ?_
  rw [mean_unif_prod]
  calc _ = mean (unif Short) fun s => mean (unif (Roots 16 5)) fun ϱ => mean (unif (Fin 5 → Bit)) fun e =>
        G (signed (parity (n := 16) s) (T.pick π)) (fun i => square (ϱ i), square s, e) := by
        rw [mean_comm]
        refine mean_congr _ fun s _ => ?_
        refine (mean_roots (n := 16) fun sq b => G (signed (parity (n := 16) s) (T.pick π))
          (sq, square s, fun i => T.chosen π i + parity (n := 16) s - b i)).trans (mean_congr _ fun ϱ _ => ?_)
        exact mean_unif_equiv (Equiv.subLeft fun i => T.chosen π i + parity (n := 16) s)
          fun e => G (signed (parity (n := 16) s) (T.pick π)) (fun i => square (ϱ i), square s, e)
    _ = mean (unif Short) fun s => mean (unif Bit) fun b => mean (unif (Roots 16 5)) fun ϱ => mean (unif (Fin 5 → Bit)) fun e =>
        G (signed b (T.pick π)) (fun i => square (ϱ i), square s, e) :=
        mean_one (n := 16) fun sq b => mean (unif (Roots 16 5)) fun ϱ => mean (unif (Fin 5 → Bit)) fun e =>
          G (signed b (T.pick π)) (fun i => square (ϱ i), sq, e)
    _ = _ := by
        rw [mean_comm, ← mean_unif_congr signEquiv]
        refine mean_congr _ fun b _ => (mean_comm ..).trans ?_
        cases b <;> rfl

theorem opening_eq (s₁ : Vec 5 ℤ) (x : Vec 5 Short) (known hidden) :
    opening s₁ x known hidden = (fun i => (cross (fun i => (x i).valMinAbs) s₁ i : Short)) - ∑ U, known U - hidden := by
  refine congrArg (· - ∑ U, known U - hidden) (funext fun k => ?_)
  simp only [cross, Finset.sum_apply, Int.cast_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [show ∀ z : ℤ, (z : Short) = Int.castRingHom Short z from fun _ => rfl, map_mul']
  congr 1
  · funext i; simp [elt]
  · funext i; simp only [conj, elt]; split_ifs <;> simp

theorem nonceLaw : NonceLaw := fun T p key V n known h => ext_mean fun g => by
  simp only [nonceRun, Vault.answer, mean_map, mean_bind', mean_pure', opening_eq, unif_pi (α := PlaceSources), table]
  rw [mean_comm]
  refine Eq.trans (mean_congr _ fun r _ => mean_each_pair (mean_place T h) _ fun x y =>
    g (((fun i => (cross x key.2.1 i : Short)) - ∑ U, known U - r, { V with nonces := update V.nonces n ⟨⟨known,
      (fun i => (cross x key.2.1 i : Short)) - ∑ U, known U - r⟩, x, r⟩ }), y)) (mean_comm ..)

end MoulinCores.Circuits
