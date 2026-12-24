import LargeTables.Proof.Join.Values.Defs
import Common.Tools.Product

/-! # The ideal law of kits, as the image of a uniform draw -/
noncomputable section
namespace LargeTables.Run.Over.Kits
open Common Common.Subgaussian Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p}

theorem cast_bijective {N : ℕ} [NeZero N] (h : N = 2) : Bijective fun x : ZMod N => (x.val : Bit) := by
  subst h
  have : (fun x : ZMod 2 => (x.val : Bit)) = id := funext fun x => ZMod.natCast_zmod_val x
  rw [this]; exact bijective_id
variable (F) in
/-- A value of the ring of bits as a bit. -/
def bitEquiv : F.bits.A ≃ Bit := Equiv.ofBijective _ (cast_bijective F.downL.size.2.2)
theorem bitEquiv_apply (x : F.bits.A) : bitEquiv F x = (x.val : Bit) := rfl
/-- Bits as a number. -/
def numberEquiv (n : ℕ) : (Fin n → Bit) ≃ Fin (2 ^ n) := finFunctionFinEquiv
theorem numberEquiv_val {n : ℕ} (b : Fin n → Bit) : (numberEquiv n b).val = number b := by
  refine (finFunctionFinEquiv_apply (m := 2) b).trans (sum_congr rfl fun i _ => ?_)
  exact Nat.mul_comm _ _
theorem unif_pi {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] [i : Fintype (ι → β)] :
    unif (ι → β) = Subgaussian.pi fun _ : ι => unif β := PMF.ext fun y => by
  obtain rfl := Subsingleton.elim i Pi.instFintype
  simp only [pi_apply, unif_apply, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]

variable (F) in
/-- The bits of o, of U and of the coin, and the cover. -/
abbrev One := (Fin 64 → F.bits.A) × (Fin 20 → F.bits.A) × (Fin F.kit.drawn → F.bits.A) × LinearMap.ker F.long.tr
def decode (r : One F) : Kit × LinearMap.ker F.long.tr :=
  (⟨(number fun b => ((r.1 b).val : Bit) : ℕ), ⟨number fun b => ((r.2.1 b).val : Bit), number_lt _⟩, F.kit.coin fun b => ((r.2.2.1 b).val : Bit)⟩, r.2.2.2)

theorem mean_bits {n : ℕ} (φ : (Fin n → Bit) → ENNReal) :
    mean (unif (Fin n → F.bits.A)) (fun r => φ fun b => ((r b).val : Bit)) = mean (unif (Fin n → Bit)) φ :=
  (mean_unif_congr (Equiv.arrowCongr (Equiv.refl _) (bitEquiv F)) φ).symm ▸ rfl
theorem mean_fin {n : ℕ} (φ : Fin (2 ^ n) → ENNReal) :
    mean (unif (Fin n → F.bits.A)) (fun r => φ ⟨number fun b => ((r b).val : Bit), number_lt _⟩) = mean (unif (Fin (2 ^ n))) φ := by
  rw [mean_bits (F := F) fun b => φ ⟨number b, number_lt _⟩, ← mean_unif_congr (numberEquiv n) φ]
  exact mean_congr _ fun b _ => congrArg φ (Fin.ext (numberEquiv_val b).symm)
def longEquiv : Fin (2 ^ 64) ≃ Long where
  toFun x := (x.val : ℕ)
  invFun y := ⟨y.val, ZMod.val_lt y⟩
  left_inv x := Fin.ext (ZMod.val_cast_of_lt x.2)
  right_inv y := ZMod.natCast_zmod_val y
theorem mean_long (φ : Long → ENNReal) :
    mean (unif (Fin 64 → F.bits.A)) (fun r => φ (number fun b => ((r b).val : Bit) : ℕ)) = mean (unif Long) φ := by
  rw [mean_fin (F := F) fun x : Fin (2 ^ 64) => φ (x.val : ℕ), ← mean_unif_congr longEquiv φ]
  rfl
theorem one_law (ok : F.kit.Ok) : (unif (One F)).map decode = (do pure (← Kit.law, ← unif (LinearMap.ker F.long.tr)) : PMF _) := by
  refine ext_mean fun φ => ?_
  simp only [mean_map, mean_unif_prod, decode, Kit.law, mean_bind', mean_pure', ← ok.coin]
  rw [← mean_long (F := F)]
  refine mean_congr _ fun o _ => ?_
  rw [← mean_fin (F := F)]
  refine mean_congr _ fun u _ => ?_
  rw [← mean_bits (F := F)]
theorem items_law (ok : F.kit.Ok) (φ : (F.Index → Kit × LinearMap.ker F.long.tr) → ENNReal) :
    mean (itemsLaw F) (fun d => φ fun a => (d a).2) = mean (unif (F.Index → One F)) fun r => φ fun a => decode (r a) := by
  have e : (itemsLaw F).map (fun d a => (d a).2) = (unif (F.Index → One F)).map fun r a => decode (r a) := by
    rw [itemsLaw, ← pi_eq_each, unif_pi (ι := F.Index) (β := One F), ← pi_map _ fun _ (x : _ × Kit × LinearMap.ker F.long.tr) => x.2, ← pi_map _ fun _ => decode, one_law ok]
    refine congrArg Subgaussian.pi (funext fun _ => ext_mean fun ψ => ?_)
    simp only [mean_map, mean_bind', mean_pure', mean_const]
  have := congrArg (mean · φ) e
  simpa only [mean_map] using this

end LargeTables.Run.Over.Kits
