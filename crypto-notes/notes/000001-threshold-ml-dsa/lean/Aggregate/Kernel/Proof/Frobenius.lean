import Aggregate.Circuit.Statement.Fidelity.Parameters
import Aggregate.Kernel.Proof.FrobeniusDefs
import Aggregate.Kernel.Proof.Product

set_option Elab.async false

namespace Aggregate.Iop.Fidelity.Kernel

theorem uEnt_zero : ∀ z < 64, uEnt 0 z = (2 ^ z : ℕ).toUInt64.toNat := by decide +kernel

theorem uEnt_step : ∀ n < 63, ∀ z < 64,
    uEnt (63 - n) z = red (cl (uEnt ((64 - n) % 64) z) (uEnt ((64 - n) % 64) z)) := by decide +kernel

theorem uEnt_eq (z : ℕ) (hz : z < 64) : ∀ n < 64, uEnt ((64 - n) % 64) z =
    (Nat.repeat (fun x => kmul x x) n (2 ^ z : ℕ).toUInt64).toNat
  | 0, _ => uEnt_zero z hz
  | n + 1, h => by
    rw [show (64 - (n + 1)) % 64 = 63 - n by omega, uEnt_step n (by omega) z hz, uEnt_eq z hz n (by omega),
      words_mul]
    rfl

theorem funfrob_eq (i : ℕ) : funfrob i = Pins.unfrob i := by
  refine List.map_congr_left fun z hz => ?_
  have hz := List.mem_range.1 hz
  rw [← uEnt_eq z hz _ (Nat.mod_lt _ (by norm_num))]
  by_cases h : i < 64
  · rw [show (64 - (64 - i) % 64) % 64 = i by omega]
  · have l : uTab.length = 64 := by decide +kernel
    rw [show (64 - (64 - i) % 64) % 64 = 0 by omega, uEnt, List.getD_eq_default _ _ (by omega)]
    rfl

theorem funfrob_fun : funfrob = Pins.unfrob := funext funfrob_eq

theorem fcantor_step : ∀ n < 63, fcantor.getD (62 - n) 0 =
    red (cl (fcantor.getD (63 - n) 0) (fcantor.getD (63 - n) 0)) ^^^ fcantor.getD (63 - n) 0 := by
  decide +kernel

theorem fcantor_at : ∀ n < 64, fcantor.getD (63 - n) 0 =
    (Nat.repeat (fun z => kmul z z ^^^ z) n (0x9dc338f8399031b4 : UInt64)).toNat
  | 0, _ => by decide +kernel
  | n + 1, h => by
    rw [show 63 - (n + 1) = 62 - n by omega, fcantor_step n (by omega), fcantor_at n (by omega), words_mul,
      ← UInt64.toNat_xor]
    rfl

theorem fcantor_eq : fcantor = Paths.cantor := by
  rw [show fcantor = (List.range 64).map (fcantor.getD · 0) by decide +kernel]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  rw [← fcantor_at _ (by omega), show 63 - (63 - i) = i by omega]

end Aggregate.Iop.Fidelity.Kernel
