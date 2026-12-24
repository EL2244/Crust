import Transfer.Go
import NistP.GoSmall.Asm.TriosLoops
import NistP.GoSmall.Asm.TriosRuns
import NistP.GoSmall.Asm.TriosScan
import NistP.GoSmall.Asm.SixesMain
import NistP.GoSmall.Asm.LagOk
import NistP.GoSmall.Asm.Neon
/-! # The units of Go's arm64 assembly on processors that follow our machine -/
namespace Compose.GoArm
open NistP Isa Isa.Core Isa.X86 NistP.GoSmall NistP.GoSmall.Asm NistP.GoSmall.Trace
variable {sym : Isa.Core.Sym → W} {E : Nat → Cpu} (all : ∀ sve < 2, Loaded (envOf (armFor sve) sym) (armFor sve) ∧ Carries1 (envOf (armFor sve) sym) (E sve))
include all

theorem bare : Loaded (envOf armv8 sym) armv8 ∧ Carries1 (envOf armv8 sym) (E 0) := all 0 (by decide)
theorem products384 : ∀ sve < 2, PerformsOn (E sve) sym (armFor sve) "Lgo_products384" (Arm.abi sve) trios384 params384.p "products" := fun sve h => (all sve h).2.performs (Arm.products384_ok sve h (all sve h).1)
theorem double384 : ∀ sve < 2, PerformsOn (E sve) sym (armFor sve) "Lgo_double384" (Arm.abi sve) trios384 params384.p "double" := fun sve h => (all sve h).2.performs (Arm.double384_ok sve h (all sve h).1)
theorem steps384 : ∀ sve < 2, PerformsOn (E sve) sym (armFor sve) "Lgo_steps384" (Arm.abi sve) trios384 params384.p "steps" := fun sve h => (all sve h).2.performs (Arm.steps384_ok sve h (all sve h).1)
theorem sum384 : PerformsOn (E 0) sym armv8 "Lgo_sum384" Arm.bare trios384 params384.p "sum" := (bare all).2.performs (Arm.sum384_ok (bare all).1)
theorem move384 : PerformsOn (E 0) sym armv8 "Lgo_move384" Arm.bare trios384 params384.p "move" := (bare all).2.performs (Arm.move384_ok (bare all).1)
theorem scan384 : LooksOn (E 0) sym armv8 "Lgo_scan384" { a64 := true } trios384 params384.p := (bare all).2.looks (Arm.scan384_ok (bare all).1)
theorem products521 : ∀ sve < 2, PerformsOn (E sve) sym (armFor sve) "Lgo_products521" (Arm.abi sve) trios521 params521.p "products" := fun sve h => (all sve h).2.performs (Arm.products521_ok sve h (all sve h).1)
theorem double521 : ∀ sve < 2, PerformsOn (E sve) sym (armFor sve) "Lgo_double521" (Arm.abi sve) trios521 params521.p "double" := fun sve h => (all sve h).2.performs (Arm.double521_ok sve h (all sve h).1)
theorem steps521 : ∀ sve < 2, PerformsOn (E sve) sym (armFor sve) "Lgo_steps521" (Arm.abi sve) trios521 params521.p "steps" := fun sve h => (all sve h).2.performs (Arm.steps521_ok sve h (all sve h).1)
theorem sum521 : PerformsOn (E 0) sym armv8 "Lgo_sum521" Arm.bare trios521 params521.p "sum" := (bare all).2.performs (Arm.sum521_ok (bare all).1)
theorem move521 : PerformsOn (E 0) sym armv8 "Lgo_move521" Arm.bare trios521 params521.p "move" := (bare all).2.performs (Arm.move521_ok (bare all).1)
theorem scan521 : LooksOn (E 0) sym armv8 "Lgo_scan521" { a64 := true } trios521 params521.p := (bare all).2.looks (Arm.scan521_ok (bare all).1)
theorem wordUnits : ∀ u ∈ wordUnits, ServesOn (E 0) sym armv8 ("Lgo_" ++ u.toLower) params384.p u := fun u h => (bare all).2.serves (Arm.wordUnits_ok (bare all).1 u h)
theorem scanThree : ∃ entry, armv8.labels.lookup "Lgo_scanthree" = some entry ∧
    ∀ groups ∈ [1, 2, 4, 8, 16, 32, 64], ∀ limbs ∈ [6, 9], MeetsOn (E 0) sym armv8 (threeCall armv8.data.length entry groups limbs) (threeLook groups).Holds :=
  (scanThree_ok (bare all).1).imp fun _ h => ⟨h.1, fun a b c d => (bare all).2.meets (h.2 a b c d)⟩
theorem zeroRegisters : ∃ entry, armv8.labels.lookup "Lgo_zeroregistersarm" = some entry ∧ MeetsOn (E 0) sym armv8 (zeroCallArm entry) fun _ _ => True :=
  (zeroRegistersArm_ok (bare all).1).imp fun _ h => ⟨h.1, (bare all).2.meets h.2⟩
theorem divideNEON : ∃ e, armv8.labels.lookup "Lgo_divideneon" = some e ∧ ∀ N ∈ [31, 41], ∀ b : Bool, ∃ f : List W → List W,
    ValidOn (E 0) sym armv8 (lagCall armv8.data.length e N b) (fun x => f (x.take 49)) (fun _ => True) ∧ ∀ a, Lag.Lags N (Lag.spread a) (Lag.halves (Lag.onCall f a)) :=
  (divideNEON_ok (bare all).1).imp fun _ h => ⟨h.1, fun N m b => (h.2 N m b).imp fun _ h => ⟨(bare all).2.valid h.1, h.2⟩⟩

end Compose.GoArm
