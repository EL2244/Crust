import Transfer.Arm.LinkGo
import Transfer.Claims.GoArm
/-! # The units of Go's arm64 assembly on Sail -/
noncomputable section
namespace SailArm.Code.Go
open NistP Isa Isa.Core Isa.X86 NistP.GoSmall NistP.GoSmall.Asm NistP.GoSmall.Trace Compose
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
variable (base : W) (dat : Isa.Link.Choice) (near : Placed neon (object.link dat) base)

/-! ## Statements (trusted): these two, and those of the theorems -/

/-- No feature is asked (sve = 0), or SVE2 -/
abbrev sail (sve : Nat) : Cpu := On (object.link dat) base (if sve = 0 then [] else [.sve2])
abbrev sym : Isa.Core.Sym → W := places (object.link dat) base

/-! ## Proofs -/

include near
theorem full : Loaded (envOf neon (sym base dat)) neon ∧ Carries1 (envOf neon (sym base dat)) (sail base dat 1) :=
  carries (k := all) checked near (by decide +kernel) (within_masked (by decide +kernel))
theorem bare : Loaded (envOf armv8 (sym base dat)) armv8 ∧ Carries1 (envOf armv8 (sym base dat)) (sail base dat 0) :=
  carries (k := plain) checked near (by decide +kernel) (within_masked (by decide +kernel))
theorem either {sve} (h : sve < 2) : Loaded (envOf (armFor sve) (sym base dat)) (armFor sve) ∧ Carries1 (envOf (armFor sve) (sym base dat)) (sail base dat sve) := by
  obtain rfl | rfl : sve = 0 ∨ sve = 1 := by omega
  exacts [bare base dat near, full base dat near]

theorem products384 : ∀ sve < 2, PerformsOn (sail base dat sve) (sym base dat) (armFor sve) "Lgo_products384" (Arm.abi sve) trios384 params384.p "products" := GoArm.products384 fun _ => either base dat near
theorem double384 : ∀ sve < 2, PerformsOn (sail base dat sve) (sym base dat) (armFor sve) "Lgo_double384" (Arm.abi sve) trios384 params384.p "double" := GoArm.double384 fun _ => either base dat near
theorem steps384 : ∀ sve < 2, PerformsOn (sail base dat sve) (sym base dat) (armFor sve) "Lgo_steps384" (Arm.abi sve) trios384 params384.p "steps" := GoArm.steps384 fun _ => either base dat near
theorem sum384 : PerformsOn (sail base dat 0) (sym base dat) armv8 "Lgo_sum384" Arm.bare trios384 params384.p "sum" := GoArm.sum384 fun _ => either base dat near
theorem move384 : PerformsOn (sail base dat 0) (sym base dat) armv8 "Lgo_move384" Arm.bare trios384 params384.p "move" := GoArm.move384 fun _ => either base dat near
theorem scan384 : LooksOn (sail base dat 0) (sym base dat) armv8 "Lgo_scan384" { a64 := true } trios384 params384.p := GoArm.scan384 fun _ => either base dat near
theorem products521 : ∀ sve < 2, PerformsOn (sail base dat sve) (sym base dat) (armFor sve) "Lgo_products521" (Arm.abi sve) trios521 params521.p "products" := GoArm.products521 fun _ => either base dat near
theorem double521 : ∀ sve < 2, PerformsOn (sail base dat sve) (sym base dat) (armFor sve) "Lgo_double521" (Arm.abi sve) trios521 params521.p "double" := GoArm.double521 fun _ => either base dat near
theorem steps521 : ∀ sve < 2, PerformsOn (sail base dat sve) (sym base dat) (armFor sve) "Lgo_steps521" (Arm.abi sve) trios521 params521.p "steps" := GoArm.steps521 fun _ => either base dat near
theorem sum521 : PerformsOn (sail base dat 0) (sym base dat) armv8 "Lgo_sum521" Arm.bare trios521 params521.p "sum" := GoArm.sum521 fun _ => either base dat near
theorem move521 : PerformsOn (sail base dat 0) (sym base dat) armv8 "Lgo_move521" Arm.bare trios521 params521.p "move" := GoArm.move521 fun _ => either base dat near
theorem scan521 : LooksOn (sail base dat 0) (sym base dat) armv8 "Lgo_scan521" { a64 := true } trios521 params521.p := GoArm.scan521 fun _ => either base dat near
theorem wordUnits : ∀ u ∈ wordUnits, ServesOn (sail base dat 0) (sym base dat) armv8 ("Lgo_" ++ u.toLower) params384.p u := GoArm.wordUnits fun _ => either base dat near
theorem scanThree : ∃ entry, armv8.labels.lookup "Lgo_scanthree" = some entry ∧
    ∀ groups ∈ [1, 2, 4, 8, 16, 32, 64], ∀ limbs ∈ [6, 9], MeetsOn (sail base dat 0) (sym base dat) armv8 (threeCall armv8.data.length entry groups limbs) (threeLook groups).Holds := GoArm.scanThree fun _ => either base dat near
theorem zeroRegisters : ∃ entry, armv8.labels.lookup "Lgo_zeroregistersarm" = some entry ∧ MeetsOn (sail base dat 0) (sym base dat) armv8 (zeroCallArm entry) fun _ _ => True := GoArm.zeroRegisters fun _ => either base dat near
theorem divideNEON : ∃ e, armv8.labels.lookup "Lgo_divideneon" = some e ∧ ∀ N ∈ [31, 41], ∀ b : Bool, ∃ f : List W → List W,
    Compose.ValidOn (sail base dat 0) (sym base dat) armv8 (lagCall armv8.data.length e N b) (fun x => f (x.take 49)) (fun _ => True) ∧ ∀ a, Lag.Lags N (Lag.spread a) (Lag.halves (Lag.onCall f a)) := GoArm.divideNEON fun _ => either base dat near

end SailArm.Code.Go
