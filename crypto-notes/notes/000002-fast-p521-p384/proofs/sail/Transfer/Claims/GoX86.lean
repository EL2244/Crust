import Transfer.Go
import NistP.GoSmall.Asm.Planes
import NistP.GoSmall.Asm.PlanesTurns
import NistP.GoSmall.Asm.ScanPlanes
import NistP.GoSmall.Asm.DivideOk
import NistP.GoSmall.Asm.Small
import NistP.GoSmall.Asm.Pairs
import NistP.GoSmall.Asm.PairsLoops
import NistP.GoSmall.Asm.PairsScan
import NistP.GoSmall.Asm.Divide30Ok
/-! # The units of Go's amd64 assembly on processors that follow our machine -/
namespace Compose
open NistP Isa Isa.Core Isa.X86 NistP.GoSmall NistP.GoSmall.Asm NistP.GoSmall.Trace
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GoIfma
section
variable {sym : Isa.Core.Sym → W} {E : Cpu} (all : Loaded (envOf ifma sym) ifma ∧ Carries1 (envOf ifma sym) E)
include all
theorem mul384 : PerformsOn E sym ifma "Lgo_mul384" { a64 := false, guard := true, below := 24 } (planes false) params384.p "mul" := all.2.performs (mul384_ok all.1)
theorem wide384 : PerformsOn E sym ifma "Lgo_wide384" { a64 := false, guard := true, below := 24 } (planes false) params384.p "wide" := all.2.performs (wide384_ok all.1)
theorem sum384 : PerformsOn E sym ifma "Lgo_sum384" { a64 := false } (planes false) params384.p "sum" := all.2.performs (sum384_ok all.1)
theorem move384 : PerformsOn E sym ifma "Lgo_move384" { a64 := false } (planes false) params384.p "move" := all.2.performs (move384_ok all.1)
theorem double384 : PerformsOn E sym ifma "Lgo_double384" { a64 := false, guard := true, below := 24 } (planes false) params384.p "double" := all.2.performs (Planes.double384_ok all.1)
theorem steps384 : PerformsOn E sym ifma "Lgo_steps384" { a64 := false, guard := true, below := 24 } (planes false) params384.p "steps" := all.2.performs (Planes.steps384_ok all.1)
theorem scan384 : LooksOn E sym ifma "Lgo_scan384" scanAbi (planes false) params384.p := all.2.looks (scan384_ok all.1)
theorem mul521 : PerformsOn E sym ifma "Lgo_mul521" { a64 := false, guard := true, below := 24 } (planes true) params521.p "mul" := all.2.performs (mul521_ok all.1)
theorem wide521 : PerformsOn E sym ifma "Lgo_wide521" { a64 := false, guard := true, below := 24 } (planes true) params521.p "wide" := all.2.performs (wide521_ok all.1)
theorem sum521 : PerformsOn E sym ifma "Lgo_sum521" { a64 := false } (planes true) params521.p "sum" := all.2.performs (sum521_ok all.1)
theorem move521 : PerformsOn E sym ifma "Lgo_move521" { a64 := false } (planes true) params521.p "move" := all.2.performs (move521_ok all.1)
theorem double521 : PerformsOn E sym ifma "Lgo_double521" { a64 := false, guard := true, below := 24 } (planes true) params521.p "double" := all.2.performs (Planes.double521_ok all.1)
theorem steps521 : PerformsOn E sym ifma "Lgo_steps521" { a64 := false, guard := true, below := 24 } (planes true) params521.p "steps" := all.2.performs (Planes.steps521_ok all.1)
theorem scan521 : LooksOn E sym ifma "Lgo_scan521" scanAbi (planes true) params521.p := all.2.looks (scan521_ok all.1)
theorem divide : ∃ e, ifma.labels.lookup "Lgo_divide" = some e ∧ ∀ N ∈ [22, 29], ∀ b : Bool, ∃ φ : List W → List W,
    (∀ m < 64, ValidOn E sym ifma (divideCall ifma.data.length e (0x1f80 + m) N b) (fun x => φ (x.take 105)) fun _ => True) ∧ ∀ x, Divide.Divides N x (φ x) :=
  (divide_ok all.1).imp fun _ h => ⟨h.1, fun N m b => (h.2 N m b).imp fun _ h => ⟨fun m hm => all.2.valid (h.1 m hm), h.2⟩⟩
theorem update : ∃ e, ifma.labels.lookup "Lgo_update" = some e ∧ ∀ N ∈ ([0, 2 ^ 47] : List ℕ), ∃ φ : List W → List W,
    (∀ m < 64, ValidOn E sym ifma (updateCall ifma.data.length e (0x1f80 + m) N) (fun x => φ (x.take 105)) fun _ => True) ∧ ∀ x, Divide.Updates N x (φ x) :=
  (update_ok all.1).imp fun _ h => ⟨h.1, fun N m => (h.2 N m).imp fun _ h => ⟨fun m hm => all.2.valid (h.1 m hm), h.2⟩⟩
end

/-- The two units that cores without AVX-512 run too, and these without their instructions of AVX-512 -/
def first (wide : Bool) : Program := { ifma with code := (ifma.code.take (number% entryOf ifma "Lgo_product521x4_local")).map fun x => if wide || x.ops.all (fun | .k _ => false | .v n _ => n < 16 | _ => true) then x else { mn := .s .ud } }
theorem runs : (ifma.labels.lookup "Lgo_drain").any (fun e => (under (first false) (drainCall ifma.data.length e) (value% (stepsOf ifma (drainCall ifma.data.length (entryOf ifma "Lgo_drain"))))).isSome) = true ∧
    (ifma.labels.lookup "Lgo_zeroregisters").any (fun e => allWith (fun l k => (under (first (l == 2)) (zeroCall ifma.data.length e l) k).isSome) [0, 1, 2]
      (value% ([0, 1, 2].map fun l => stepsOf ifma (zeroCall ifma.data.length (entryOf ifma "Lgo_zeroregisters") l)))) = true := ⟨by kernel_decide, by kernel_decide⟩
variable {sym : Isa.Core.Sym → W}
theorem plain {E : Cpu} {b c k} (a : Loaded (envOf (first b) sym) (first b) ∧ Carries1 (envOf (first b) sym) E) (h : (under (first b) c k).isSome = true) : MeetsOn E sym ifma c fun _ _ => True :=
  let ⟨f, hf⟩ := Option.isSome_iff_exists.1 h; ⟨_, (a.2.valid (under_sound a.1 hf (total f))).data, fun _ => trivial⟩
theorem drain {E : Cpu} (a : Loaded (envOf (first false) sym) (first false) ∧ Carries1 (envOf (first false) sym) E) :
    ∃ entry, ifma.labels.lookup "Lgo_drain" = some entry ∧ MeetsOn E sym ifma (drainCall ifma.data.length entry) fun _ _ => True :=
  let ⟨e, he, h⟩ := (Option.any_eq_true _ _).1 runs.1; ⟨e, he, plain a h⟩
theorem zeroRegisters {E : Bool → Cpu} (a : ∀ b, Loaded (envOf (first b) sym) (first b) ∧ Carries1 (envOf (first b) sym) (E b)) :
    ∃ entry, ifma.labels.lookup "Lgo_zeroregisters" = some entry ∧ ∀ level ∈ [0, 1, 2], MeetsOn (E (level == 2)) sym ifma (zeroCall ifma.data.length entry level) fun _ _ => True :=
  let ⟨e, he, h⟩ := (Option.any_eq_true _ _).1 runs.2; ⟨e, he, fun l m => let ⟨_, h⟩ := allWith_spec h l m; plain (a _) h⟩
end GoIfma

namespace GoAvx
variable {sym : Isa.Core.Sym → W} {E : Cpu} (all : Loaded (envOf avx2 sym) avx2 ∧ Carries1 (envOf avx2 sym) E)
include all
theorem mulPairs384 : PerformsOn E sym avx2 "Lgo_mulpairs384" { a64 := false, guard := true, below := 24 } (pairs false) params384.p "mul" := all.2.performs (mulPairs384_ok all.1)
theorem sumPairs384 : PerformsOn E sym avx2 "Lgo_sumpairs384" { a64 := false } (pairs false) params384.p "sum" := all.2.performs (sumPairs384_ok all.1)
theorem movePairs384 : PerformsOn E sym avx2 "Lgo_movepairs384" { a64 := false } (pairs false) params384.p "move" := all.2.performs (movePairs384_ok all.1)
theorem doublePairs384 : PerformsOn E sym avx2 "Lgo_doublepairs384" { a64 := false, guard := true, below := 24 } (pairs false) params384.p "double" := all.2.performs (doublePairs384_ok all.1)
theorem stepPairs384 : PerformsOn E sym avx2 "Lgo_steppairs384" { a64 := false, guard := true, below := 24 } (pairs false) params384.p "step" := all.2.performs (stepPairs384_ok all.1)
theorem scanPairs384 : LooksOn E sym avx2 "Lgo_scanpairs384" { a64 := false } (pairs false) params384.p := all.2.looks (scanPairs384_ok all.1)
theorem mulPairs521 : PerformsOn E sym avx2 "Lgo_mulpairs521" { a64 := false, guard := true, below := 24 } (pairs true) params521.p "mul" := all.2.performs (mulPairs521_ok all.1)
theorem sumPairs521 : PerformsOn E sym avx2 "Lgo_sumpairs521" { a64 := false } (pairs true) params521.p "sum" := all.2.performs (sumPairs521_ok all.1)
theorem movePairs521 : PerformsOn E sym avx2 "Lgo_movepairs521" { a64 := false } (pairs true) params521.p "move" := all.2.performs (movePairs521_ok all.1)
theorem doublePairs521 : PerformsOn E sym avx2 "Lgo_doublepairs521" { a64 := false, guard := true, below := 24 } (pairs true) params521.p "double" := all.2.performs (doublePairs521_ok all.1)
theorem stepPairs521 : PerformsOn E sym avx2 "Lgo_steppairs521" { a64 := false, guard := true, below := 24 } (pairs true) params521.p "step" := all.2.performs (stepPairs521_ok all.1)
theorem scanPairs521 : LooksOn E sym avx2 "Lgo_scanpairs521" { a64 := false } (pairs true) params521.p := all.2.looks (scanPairs521_ok all.1)
theorem divide30 : ∃ e, avx2.labels.lookup "Lgo_divide30" = some e ∧ ∀ N ∈ [43, 58], ∀ b : Bool, ∃ φ : List W → List W,
    (∀ m < 64, ValidOn E sym avx2 (divide30Call avx2.data.length e (0x1f80 + m) N b) (fun x => φ (x.take 168)) fun _ => True) ∧ ∀ x, Divide30.Divides N x (φ x) :=
  (divide30_ok all.1).imp fun _ h => ⟨h.1, fun N m b => (h.2 N m b).imp fun _ h => ⟨fun m hm => all.2.valid (h.1 m hm), h.2⟩⟩
theorem update30 : ∃ e, avx2.labels.lookup "Lgo_update30" = some e ∧ ∀ N ∈ ([0, 2 ^ 29] : List ℕ), ∃ φ : List W → List W,
    (∀ m < 64, ValidOn E sym avx2 (update30Call avx2.data.length e (0x1f80 + m) N) (fun x => φ (x.take 168)) fun _ => True) ∧ ∀ x, Divide30.Updates N x (φ x) :=
  (update30_ok all.1).imp fun _ h => ⟨h.1, fun N m => (h.2 N m).imp fun _ h => ⟨fun m hm => all.2.valid (h.1 m hm), h.2⟩⟩
end GoAvx

end Compose
