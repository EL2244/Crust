import Transfer.X86.LinkGoIfma
import Transfer.X86.LinkGoAvx
import Transfer.X86.Ends
import Transfer.Claims.GoX86
/-! # The units of Go's amd64 assembly on Sail -/
noncomputable section
namespace SailX86
open NistP Isa Isa.Core Isa.X86 NistP.GoSmall NistP.GoSmall.Asm NistP.GoSmall.Trace Compose
open Isa.Link (Choice Resolved)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GoIfma
variable (base : W) (dat : Choice) (near : Resolved ifma (object.link dat) masked base)
/-! Statements (trusted): these two, and those of the theorems -/
abbrev sail (fs : List Need := [.avx512, .ifma, .vbmi2, .bmi]) : Cpu := On (object.link dat) base fs
abbrev sym : Sym → W := places (object.link dat) base

theorem marked (h : Resolved ifma (object.link dat) masked base) : Marked ifma (object.link dat) := checked.marked h
def all : Nat := number% kept ifma ifma
theorem has : within all [.avx512, .ifma, .vbmi2, .bmi] masks = true := by decide +kernel
theorem whole : subOk all.testBit ifma ifma = true := by decide +kernel
include near
theorem full : Loaded (envOf ifma (sym base dat)) ifma ∧ Carries1 (envOf ifma (sym base dat)) (sail base dat) := carries checked near whole has

theorem mul384 : PerformsOn (sail base dat) (sym base dat) ifma "Lgo_mul384" { a64 := false, guard := true, below := 24 } (planes false) params384.p "mul" := Compose.GoIfma.mul384 (full base dat near)
theorem wide384 : PerformsOn (sail base dat) (sym base dat) ifma "Lgo_wide384" { a64 := false, guard := true, below := 24 } (planes false) params384.p "wide" := Compose.GoIfma.wide384 (full base dat near)
theorem sum384 : PerformsOn (sail base dat) (sym base dat) ifma "Lgo_sum384" { a64 := false } (planes false) params384.p "sum" := Compose.GoIfma.sum384 (full base dat near)
theorem move384 : PerformsOn (sail base dat) (sym base dat) ifma "Lgo_move384" { a64 := false } (planes false) params384.p "move" := Compose.GoIfma.move384 (full base dat near)
theorem double384 : PerformsOn (sail base dat) (sym base dat) ifma "Lgo_double384" { a64 := false, guard := true, below := 24 } (planes false) params384.p "double" := Compose.GoIfma.double384 (full base dat near)
theorem steps384 : PerformsOn (sail base dat) (sym base dat) ifma "Lgo_steps384" { a64 := false, guard := true, below := 24 } (planes false) params384.p "steps" := Compose.GoIfma.steps384 (full base dat near)
theorem scan384 : LooksOn (sail base dat) (sym base dat) ifma "Lgo_scan384" scanAbi (planes false) params384.p := Compose.GoIfma.scan384 (full base dat near)
theorem mul521 : PerformsOn (sail base dat) (sym base dat) ifma "Lgo_mul521" { a64 := false, guard := true, below := 24 } (planes true) params521.p "mul" := Compose.GoIfma.mul521 (full base dat near)
theorem wide521 : PerformsOn (sail base dat) (sym base dat) ifma "Lgo_wide521" { a64 := false, guard := true, below := 24 } (planes true) params521.p "wide" := Compose.GoIfma.wide521 (full base dat near)
theorem sum521 : PerformsOn (sail base dat) (sym base dat) ifma "Lgo_sum521" { a64 := false } (planes true) params521.p "sum" := Compose.GoIfma.sum521 (full base dat near)
theorem move521 : PerformsOn (sail base dat) (sym base dat) ifma "Lgo_move521" { a64 := false } (planes true) params521.p "move" := Compose.GoIfma.move521 (full base dat near)
theorem double521 : PerformsOn (sail base dat) (sym base dat) ifma "Lgo_double521" { a64 := false, guard := true, below := 24 } (planes true) params521.p "double" := Compose.GoIfma.double521 (full base dat near)
theorem steps521 : PerformsOn (sail base dat) (sym base dat) ifma "Lgo_steps521" { a64 := false, guard := true, below := 24 } (planes true) params521.p "steps" := Compose.GoIfma.steps521 (full base dat near)
theorem scan521 : LooksOn (sail base dat) (sym base dat) ifma "Lgo_scan521" scanAbi (planes true) params521.p := Compose.GoIfma.scan521 (full base dat near)
theorem divide : ∃ e, ifma.labels.lookup "Lgo_divide" = some e ∧ ∀ N ∈ [22, 29], ∀ b : Bool, ∃ φ : List W → List W,
    (∀ m < 64, Compose.ValidOn (sail base dat) (sym base dat) ifma (divideCall ifma.data.length e (0x1f80 + m) N b) (fun x => φ (x.take 105)) fun _ => True) ∧ ∀ x, Divide.Divides N x (φ x) := Compose.GoIfma.divide (full base dat near)
theorem update : ∃ e, ifma.labels.lookup "Lgo_update" = some e ∧ ∀ N ∈ ([0, 2 ^ 47] : List ℕ), ∃ φ : List W → List W,
    (∀ m < 64, Compose.ValidOn (sail base dat) (sym base dat) ifma (updateCall ifma.data.length e (0x1f80 + m) N) (fun x => φ (x.take 105)) fun _ => True) ∧ ∀ x, Divide.Updates N x (φ x) := Compose.GoIfma.update (full base dat near)

omit near
open Compose.GoIfma (first)
def needed (wide : Bool) : List Need := if wide then [.avx512] else []
theorem has' : ∀ b, within (kept (first b) ifma) (needed b) masks = true := by decide +kernel
theorem part : ∀ b, subOk (kept (first b) ifma).testBit (first b) ifma = true := by decide +kernel
include near
theorem drain : ∃ entry, ifma.labels.lookup "Lgo_drain" = some entry ∧ MeetsOn (sail base dat []) (sym base dat) ifma (drainCall ifma.data.length entry) fun _ _ => True :=
  Compose.GoIfma.drain (carries checked near (part false) (has' false))
theorem zeroRegisters : ∃ entry, ifma.labels.lookup "Lgo_zeroregisters" = some entry ∧
    ∀ level ∈ [0, 1, 2], MeetsOn (sail base dat (if level == 2 then [.avx512] else [])) (sym base dat) ifma (zeroCall ifma.data.length entry level) fun _ _ => True :=
  Compose.GoIfma.zeroRegisters (E := fun b => sail base dat (needed b)) fun b => carries checked near (part b) (has' b)
end GoIfma

namespace GoAvx
variable (base : W) (dat : Choice) (near : Resolved avx2 (object.link dat) masked base)
/-! Statements (trusted): these two, and those of the theorems -/
abbrev sail (fs : List Need := [.bmi]) : Cpu := On (object.link dat) base fs
abbrev sym : Sym → W := places (object.link dat) base

theorem marked (h : Resolved avx2 (object.link dat) masked base) : Marked avx2 (object.link dat) := checked.marked h
def all : Nat := number% kept avx2 avx2
theorem has : within all [.bmi] masks = true := by decide +kernel
theorem whole : subOk all.testBit avx2 avx2 = true := by decide +kernel
include near
theorem full : Loaded (envOf avx2 (sym base dat)) avx2 ∧ Carries1 (envOf avx2 (sym base dat)) (sail base dat) := carries checked near whole has

theorem mulPairs384 : PerformsOn (sail base dat) (sym base dat) avx2 "Lgo_mulpairs384" { a64 := false, guard := true, below := 24 } (pairs false) params384.p "mul" := Compose.GoAvx.mulPairs384 (full base dat near)
theorem sumPairs384 : PerformsOn (sail base dat) (sym base dat) avx2 "Lgo_sumpairs384" { a64 := false } (pairs false) params384.p "sum" := Compose.GoAvx.sumPairs384 (full base dat near)
theorem movePairs384 : PerformsOn (sail base dat) (sym base dat) avx2 "Lgo_movepairs384" { a64 := false } (pairs false) params384.p "move" := Compose.GoAvx.movePairs384 (full base dat near)
theorem doublePairs384 : PerformsOn (sail base dat) (sym base dat) avx2 "Lgo_doublepairs384" { a64 := false, guard := true, below := 24 } (pairs false) params384.p "double" := Compose.GoAvx.doublePairs384 (full base dat near)
theorem stepPairs384 : PerformsOn (sail base dat) (sym base dat) avx2 "Lgo_steppairs384" { a64 := false, guard := true, below := 24 } (pairs false) params384.p "step" := Compose.GoAvx.stepPairs384 (full base dat near)
theorem scanPairs384 : LooksOn (sail base dat) (sym base dat) avx2 "Lgo_scanpairs384" { a64 := false } (pairs false) params384.p := Compose.GoAvx.scanPairs384 (full base dat near)
theorem mulPairs521 : PerformsOn (sail base dat) (sym base dat) avx2 "Lgo_mulpairs521" { a64 := false, guard := true, below := 24 } (pairs true) params521.p "mul" := Compose.GoAvx.mulPairs521 (full base dat near)
theorem sumPairs521 : PerformsOn (sail base dat) (sym base dat) avx2 "Lgo_sumpairs521" { a64 := false } (pairs true) params521.p "sum" := Compose.GoAvx.sumPairs521 (full base dat near)
theorem movePairs521 : PerformsOn (sail base dat) (sym base dat) avx2 "Lgo_movepairs521" { a64 := false } (pairs true) params521.p "move" := Compose.GoAvx.movePairs521 (full base dat near)
theorem doublePairs521 : PerformsOn (sail base dat) (sym base dat) avx2 "Lgo_doublepairs521" { a64 := false, guard := true, below := 24 } (pairs true) params521.p "double" := Compose.GoAvx.doublePairs521 (full base dat near)
theorem stepPairs521 : PerformsOn (sail base dat) (sym base dat) avx2 "Lgo_steppairs521" { a64 := false, guard := true, below := 24 } (pairs true) params521.p "step" := Compose.GoAvx.stepPairs521 (full base dat near)
theorem scanPairs521 : LooksOn (sail base dat) (sym base dat) avx2 "Lgo_scanpairs521" { a64 := false } (pairs true) params521.p := Compose.GoAvx.scanPairs521 (full base dat near)
theorem divide30 : ∃ e, avx2.labels.lookup "Lgo_divide30" = some e ∧ ∀ N ∈ [43, 58], ∀ b : Bool, ∃ φ : List W → List W,
    (∀ m < 64, Compose.ValidOn (sail base dat) (sym base dat) avx2 (divide30Call avx2.data.length e (0x1f80 + m) N b) (fun x => φ (x.take 168)) fun _ => True) ∧ ∀ x, Divide30.Divides N x (φ x) := Compose.GoAvx.divide30 (full base dat near)
theorem update30 : ∃ e, avx2.labels.lookup "Lgo_update30" = some e ∧ ∀ N ∈ ([0, 2 ^ 29] : List ℕ), ∃ φ : List W → List W,
    (∀ m < 64, Compose.ValidOn (sail base dat) (sym base dat) avx2 (update30Call avx2.data.length e (0x1f80 + m) N) (fun x => φ (x.take 168)) fun _ => True) ∧ ∀ x, Divide30.Updates N x (φ x) := Compose.GoAvx.update30 (full base dat near)
end GoAvx

end SailX86
