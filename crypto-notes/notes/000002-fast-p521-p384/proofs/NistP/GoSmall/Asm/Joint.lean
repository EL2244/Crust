import NistP.GoSmall.Asm.Witness
import NistP.GoSmall.Asm.Either
import NistP.GoSmall.Asm.Planes
import NistP.GoSmall.Asm.PlanesTurns
import NistP.GoSmall.Asm.Pairs
import NistP.GoSmall.Asm.PairsLoops
import NistP.GoSmall.Asm.TriosRuns
import NistP.GoSmall.Asm.TriosLoops
import NistP.GoSmall.Asm.ScanPlanes
import NistP.GoSmall.Asm.PairsScan
import NistP.GoSmall.Asm.TriosScan
/-! # All premises of `Performs` and `Looks` hold together: the state at entry, a task with results, the ranges of its sources and its equations -/
namespace NistP.GoSmall.Asm.Jointly
open Isa Isa.Core Isa.X86 Trace
set_option maxRecDepth 100000

instance {V : Vector} {p c x v} : Decidable (V.Holds p c x v) := by unfold Vector.Holds; infer_instance

/-- The residue in the cells. -/
def residue (V : Vector) (p : ℕ) (m : ℕ → W) (x : Trace.Src) : ZMod p := V.scale * ((V.bits.zip (V.read (x.cells.map m))).map fun e => (2 : ZMod p) ^ e.1 * e.2).sum

/-- The arguments have a task with results; from the cells m, which meet its ranges and equations, some cells hold these results. -/
def Joint (V : Vector) (p : ℕ) (u : String) (args : List ℕ) (m : ℕ → W) : Prop := ∃ t, V.task u (fun _ => 16) args = some t ∧ t.lanes ≠ [] ∧
  (∀ x ∈ t.lanes.flatMap (·.2.srcs), V.Holds p x.cls (x.cells.map m) (residue V p m x)) ∧ (∃ x ∈ t.lanes.flatMap (·.2.srcs), residue V p m x ≠ 0) ∧
  ∃ m' : ℕ → W, ∀ x ∈ t.lanes, V.Holds p x.1.cls (x.1.cells.map m') (x.2.value ⟨fun _ _ => [], fun _ _ => True⟩ (fun _ => []) (residue V p m))

def ready (A : Abi) (V : Vector) (p : ℕ) (u : String) (args : List ℕ) (m : ℕ → W) : Bool :=
  (V.task u (fun _ => 0) args).any fun t0 => (V.task u (fun _ => 16) args).any fun t => args.length ≤ 16 && A.below ≤ 1024 && V.size ≤ 2 ^ 16 &&
    A.fixed.all (fun e => e.1 < V.size && A.fixed.lookup e.1 == some e.2) && t0.sources.all (fun i => i < V.size && A.fixed.lookup i == none) &&
    t.sources == t0.sources && !t.lanes.isEmpty && (t.lanes.flatMap (·.2.srcs)).all (fun x => V.Holds p x.cls (x.cells.map m) (residue V p m x)) &&
    (t.lanes.flatMap (·.2.srcs)).any (fun x => residue V p m x ≠ 0) &&
    t.lanes.all fun | (_, .chain c l _) => (c.run (ring p) (l.map (residue V p m))).2.all (fun e => decide (e.1 = e.2)) | _ => true

theorem Joint.of {q l A V p u args m} (hq : q ∈ [ifma, avx2, neon]) (h : ∀ env, Loaded env q → Performs env q l A V p u) (r : ready A V p u args m = true) : Joint V p u args m := by
  simp only [ready, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at r
  obtain ⟨t0, e0, t, e, ⟨⟨⟨⟨⟨⟨⟨⟨⟨n, b⟩, z⟩, fx⟩, src⟩, same⟩, ne⟩, rg⟩, nz⟩, eq⟩⟩ := r
  obtain ⟨m0, m', k, d⟩ := Performs.total h (units_met A b _ z q hq) fx e0 n src m
  refine ⟨t, e, ne, rg, nz, m', d _ t e _ (fun x hx => ?_) fun x c l j hx => by simpa using eq _ hx⟩
  rw [← List.map_congr_left fun i hi => List.map_inj_left.1 k i (same ▸ List.mem_flatMap.2 ⟨x, hx, hi⟩)]
  exact rg x hx

/-- Ones in the elements from number 100 on, and zeros elsewhere. -/
def ones (V : Vector) (i : ℕ) : W := if V.first ≤ i ∧ 100 ≤ (i - V.first) % V.stride then 1 else 0

def calls : List (String × List ℕ) := [("mul", [8, 100, 120, 5, 8, 0]), ("wide", [8, 100, 120, 8, 8, 0]), ("sum", [8, 100, 120, 5, 0]), ("move", [8, 100, 5, 1]), ("double", [100, 2, 0]), ("steps", [8, 100, 120, 2, 0])]
def pairCalls : List (String × List ℕ) := [("mul", [8, 100, 120, 5, 1]), ("sum", [8, 100, 120, 5, 0]), ("move", [8, 100, 5, 1]), ("double", [100, 2]), ("step", [8, 100, 120, 2])]
def trioCalls : List (String × List ℕ) := [("products", [8, 100, 120, 5, 5]), ("sum", [8, 100, 120, 5, 0]), ("move", [8, 100, 5, 1]), ("double", [100, 2]), ("steps", [8, 100, 120, 2])]

/-- STATUS: each IFMA unit on a space is run from a state that meets all premises of its theorem, with a source that is not zero. -/
theorem ifma_ran : ∀ c ∈ calls, Joint (planes false) params384.p c.1 c.2 (ones (planes false)) ∧ Joint (planes true) params521.p c.1 c.2 (ones (planes true)) := by
  simp only [calls, List.forall_mem_cons]
  exact ⟨⟨.of (by simp) (fun _ => mul384_ok) (by decide +kernel), .of (by simp) (fun _ => mul521_ok) (by decide +kernel)⟩,
    ⟨.of (by simp) (fun _ => wide384_ok) (by decide +kernel), .of (by simp) (fun _ => wide521_ok) (by decide +kernel)⟩,
    ⟨.of (by simp) (fun _ => sum384_ok) (by decide +kernel), .of (by simp) (fun _ => sum521_ok) (by decide +kernel)⟩,
    ⟨.of (by simp) (fun _ => move384_ok) (by decide +kernel), .of (by simp) (fun _ => move521_ok) (by decide +kernel)⟩,
    ⟨.of (by simp) (fun _ => Planes.double384_ok) (by decide +kernel), .of (by simp) (fun _ => Planes.double521_ok) (by decide +kernel)⟩,
    ⟨.of (by simp) (fun _ => Planes.steps384_ok) (by decide +kernel), .of (by simp) (fun _ => Planes.steps521_ok) (by decide +kernel)⟩, nofun⟩

/-- STATUS: the same for AVX2. -/
theorem avx2_ran : ∀ c ∈ pairCalls, Joint (pairs false) params384.p c.1 c.2 (ones (pairs false)) ∧ Joint (pairs true) params521.p c.1 c.2 (ones (pairs true)) := by
  simp only [pairCalls, List.forall_mem_cons]
  exact ⟨⟨.of (by simp) (fun _ => mulPairs384_ok) (by decide +kernel), .of (by simp) (fun _ => mulPairs521_ok) (by decide +kernel)⟩,
    ⟨.of (by simp) (fun _ => sumPairs384_ok) (by decide +kernel), .of (by simp) (fun _ => sumPairs521_ok) (by decide +kernel)⟩,
    ⟨.of (by simp) (fun _ => movePairs384_ok) (by decide +kernel), .of (by simp) (fun _ => movePairs521_ok) (by decide +kernel)⟩,
    ⟨.of (by simp) (fun _ => doublePairs384_ok) (by decide +kernel), .of (by simp) (fun _ => doublePairs521_ok) (by decide +kernel)⟩,
    ⟨.of (by simp) (fun _ => stepPairs384_ok) (by decide +kernel), .of (by simp) (fun _ => stepPairs521_ok) (by decide +kernel)⟩, nofun⟩

/-- STATUS: the same for arm64, where the runs are those with SVE2. -/
theorem neon_ran : ∀ c ∈ trioCalls, Joint trios384 params384.p c.1 c.2 (ones trios384) ∧ Joint trios521 params521.p c.1 c.2 (ones trios521) := by
  simp only [trioCalls, List.forall_mem_cons]
  exact ⟨⟨.of (q := neon) (by simp) (fun _ => Arm.products384_ok 1 (by omega)) (by decide +kernel), .of (q := neon) (by simp) (fun _ => Arm.products521_ok 1 (by omega)) (by decide +kernel)⟩,
    ⟨.of (by simp) (fun _ h => .full h Arm.sum384_ok) (by decide +kernel), .of (by simp) (fun _ h => .full h Arm.sum521_ok) (by decide +kernel)⟩,
    ⟨.of (by simp) (fun _ h => .full h Arm.move384_ok) (by decide +kernel), .of (by simp) (fun _ h => .full h Arm.move521_ok) (by decide +kernel)⟩,
    ⟨.of (q := neon) (by simp) (fun _ => Arm.double384_ok 1 (by omega)) (by decide +kernel), .of (q := neon) (by simp) (fun _ => Arm.double521_ok 1 (by omega)) (by decide +kernel)⟩,
    ⟨.of (q := neon) (by simp) (fun _ => Arm.steps384_ok 1 (by omega)) (by decide +kernel), .of (q := neon) (by simp) (fun _ => Arm.steps521_ok 1 (by omega)) (by decide +kernel)⟩, nofun⟩

/-- In a table of k words that are 2^32 + 1, digit 3 names entry 1, which is in range and not zero, and some cells hold it, the second coordinate negated. -/
def Found (V : Vector) (p k off count : ℕ) (nums : List ℕ) : Prop := ∃ c, V.scan k off count nums = some c ∧ c.lanes ≠ [] ∧ ∃ m' : ℕ → W, ∀ x ∈ c.lanes,
  ∃ v ≠ 0, V.Holds p V.stored (V.entry (.replicate k 0x100000001) 1 1 x.2.2) v ∧ V.Holds p x.1.cls (x.1.cells.map m') (if x.2.2 = 1 then -v else v)

def number (V : Vector) (p : ℕ) (x : List W) : ZMod p := V.scale * ((V.bits.zip (V.read x)).map fun e => (2 : ZMod p) ^ e.1 * e.2).sum
def seeks (A : Abi) (V : Vector) (p k off count : ℕ) (nums : List ℕ) : Bool := (V.scan k off count nums).any fun c =>
  A.below ≤ 1024 && V.size ≤ 2 ^ 16 && A.fixed.isEmpty && c.slots.length ≤ 16 && k ≤ 2 ^ 16 && 2 * count + c.over ≤ 1024 && (c.junk ++ c.lanes.flatMap (·.1.cells)).all (· < V.size) &&
    c.beside.all (fun r => r.1 + r.2 ≤ V.size) && !c.lanes.isEmpty && 1 < k / (2 * V.planes) &&
    c.lanes.all fun x => let e := V.entry (.replicate k 0x100000001) 1 1 x.2.2; x.2.1 < count && number V p e ≠ 0 && V.Holds p V.stored e (number V p e)

theorem Found.of {q l A V p k off count nums} (hq : q ∈ [ifma, avx2, neon]) (h : ∀ env, Loaded env q → Looks env q l A V p) (r : seeks A V p k off count nums = true) : Found V p k off count nums := by
  simp only [seeks, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.isEmpty_iff] at r
  obtain ⟨c, e, ⟨⟨⟨⟨⟨⟨⟨⟨⟨b, z⟩, fx⟩, n⟩, hk⟩, hb⟩, cells⟩, near⟩, ne⟩, two⟩, each⟩ := r
  obtain ⟨m', d⟩ := Looks.total h (units_met A b _ z q hq) (by simp [fx]) e n hk hb (fun i hi => by
    rcases hi with hi | hi | ⟨r, hr, -, hi⟩
    · exact cells i (by simpa [Task.written] using hi)
    · simp [Task.sources] at hi
    · exact hi.trans_le (near r hr)) (fun x hx => (each x hx).1.1) (.replicate k 0x100000001) (by simp) fun _ => 3
  exact ⟨c, e, ne, m', fun x hx => ⟨_, (each x hx).1.2, (each x hx).2, by simpa using d x hx two _ (each x hx).2⟩⟩

/-- STATUS: each table scan is run from a state that meets all premises of its theorem, on an entry that is not zero. -/
theorem scans_ran : (Found (planes false) params384.p 128 0 2 [8, 20] ∧ Found (planes true) params521.p 176 0 2 [8, 20]) ∧
    (Found (pairs false) params384.p 512 256 8 [8, 4, 1] ∧ Found (pairs true) params521.p 640 320 8 [8, 4, 1]) ∧
    Found trios384 params384.p 64 32 4 [8, 1] ∧ Found trios521 params521.p 72 36 4 [8, 1] :=
  ⟨⟨.of (by simp) (fun _ => scan384_ok) (by decide +kernel), .of (by simp) (fun _ => scan521_ok) (by decide +kernel)⟩,
    ⟨.of (by simp) (fun _ => scanPairs384_ok) (by decide +kernel), .of (by simp) (fun _ => scanPairs521_ok) (by decide +kernel)⟩,
    .of (by simp) (fun _ h => .full h Arm.scan384_ok) (by decide +kernel), .of (by simp) (fun _ h => .full h Arm.scan521_ok) (by decide +kernel)⟩

end NistP.GoSmall.Asm.Jointly
