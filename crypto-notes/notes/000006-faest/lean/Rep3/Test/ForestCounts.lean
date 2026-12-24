import Rep3.Spec.ForestLayers
/-! The S-boxes of one presignature, for an IV without carries, against the Rust code's `docs/protocols/vole-commit.md`. To keep this fast it counts one key
of each kind, and one leaf of each vector. -/
open Faest Faest.Rep3.Trees

def sboxCount (s : ParamSet) (iv : BitVec 128) : Nat × Nat :=
  let C := faest s ⟨fun _ => 0, 0, default, default, default, default, default⟩ false
  let W : Wiring C := ⟨1, fun _ => iv, 0⟩
  let boxes (job : Job) := (tab 10 fun r => (cells (!(job = .owf && C.P.em)) (W.blocks job) r).length).sum
  (boxes (.node 0 0) + (C.P.L - 2) * boxes (.node 0 1) +
    (tab C.P.tau fun i => C.P.N i * (boxes (.leaf 0 i 0) + if C.P.em then 0 else boxes (.seed 0 i 0))).sum, boxes .owf)

#guard [ParamSet.em128f, .f128f, .em128s, .f128s].map (sboxCount · (1 <<< 96)) =
  [(3379767, 160), (5008695, 200), (33138486, 160), (49246006, 200)]
-- With a carry in the counter, fewer are shared.
#guard (sboxCount .em128f 0xffffffff).1 = 3467314

/-- The S-boxes of each layer for EM-128f, the one-way function included. -/
def perLayer : List Nat :=
  let C := faest .em128f ⟨fun _ => 0, 0, default, default, default, default, default⟩ false
  let W : Wiring C := ⟨1, fun _ => 1 <<< 96, 0⟩
  let boxes (job : Job) (r : Nat) := (cells (job ≠ .owf) (W.blocks job) r).length
  tab 130 fun n =>
    let (level, r) := (n / 10, n % 10)
    if level = 0 then boxes .owf r + boxes (.node 0 0) r
    else if level < height C.P then (List.range (C.P.L - 1)).countP (fun α => (Job.node 0 α).level C.P = level) * boxes (.node 0 1) r
    else (tab C.P.tau fun i => C.P.N i * boxes (.leaf 0 i 0) r).sum

-- The bytes that each party sends for the S-boxes and for `H₅`, in the listings with 550 and with 121 rounds, from the proved costs.
#guard perLayer.sum = 3379767 + 160
#guard
  let slow := 18 * perLayer.sum + 624 * 34982
  let fast := (tab 62 fun n => perLayer[n]! * if n % 2 = 0 then 270 else 1248).sum + 38 * (perLayer.drop 62).sum + 624 * 54410
  (slow / 8, fast / 8) = (10333431, 22498530)
