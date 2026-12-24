import LargeTables.Statement.Programs.Batches
import LargeTables.Statement.Engine.Simulator

/-! # Frazil for large groups on the engine: the programs of key generation, and the rules

The two batches of section 5 of proofs/frazil-large.md, the profile of the engine, and the claim that all four programs meet its rules. All 256
coefficients of Γ are kept. -/
noncomputable section
namespace LargeTables.Run
open Common Finset Function Classical SeedEngine LargeTables.Setting

namespace Frame
variable {p : Profile} (F : Frame p)
/-- What the integers of a dealer add to a row, if it deals this row. The map g reads them in one ring. -/
def feed {ρ : Rg} (row : F.Keys ⊕ Fin 12) (g : F.setting.Priv →+ F.σ → (F.kind ρ).P) (j : p.Party) : F.setting.Priv →+ F.σ → (F.kind ρ).P :=
  if j ∈ F.dealers row then g else 0
/-- The masks r of a wire modulo 2^64, in its slots and lanes, and those of one lane modulo q. -/
def readLong (t : F.Keys) : F.setting.Priv →+ F.σ → F.long.P :=
  .mk' (fun x s => F.long.inn fun b => x.1.1 (t, s, F.downL.lane b)) fun _ _ => funext fun _ => map_add _ _ _
def readRes (t : F.Keys) (b : F.bits.Lane) : F.setting.Priv →+ F.σ → F.res.P :=
  .mk' (fun x s => algebraMap _ _ (x.2.1 (t, s, b))) fun _ _ => funext fun _ => map_add _ _ _
/-- The mask m_k in all slots, in each ring. -/
def sumLong (k : Fin 12) : F.setting.Priv →+ F.σ → F.long.P := .mk' (fun x _ => algebraMap _ _ (x.1.2 k)) fun _ _ => funext fun _ => map_add _ _ _
def sumRes (k : Fin 12) : F.setting.Priv →+ F.σ → F.res.P := .mk' (fun x _ => algebraMap _ _ (x.2.2 k)) fun _ _ => funext fun _ => map_add _ _ _
def keyWire (t : F.Keys) : Fin F.key.drawn ⊕ F.key.gates.Gate → F.setting.Line .bit | .inl b => wire (.keyIn t b) | .inr g => wire (.keyGate t g)

/-- **The first batch.** -/
def firstBatch : F.Sketch := let d := F.key.gates.depth; let o := pos (F := F) .long (F.base, F.first)
  { rings := {.bit, .long, .res}, depth := d + 6
    made
      | .bit, .keyIn .. => some (.laned, .source .drawn, false)
      | .bit, .keyGate t g => some (.laned, .gate (F.key.gates.layer g + 1) (quad (F.keyWire t) (F.key.gates.form g)), false)
      | .bit, .maskBit b => some (.laned, .source (.parity .long (.mask b) rfl), true)
      | .bit, .seed _ => some (.whole, .source .drawn, true)
      | .long, .packed t => some (.laned, .gate (d + 3) ((List.finRange 4).map fun b => .lifted (.key t b) (2 ^ b.val)), true)
      | .long, .equal e => some (.plain, .sums (d + 4) (once [(1, pos .long (F.keyAt e).2, .prod (wire (.packed (F.keyAt e).1)) one)]), true)
      | .long, .gramEq k => some (.plain, .sums (d + 5) (once (star (fun e => wire (.equal e) (-4)) (fun e => wire (.equal e) (-4)) 12 o k)), false)
      | .long, .gram k => some (.one, .sums (d + 6) (once [(1, o, .prod (wire (.gramEq k)) one)]), true)
      | .long, .squares => some (.one, .sums (d + 6) (once (((List.finRange 256).filter fun k => 1 ≤ k.val ∧ k.val ≤ 127).map
          fun k => (1, o, .prod (wire (.gramEq k)) (wire (.gramEq k))))), true)
      | .long, .masks => some (.lanes, .sums 3 (named (fun _ : Bool => True) (fun i => pos .long (F.base, F.maskLane i))
          fun i => (List.finRange 64).map fun b => (1, pos .long (F.maskAt i), .lifted (.mask b) (2 ^ b.val))), true)
      | .long, .r t => some (.laned, .source (.chosen (F.feed (.inl t) (F.readLong t))), true)
      | .long, .m k => some (.plain, .source (.chosen (F.feed (.inr k) (F.sumLong k))), true)
      | .res, .r t b => some (.laned, .source (.chosen (F.feed (.inl t) (F.readRes t b))), true)
      | .res, .m k => some (.plain, .source (.chosen (F.feed (.inr k) (F.sumRes k))), true)
      | _, _ => none
    lift
      | .long, .key t b => some ⟨64 - b, d + 2, some (quad (F.keyWire t) (F.key.out b))⟩
      | .long, .mask b => some ⟨64 - b, 2, none⟩
      | .long, _ | .short, _ => none
    same | .gramEq _ | .gram _ | .squares => True | _ => False }

/-- The identity. -/
def same (ρ : Rg) : Ring.Map (F.kind ρ).toRing (F.kind ρ).toRing := ⟨.id _, fun _ _ => rfl, fun _ _ => rfl⟩
/-- The caps y₁ and y₂ of the key test. -/
def cap : Bool → ℕ | false => 138100 | true => 1912958658
variable {F}
/-- An opened e, and D₁ or D₂, read in [0, 2^64). -/
def Opened.value (o : F.Opened) (t : F.Keys) (s : F.σ) (b : F.bits.Lane) : ℕ := (F.long.out (o.1 t s) (F.lane b .long)).val
def Opened.number (o : F.Opened) (i : Bool) : ℕ := (F.long.out o.2 (F.lane (F.maskLane i) .long)).val
/-- The public numbers of the comparisons: D_i + 1, and D_i - y_i modulo 2^64. -/
def Opened.bound (o : F.Opened) (i : Bool) : Bool → ℕ | false => o.number i + 1 | true => (o.number i + 2 ^ 64 - cap i) % 2 ^ 64
variable (F)
def compareWire : Fin 64 ⊕ Bool × Fin 64 ⊕ F.compare.gates.Gate → F.setting.Line .bit
  | .inl b => wire (.maskBit b) | .inr (.inl y) => wire (.bound y) | .inr (.inr g) => wire (.compareGate g)
/-- **The second batch,** after a first one with the last digest g, on the opened values o. Slot ς' of the bundle at place i of the turn ς holds coefficient
i + ς' of X^ς s₁. -/
def secondBatch (g : F.Dg) (o : F.Opened) : F.Sketch :=
  { rings := {.bit, .res}, depth := F.compare.gates.depth + 3
    made
      | .bit, .maskBit b => some (.laned, .source (.carried .bit g (.maskBit b) (F.same .bit)), false)
      | .bit, .bound y => some (.laned, .source (.known fun s => F.bits.inn fun b =>
          ∑ i with F.maskAt i = (s, b), ((o.bound i y.1).testBit y.2).toNat), false)
      | .bit, .compareGate x => some (.laned, .gate (F.compare.gates.layer x + 1)
          (quad (fun v => F.compareWire ((Equiv.sumAssoc ..) v)) (F.compare.gates.form x)), true)
      | .res, .r t b => some (.laned, .source (.carried .res g (.r t b) (F.same .res)), false)
      | .res, .opened t b => some (.laned, .source (.known fun s => (o.value t s b : F.res.P) - 4), false)
      | .res, .select s => some (.laned, .source (.known (Pi.single (F.zslot s) 1)), false)
      | .res, .copy e => let a := F.keyAt e; some (.plain, .sums 2 (once
          [(1, pos .res a.2, .prod (wire (.opened a.1 a.2.2)) one), (-1, pos .res a.2, .prod (wire (.r a.1 a.2.2)) one)]), true)
      | .res, .turn ς i => if F.κz ∣ i.val then some (.low, .gate 3 ((List.finRange F.κz).map fun s : Fin F.κz =>
          let c : Fin 256 := i.modNat + .ofNat 256 s.val - .ofNat 256 ς.val
          .prod ⟨[(if ς.val ≤ i.modNat.val + s.val then 1 else -1, .select s)], 0⟩ (wire (.copy (.inl (finProdFinEquiv (i.divNat, c)))))), true) else none
      | _, _ => none
    lift | .long, _ | .short, _ => none }

/-- The sketch of a request, if its size is within the profile. -/
def sketch : F.Order → Option F.Sketch
  | .attempts kid n => if n ≤ F.most then some (F.attempts kid n) else none
  | .kits _ n => if n ≤ F.most then some (F.kits n) else none
  | .first => some F.firstBatch
  | .second g o => some (F.secondBatch g o)
/-- A layout for each request. -/
abbrev Rules := F.Order → F.Layout
variable {F} (X : F.Rules)
def Rules.program (o : F.Order) : Option F.setting.Program := (F.sketch o).map (·.program (X o))
/-- The profile of the engine. Other inputs of the hash for names hold no request. -/
def Rules.profile : F.setting.Profile | .inl y => (X.program y.1).map (⟨·, y.2⟩) | .inr _ => none
/-- The layouts meet the rules of the check, and the supplies have the property for C'. -/
def Rules.Ok (C' : Finset p.Party) : Prop := ∀ o P, X.program o = some P → P.Shifts C' ∧
  ∀ ρ ∈ P.rings, P.blocks ρ ≠ [] ∧ (P.blocks ρ).length ≤ F.top ∧ (∀ b ∈ P.blocks ρ, 1 ≤ b ∧ b ≤ 8) ∧ P.Laid ρ ∧ P.Separates ρ
/-- The largest sum of 1/k over the rings of a batch, which has three at most. -/
def load (F : Frame p) : ℝ := 1 / residues F.bits.Λ + max (1 / residues F.short.Λ : ℝ) (1 / residues F.long.Λ) + 1 / residues F.res.Λ
end Frame

/-- **All four programs meet the rules of the engine** (the part on rules of Lemma 1 and of Proposition 6 (a)). -/
def ProgramsGood : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C' : Finset p.Party), F.Ok → X.Ok C' → X.profile.Ok C' F.load

end LargeTables.Run
