import LargeTables.Statement.Programs.Frame

/-! # Frazil for large groups on the engine: the programs of attempts and kits

A *sketch* says how each wire is made. The supply and the layout of the check are added by any *layout* that meets the rules of the engine. No rounds are fixed
in proofs/frazil-large.md. This is one schedule, and not the one that is priced there. -/
noncomputable section
namespace LargeTables.Run
open Common Finset Function Classical SeedEngine LargeTables.Setting
open MoulinCores.Run (Lin Quad)

namespace Frame
variable {p : Profile} (F : Frame p)
/-- A wire is a source or given, a gate by elements on a cover of its own, or kept by values at some slots and lanes. -/
inductive Made (ρ : Rg)
  | source (r : F.setting.Role ρ) | gate (r : ℕ) (φ : F.setting.Form ρ)
  | sums (r : ℕ) (reads : F.setting.Pos ρ → Option (List (F.setting.V ρ × F.setting.Pos ρ × F.setting.Term ρ)))
/-- For each wire in use its shape, how it is made, and whether it is an output. -/
structure Sketch where
  (rings : Finset Rg) (depth : ℕ)
  made : (ρ : Rg) → F.Wires ρ → Option (Shaped × F.Made ρ × Bool)
  lift : (ρ : Rg) → F.Lifts ρ → Option F.setting.Lifting
  /-- The wires modulo 2^64 that a place at *same* keeps. -/
  same : F.Wires .long → Prop := fun _ => False
/-- The supply, the weights and the entries. -/
structure Layout where
  (draft : F.Dg → p.Party → F.setting.Streams × F.setting.Priv →+ F.setting.Drafts)
  (list : F.Dg → p.Party → F.setting.Streams × F.setting.Priv →+ F.Listed)
  (pair : (ρ : Rg) → F.setting.Row ρ → F.A × Option F.B) (scale : (ρ : Rg) → F.setting.Row ρ → F.setting.Λ ρ)
  (formPair : (ρ : Rg) → F.setting.Held ρ × Bool → F.A × Option F.B) (formScale : (ρ : Rg) → F.setting.Held ρ × Bool → F.setting.Λ ρ)
  (blocks : Rg → List ℕ) (entry : (ρ : Rg) → F.setting.Row ρ → ℕ → ℕ) (lead : (ρ : Rg) → ℕ → Option (F.setting.Row ρ × ℕ)) (atX atY : Rg → ℕ)
/-- The element of a domain that moves one value. -/
def unit (ρ : Rg) (a : F.setting.Pos ρ) : Shaped → F.σ → (F.kind ρ).P
  | .plain => 1 | .one => Pi.single F.base 1 | _ => Pi.single a.1 ((F.kind ρ).inn (Pi.single a.2 1))
variable {F}
/-- The further rows. A place at *same* has its form, read in each slot and lane, less the one new value. -/
def Sketch.further (s : F.Sketch) : (ρ : Rg) → F.setting.Further ρ → List (F.setting.V ρ × F.setting.Pos ρ × F.setting.Term ρ)
  | .long, e => let o : F.setting.Pos .long := (F.base, F.lane F.first .long)
    match s.made .long e.1 with
    | some (_, .sums _ g, _) => if s.same e.1 ∧ e.2 ≠ o then
        ((g o).map fun l => (-1, o, .prod ⟨[(1, e.1)], 0⟩ ⟨[], 1⟩) :: l.map fun t => (t.1, e.2, t.2.2)).getD [] else []
    | _ => []
  | .bit, _ | .short, _ | .res, _ => []
/-- The program. A gate keeps all slots and lanes of its wire, or the slots of a bundle. -/
def Sketch.program (s : F.Sketch) (L : F.Layout) : F.setting.Program where
  rings := s.rings
  depth := s.depth
  role ρ x := match s.made ρ x with | some (_, .source r, _) => r | some (_, .gate r _, _) | some (_, .sums r _, _) => .kept r | none => .idle
  shape ρ x := F.shape ρ (((s.made ρ x).map (·.1)).getD .laned)
  value ρ v := match s.made ρ v.1 with
    | some (h, .gate .., _) => if h = .low → v.2.1 ∈ Set.range F.zslot then some ⟨v.1, v.2, F.unit ρ v.2 h, .elements [(1, v.2, v.1)]⟩ else none
    | some (h, .sums _ g, _) => (g v.2).map fun l => ⟨v.1, v.2, F.unit ρ v.2 h, .values l⟩
    | _ => none
  cover ρ x := match s.made ρ x with | some (_, .gate r φ, _) => some (r, φ) | _ => none
  lift := s.lift
  output ρ x := ∃ y ∈ s.made ρ x, y.2.2
  further := s.further
  draft := L.draft
  list := L.list
  pair := L.pair
  scale := L.scale
  formPair := L.formPair
  formScale := L.formScale
  blocks := L.blocks
  entry := L.entry
  lead := L.lead
  atX := L.atX
  atY := L.atY

/-! ## Sums and forms -/
variable {ρ : Rg} {V : Type}
/-- One wire plus a constant, and the constant 1. -/
def wire (x : F.Wires ρ) (c : ℤ := 0) : F.setting.Line ρ := ⟨[(1, x)], c⟩
def one : F.setting.Line ρ := ⟨[], 1⟩
/-- A sum of bits and a form of a circuit, on the sums g. -/
def lin (g : V → F.setting.Line .bit) (l : Lin Unit V) : F.setting.Line .bit :=
  ⟨l.terms.flatMap fun t => (g t.1).terms.map fun u => ((t.2 ()).val * u.1, u.2), (l.terms.map fun t => (t.2 ()).val * (g t.1).const).sum + (l.const ()).val⟩
def quad (g : V → F.setting.Line .bit) (φ : Quad Unit V) : F.setting.Form .bit :=
  .prod (lin g φ.lin) one :: φ.prods.map fun t => .prod (lin g t.1) (lin g t.2)
/-- A slot and a lane, in a ring. -/
def pos (ρ : Rg) (a : F.σ × F.bits.Lane) : F.setting.Pos ρ := (a.1, F.lane a.2 ρ)
/-- The one value of a wire with one value. -/
def once {β : Type} (y : β) (a : F.setting.Pos ρ) : Option β := if a = pos ρ (F.base, F.first) then some y else none
/-- The value at a slot and lane, for values that are named in ι and lie at the places g. -/
def named {ι β : Type} (use : ι → Prop) (g : ι → F.setting.Pos ρ) (y : ι → β) (a : F.setting.Pos ρ) : Option β :=
  if h : ∃ i, use i ∧ g i = a then some (y h.choose) else none
/-- The terms of coefficient c of ∑ x_l s_l*, with the factor k on the second part. The product x_m s_(m - c) has the sign + if c ≤ m. -/
def star (x s : Entry → F.setting.Line ρ) (k : ℤ) (a : F.setting.Pos ρ) (c : Fin 256) : List (F.setting.V ρ × F.setting.Pos ρ × F.setting.Term ρ) :=
  let sign (m : Fin 256) : ℤ := if c ≤ m then 1 else -1
  ((List.finRange _).map fun i => ((sign i.modNat : F.setting.V ρ), a, Term.prod (x (.inl i)) (s (.inl (finProdFinEquiv (i.divNat, i.modNat - c)))))) ++
    (List.finRange _).map fun i => ((k * sign i.modNat : F.setting.V ρ), a, Term.prod (x (.inr i)) (s (.inr (finProdFinEquiv (i.divNat, i.modNat - c)))))
/-- The set holds one of the first n items. -/
def Has (n : ℕ) (i : F.Set') : Prop := ∃ a : F.Index, a.val < n ∧ (F.spot a).1 = i

/-! ## Attempts -/
def wideWire (i : F.Set') (e : Fin (5 * 256)) : Option (Fin F.wide.drawn) ⊕ F.wide.gates.Gate → F.setting.Line .bit
  | .inl none => wire (.sign i (.inl e)) | .inl (some b) => wire (.wideIn i e b) | .inr g => wire (.wideGate i e g)
def narrowWire (i : F.Set') (e : Fin (6 * 256)) : Option (Fin F.narrow.drawn) ⊕ F.narrow.gates.Gate → F.setting.Line .bit
  | .inl none => wire (.sign i (.inr e)) | .inl (some b) => wire (.narrowIn i e b) | .inr g => wire (.narrowGate i e g)
variable (F) in
/-- **A batch of n attempts,** under a key from the first batch with the last digest kid, or from a dealer. -/
def attempts (kid : Option F.Dg) (n : ℕ) : F.Sketch := let d₁ := F.wide.gates.depth; let d₂ := F.narrow.gates.depth; let d := max d₁ d₂ + 5
  { rings := {.bit, .short, .res}, depth := d
    made
      | .bit, .wideIn i .. | .bit, .narrowIn i .. => if Has n i then some (.laned, .source .drawn, false) else none
      | .bit, .wideGate i e g => if Has n i then some (.laned, .gate (F.wide.gates.layer g + 2) (quad (wideWire i e) (F.wide.gates.form g)), false) else none
      | .bit, .narrowGate i e g =>
        if Has n i then some (.laned, .gate (F.narrow.gates.layer g + 2) (quad (narrowWire i e) (F.narrow.gates.form g)), false) else none
      | .bit, .sign i e => if Has n i then some (.laned, .source (.parity .short (.sign i e) rfl), false) else none
      | .bit, .toss a _ | .bit, .blind a .. => if a.val < n then some (.whole, .source .drawn, true) else none
      | .short, .key e => some (.plain, .source (kid.elim (.stored e) fun g => .carried .long g (.equal e) F.cut), false)
      | .short, .x i (.inl e) => if Has n i then some (.laned, .gate (d₁ + 4)
          (.lifted (.sign i (.inl e)) (-15) :: (List.finRange 4).map fun b => .lifted (.wide i e b) (2 ^ b.val)), true) else none
      | .short, .x i (.inr e) => if Has n i then some (.laned, .gate (d₂ + 4)
          (.lifted (.sign i (.inr e)) (-62) :: (List.finRange 5).map fun b => .lifted (.narrow i e b) (2 ^ (b.val + 1))), true) else none
      | .short, .u k => some (.lanes, .sums d (named (fun y : F.Index × Fin 256 => y.1.val < n ∧ (F.uAt y).1 = k) (fun y => pos .short (F.base, (F.uAt y).2))
          fun y => star (fun e => wire (.x (F.spot y.1).1 e)) (fun e => wire (.key e) (if kid.isSome then -4 else 0)) 1 (pos .short (F.spot y.1).2) y.2), true)
      | .res, .mu a i => if a.val < n ∧ F.κz ∣ i.val then some (.low, .source .drawn, true) else none
      | _, _ => none
    lift
      | .short, .sign i e => if Has n i then some ⟨e.elim (fun _ => 17) fun _ => 16, 2, none⟩ else none
      | .short, .wide i e b => if Has n i then some ⟨17 - b, d₁ + 3, some (quad (wideWire i e) (F.wide.out b))⟩ else none
      | .short, .narrow i e b => if Has n i then some ⟨16 - b, d₂ + 3, some (quad (narrowWire i e) (F.narrow.out b))⟩ else none
      | .long, _ => none }

/-! ## Kits -/
def tossWire (i : F.Set') : Fin F.kit.drawn ⊕ F.kit.toss.Gate → F.setting.Line .bit | .inl b => wire (.coinIn i b) | .inr g => wire (.tossGate i g)
def cellWire (i : F.Set') : (Fin 7 ⊕ Fin 123) ⊕ F.kit.cells.Gate → F.setting.Line .bit
  | .inl (.inl b) => wire (.cell i b) | .inl (.inr k) => lin (tossWire i) (F.kit.above k) | .inr g => wire (.cellGate i g)
variable (F) in
/-- **A batch of n kits.** -/
def kits (n : ℕ) : F.Sketch := let d₁ := F.kit.toss.depth; let d := d₁ + F.kit.cells.depth + 3
  { rings := {.bit, .long}, depth := d
    made
      | .bit, .coinIn i _ => if Has n i then some (.laned, .source .drawn, false) else none
      | .bit, .tossGate i g => if Has n i then some (.laned, .gate (F.kit.toss.layer g + 1) (quad (tossWire i) (F.kit.toss.form g)), false) else none
      | .bit, .cell i b => if Has n i then some (.laned, .source (.parity .long (.o i ⟨57 + b.val, by omega⟩) rfl), false) else none
      | .bit, .cellGate i g => if Has n i then some (.laned, .gate (d₁ + F.kit.cells.layer g + 2) (quad (cellWire i) (F.kit.cells.form g)), false) else none
      | .bit, .verdict a j => if a.val < n then some (.one, .sums d (once ((quad (cellWire (F.spot a).1) (F.kit.verdict j)).map
          fun t => (1, pos .bit (F.spot a).2, t))), true) else none
      | .long, .rho k => some (.lanes, .sums (d₁ + 3) (named (fun a : F.Index => a.val < n ∧ (F.rhoAt a).1 = k) (fun a => pos .long (F.base, (F.rhoAt a).2))
          fun a => let i := (F.spot a).1; (((List.finRange 64).map fun b => Term.lifted (G := F.setting) (ρ := Rg.long) (LongLift.o i b) (2 ^ b.val)) ++
            ((List.finRange 20).map fun b => Term.lifted (G := F.setting) (ρ := Rg.long) (LongLift.dither i b) (-2 ^ (22 + b.val))) ++
            (List.finRange 15).map fun b => Term.lifted (G := F.setting) (ρ := Rg.long) (LongLift.low i b) (-2 ^ (42 + b.val))).map fun t => (1, pos .long (F.spot a).2, t)), true)
      | .long, .cover a => if a.val < n then some (.traceless, .source .drawn, true) else none
      | _, _ => none
    lift
      | .long, .o i b => if Has n i then some ⟨64 - b, 2, none⟩ else none
      | .long, .dither i b => if Has n i then some ⟨42 - b, 2, none⟩ else none
      | .long, .low i b => if Has n i then some ⟨22 - b, d₁ + 2, some (quad (tossWire i) (F.kit.low b))⟩ else none
      | .long, _ | .short, _ => none }
end Frame

end LargeTables.Run
