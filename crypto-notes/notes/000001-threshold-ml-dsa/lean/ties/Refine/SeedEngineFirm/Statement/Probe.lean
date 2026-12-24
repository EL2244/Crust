import Refine.SeedEngineFirm.Statement.Sweep
import Rust.SeedEngineAccount.Funs
/-! # Draws of chosen lanes, masks and veils

Masks and the veil in section 2 of specs/exact-robust.md, and runs of lanes of the wires that the engine draws. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical Finset
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- count lanes from lane a on. -/
def lanesOf (a count : ℕ) : Vec → Vec
  | .k l => .k ((l.drop a).take count) | .f l => .f ((l.drop a).take count) | .q l => .q ((l.drop a).take count)
  | .two h l => .two h ((l.drop a).take count) | .ten l => .ten ((l.drop a).take count) | .p26 l => .p26 ((l.drop a).take count)
  | .large l => .large ((l.drop a).take count) | .large6 l => .large6 ((l.drop a).take count) | _ => .none
/-- The memory in which all regions are drawn, each under the name of its stream. Wires of second forms stay empty. -/
def allDrawn (aes : Cipher) (P : Plan) (k : keys.Keys) (names : List Bytes) : Mem :=
  let x (w : ℕ) := match (node P w).op with
    | .Drawn r _ => drawnOn aes P k names[(region P r.val).«name».1.val]! (· = r.val) ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩
    | _ => ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩
  ⟨fun w => (x w).points w, fun w => (x w).values w, fun _ => .none, fun _ => .none, []⟩
/-- The unit of a region is a word, a string or a number. Numbers end by block 2^50, and strings for the large prime lie in slot 0. -/
def Probed (G : Region) : Prop :=
  G.unit = .Word ∨ G.unit = .String ∨ G.unit = .Short ∨
    (∃ b, G.unit = .Number b) ∧ G.start.val + blocksOf G.unit G.len.val ≤ 2 ^ 50 ∨ G.unit = .Large ∧ G.slot.val = 0
/-- A run of lanes lies in its wire. If the wire is drawn, its stream has one of so many names. -/
def RunOk (P : Plan) (names : ℕ) (w a count : ℕ) : Prop := w < P.nodes.val.length ∧ ∀ r i, (node P w).op = .Drawn r i →
  0 < count ∧ a + count ≤ (node P w).count.val ∧ (region P r.val).«name».1.val < names ∧ Probed (region P r.val)
/-- The points of a run, and its values if this holder knows them. -/
def IsRun (aes : Cipher) (P : Plan) (k : keys.Keys) (names : List Bytes) (w a count : ℕ) (d : store.Data × store.Data) : Prop :=
  let x := allDrawn aes P k names
  IsVec (deg P) (deg P) (node P w).ring count d.1 (lanesOf a count (x.points w)) ∧
    IsVec (deg P) 1 (node P w).ring count d.2 (lanesOf a count (x.values w))

/-- Vector i of a list of rows, which follow each other in the range of their class: the sum of its pieces over the held sets in F, in slot 0. -/
def freshOf (aes : Cipher) (k : keys.Keys) (label : String) (nm : Bytes) (F : ℕ → Prop) (asks : List (Ring × ℕ)) (i : ℕ) : Vec :=
  let m := degreeOf k.terms; let a := asks[i]!; let c := unitClass a.1; let wide := decide (c < 3)
  let first := perBlock c * c * classRange + ∑ e ∈ range i with unitClass asks[e]!.1 = c, rowUnits m asks[e]!.1 asks[e]!.2 wide
  if a.2 = 0 then .none else combine (widened a.1) a.2 ((range k.sets.val.length).filter fun s => F (nats k.sets.val)[s]!)
    (fun s => phis k.terms 0 k.me.val (nats k.sets.val)[s]!) fun s =>
      rowOf m a.1 a.2 wide fun u => unitAt aes k.terms.long (streamKey label k nm s) c (first + u)
/-- The masks of the account of j on a statement, and its veil on a summary. -/
def maskOf (aes : Cipher) (k : keys.Keys) (j : ℕ) (st : Bytes) : List (Ring × ℕ) → ℕ → Vec :=
  freshOf aes k "seed-engine/firm-acct" (digest "seed-engine/firm-acct-name" (le 1 j ++ st)) fun _ => True
def veilOf (aes : Cipher) (k : keys.Keys) (j : ℕ) (sm : Bytes) (rings : List Ring) : ℕ → Vec :=
  freshOf aes k "seed-engine/firm-veil" (digest "seed-engine/firm-veil-name" (le 1 j ++ sm)) (·.testBit j) (rings.map (·, 1))
/-- The vectors hold v 0, v 1, ... in these rings and counts. -/
def AreFresh (m : ℕ) (asks : List (Ring × ℕ)) (d : List store.Data) (v : ℕ → Vec) : Prop :=
  d.length = asks.length ∧ ∀ i (h : i < d.length), IsVec m m (widened asks[i]!.1) asks[i]!.2 d[i] (v i)

/-- **lanes gives the lanes that the engine draws,** and wires sets them in a store. -/
def Probes : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P k (names : Slice (Array U8 64#usize)), Drawable P → Seeded k → k.terms = P.terms →
  let nm := names.val.map (bytes ·.val)
  (∀ wanted : Slice (Wire × Usize × Usize), wanted.val.length < cap →
    (∀ r ∈ wanted.val, RunOk P names.val.length r.1.val r.2.1.val r.2.2.val) → firm.probe.lanes k P names wanted ⦃ r =>
      List.Forall₂ (fun d a => IsRun aes P k nm a.1.val a.2.1.val a.2.2.val d) r.val wanted.val ⦄) ∧
  ∀ (wanted : Slice Wire) s x, Stands P s x → wanted.val.length < cap →
    (∀ w ∈ wanted.val, RunOk P names.val.length w.val 0 (node P w.val).count.val) → firm.probe.wires k P names wanted s ⦃ s' =>
      let y := allDrawn aes P k nm; let Set (w : ℕ) := w ∈ nats wanted.val ∧ (y.points w).There
      Stands P s' { x with points := fun w => if Set w then y.points w else x.points w
                           values := fun w => if Set w then y.values w else x.values w } ⦄

/-- **Masks and veils.** -/
def Masks : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → ∀ k (j : Usize) (g : Array U8 64#usize), Seeded k → let m := degreeOf k.terms
  (∀ asks : Slice (Ring × Usize), let a := asks.val.map fun x => (x.1, x.2.val)
    (∀ x ∈ a, Served x.1) → (a.map (·.2 + 1)).sum < cap →
    firm.probe.masks k j g asks ⦃ r => AreFresh m a r.val (maskOf aes k j.val (bytes g.val) a) ⦄) ∧
  ∀ rings : Slice Ring, j.val < 32 → (∀ r ∈ rings.val, Served r) → rings.val.length < cap →
    firm.probe.veil k j g rings ⦃ r => AreFresh m (rings.val.map (·, 1)) r.val (veilOf aes k j.val (bytes g.val) rings.val) ⦄

end Refine.SeedEngineFirm
