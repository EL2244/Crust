import NistP.GoSmall.Trace.Link.Units
import NistP.GoSmall.Asm.Witness
/-! # A field for vector code whose units have their theorems -/
namespace NistP.GoSmall.Trace.Link
open Isa

/-- Each unit that a plan can name does its tasks, and scan its lookups, under the name that Go gives it. -/
def Served (V : Vector) (p : ℕ) (text : Isa.Core.Program) (abi : String → Asm.Abi) : Prop := ∀ env, Isa.Core.Loaded env text →
  (∀ u ∈ V.units, Asm.Performs env text ("Lgo_" ++ (u ++ V.suffix).toLower) (abi u) V p u) ∧ Asm.Looks env text ("Lgo_" ++ ("scan" ++ V.suffix).toLower) (abi "scan") V p

theorem named {P : String → Prop} {a b} (h : P a) (e : b = a := by decide +kernel) : P b := e ▸ h

theorem Served.unit {V p text abi} (f : Fine V) (le : V.aside ≤ V.first ∧ V.first ≤ V.size) (S : Served V p text abi) (ht : text ∈ [Asm.ifma, Asm.avx2, Asm.neon]) (size : V.size ≤ 2 ^ 16)
    (ha : ∀ u ∈ V.units, (abi u).below ≤ 1024 ∧ ∀ e ∈ (abi u).fixed, (V.aside ≤ e.1 ∧ e.1 < V.first) ∧ (abi u).fixed.lookup e.1 = some e.2)
    (inside : ∀ u l t, V.task u (fun _ => 0) l = some t → u ∈ V.units ∧ l.length ≤ 16) (u l t m)
    (e : V.task u (fun _ => 0) l = some t) : ∃ m0 m', t.sources.map m = t.sources.map m0 ∧ V.Does p u l m0 m' :=
  have i := inside u l t e
  Asm.Performs.total (fun env hl => (S env hl).1 u i.1) (Asm.units_met _ (ha u i.1).1 _ size _ ht) (fun x hx => ⟨by have := ((ha u i.1).2 x hx).1; omega, ((ha u i.1).2 x hx).2⟩) e i.2
    (fun j hj => have o := f.inside.1 u l t e j (List.mem_append_right _ hj); ⟨by omega, List.lookup_eq_none_iff.2 fun x hx => bne_iff_ne.2 fun c => by have := ((ha u i.1).2 x hx).1; omega⟩) m

end NistP.GoSmall.Trace.Link
