import NistP.GoSmall.Seam.Serving
/-! # Calls as runs on memory (part of the statements) -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link
variable {F : Forms} {C : Curve} {h : Pair C F} {lanes : Bool}


/-- A function with its text, or a unit with its code. -/
structure Entry where
  package : Package
  decl : Decl
  static : Option String := none
  vars : List ℕ := []
  funcs : List Copy := []
  code : Isa.Core.Program := default

def Entry.program (e : Entry) : Edge.Program := e.package.program e.vars e.funcs

def passed (env : ℕ → Data) (gs : List Given) (L : Lay) : List Edge.Val := gs.zipIdx.map fun (g, i) =>
  if g.pointer then .ptr ⟨(L.object i).1, L.low i, L.high i, (L.object i).2 + g.off⟩ else .int (g.word env)

variable (T : Target) (Φ : Call → St (impl h lanes) → Option (St (impl h lanes))) (k : Call) (s : St (impl h lanes))

/-- Somewhere in memory, the text runs; if it ends and has changed nothing else, that is what Φ does. -/
def RunsText (e : Entry) (gs : List Given) (r : Option ℕ) : Prop :=
  ∃ X m L, Serving T e.package X ∧ e.program.Loaded m ∧ Laid s.mem s.env gs (held m) L ∧
    (∀ i g, gs[i]? = some g → g.pointer → m.ok ⟨(L.object i).1, L.low i, L.high i, (L.object i).2⟩ (g.bytes s.env) g.unit ∧ (!g.data || g.back.isSome → m.opened (L.object i).1) ∧
      ∀ n ∈ g.length s.env, L.high i = (L.object i).2 + g.off + g.unit * n) ∧
    ∀ v m', Edge.Ran e.program X (key e.decl.name e.static []) (passed s.env gs L) m v m' → (∀ b < m.size, ∀ o, Own s.env gs L (b, o) ∨ m'.cell b o = m.cell b o) →
      Φ k s = some (after s gs (held m') L (r.map (·, .num (v.nat.getD 0))).toList)

/-- The same for machine code.  The pace (datum 999) is any word.  A load may cover 16 bytes behind digits (`Ssa.rows`). -/
def RunsCode (e : Entry) (gs : List Given) : Prop :=
  ∃ env u σ L pace, Laid s.mem s.env gs (seen σ.mem) L ∧
    Enter T.arm env e.code e.decl.name (stacked (Function.update s.env 999 (.num pace)) gs L) (fun a n => (∃ i < L.count, a = L.cell i ∧ n = 8) ∨ ∃ i g, gs[i]? = some g ∧ g.data ∧ a = L.object i ∧ n = g.bytes s.env)
      (fun a n => ∃ i g, gs[i]? = some g ∧ g.runs ≠ [] ∧ a = L.object i ∧ n = g.bytes s.env) σ ∧
    (∀ i g, gs[i]? = some g → g.pointer → (L.object i).2 % g.unit = 0) ∧
    (∀ t l, e.decl.params.head?.map (·.2) = some (.ptr (.struct t l)) → ∀ x ∈ T.fixed, Lies (seen σ.mem) ((L.object 0).plus (8 * x.1)) 8 [x.2.toNat] ∧
      ∀ i g, gs[i]? = some g → g.data → Apart (L.object i) (g.bytes s.env) ((L.object 0).plus (8 * x.1)) 8) ∧
    ∀ σ', Returns T.arm env u (Own s.env gs L) (Touch T.arm env e.code (stacked (Function.update s.env 999 (.num pace)) gs L).length
        (fun a n => ∃ i g, gs[i]? = some g ∧ g.runs ≠ [] ∧ a = L.object i ∧ n = g.bytes s.env)
        (fun a n => ∃ i g, gs[i]? = some g ∧ g.data ∧ a = L.object i ∧ n = g.bytes s.env + if g.unit = 2 then 16 else 0) σ) σ σ' →
      Φ k s = some (after s gs (seen σ'.mem) L [])

/-- If `e` is a function of the package to which the arguments of the call can be handed, Φ does what a run of it does. -/
def Executes (e : Entry) : Prop :=
  e.package ∈ T.packages → e.decl ∈ e.package.funcs → ∀ p gs r, F.prims.lookup k.name = some p → bind F.name e.package e.decl e.static p k = some (gs, r) →
    (∀ g ∈ gs, g.data → g.content ≠ .nothing → g.bytes s.env = g.unit * (g.elements s.env).length ∧ ∀ n ∈ g.length s.env, g.off + g.unit * n ≤ g.bytes s.env) →
    if e.decl.body = .none then e.code ∈ T.texts → (∀ g ∈ gs, g.pointer → g.bytes s.env ≤ 2 ^ 40) → RunsCode T Φ k s e gs else RunsText T Φ k s e gs r

/-- Go's operators have their plain meaning, calls of the standard library meet their contracts, and all other calls are runs. -/
def Really (D : Ideal) (E : Call → (ℕ → Data) → Entry) : Prop :=
  if isPlain F lanes k then ∀ s d, plain s.mem k (k.args.map (value s.env)) = some d → Φ k s = some ⟨s.mem, fun i => if i = k.first then d else s.env i⟩
  else if isAssumed k then Meets (impl h lanes) D Φ k
  else ∀ s, Executes T Φ k s (E k s.env)

variable (h lanes)
/-- As `Reads`, for calls that are runs on memory; there are such calls. -/
def Runs (files : Ssa.Source) (D : Ideal) (main : String) (keep out : List Src) (inputs : List ℕ) (ι : ℕ → List ℕ) (Q : List (List ℕ) → Prop) : Prop :=
  ∃ t E, files.Tree F main t ∧ (∃ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), ∀ c ∈ t.calls, Really T Φ c D E) ∧
    ∀ Φ, (∀ c ∈ t.calls, Really T Φ c D E) → ∀ s : St (impl h lanes), s.Kept keep → (∀ k ∈ inputs, is F C.p lanes (s.env k) (ι k)) →
      ∃ vs s' r, eval Φ t s = some (vs, s') ∧ s'.Kept out ∧ List.Forall₂ s'.Has vs r ∧ Q r

/-- What is proved over contracts holds of runs on memory. -/
def OnMemory (files : Ssa.Source) : Prop :=
  ∀ main keep out inputs ι P (Q : C.Point) sh, Reads C files F (ideal C ((2 ^ (64 * F.words) : ℕ) : C.S) Q sh) main keep out inputs ι P →
    Runs h lanes T files (ideal C ((2 ^ (64 * F.words) : ℕ) : C.S) Q sh) main keep out inputs ι P

end NistP.GoSmall.Seam
