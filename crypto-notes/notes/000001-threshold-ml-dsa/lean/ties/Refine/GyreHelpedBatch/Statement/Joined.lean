import Refine.GyreHelpedBatch.Statement.Sound
import Refine.GyreHelpedBatch.Statement.Circuit
/-! # A passed batch on the translated code

`Sound`, `Follows` and `Prepares` joined. Each honest helper is made by `Helper::new` on `B` programs of `Attempts::for_key` and driven by
`round` on any messages under `2^32` bytes. The three events of `Sound` are read on the specification's states after the same
messages, and their chance is not bounded. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-- The program of a signing batch. -/
abbrev groupsInst := shows.Many.Insts.Gyre_helpedShowsProgram circuit.Attempts.Insts.Gyre_helpedShowsProgram
/-- What a helper is given: its view, programs, number, keys, task and seed, and then the messages. -/
structure Given where
  (view : shows.View) (parts : alloc.vec.Vec circuit.Attempts) (id : Usize) (keys : alloc.vec.Vec (Array U8 32#usize))
  (task seed : Array U8 32#usize) (msgs : List (Slice U8))
/-- Rounds in turn. -/
def rounds [Streams] (geo : pack.Geometry) : engine.Helper (shows.Many circuit.Attempts) → List (Slice U8) →
    Result (engine.Helper (shows.Many circuit.Attempts))
  | x, [] => ok x
  | x, b :: l => do let r ← x.round groupsInst geo b; rounds geo r.2 l
/-- The crate's helper after all messages. -/
def Given.drive [Streams] (s : Given) (geo : pack.Geometry) (p : key.Public) : Result (engine.Helper (shows.Many circuit.Attempts)) := do
  let m ← shows.Many.of circuit.Attempts.Insts.Gyre_helpedShowsProgram s.parts
  let x ← engine.Helper.new groupsInst geo s.id s.keys p.kid s.task s.seed m
  rounds geo x s.msgs
variable {g : Geometry} (P : Setting) (B : ℕ) (a : Fin g.M) (s : Given)
/-- It is helper `a`, with a key for each helper and `B` new programs. -/
def Given.Fits (p : key.Public) : Prop := s.id.val = a ∧ s.keys.val.length = g.M ∧ IsView g.κ s.view (helperPt a) ∧
  (∃ x, circuit.Attempts.for_key s.view p = ok x ∧ s.parts.val = List.replicate B x) ∧ ∀ b ∈ s.msgs, Small b.val
def Given.part : Part g (Fin B → Circuit.Out g.κ Fq) :=
  ⟨a, fun b => bytes (s.keys.val[b.val]!).val, P.kid, bytes s.task.val, bytes s.seed.val, sizes g.κ B,
    Circuit.groups (At g.κ (helperPt a)) B P.a.2⟩

/-- **The translated helpers pass only true batches.** Each run returns. Once one honest helper has passed, each honest helper
that has passed gives out its points of the outputs in the clear. -/
def Joined : Prop := Wide → ∀ g, Valid g → ∀ Ch : Finset (Fin g.M), #Ch ≤ g.h → ∀ (P : Setting) (B : ℕ), B < 2 ^ 32 →
  ∀ τ τ' : Fin g.M → ℕ → Fq, ∃ bad : List (Input g.κ) → Finset (Ext Fq), (∀ V, #(bad V) ≤ 2 ^ 25) ∧
    ∀ (X : Streams) O, Draws X O → ∀ geo, IsGeometry geo g → ∀ p, IsPublic p P → ∀ s : Fin g.M → Given,
      let w a := Given.part P B a (s a)
      let l a := (s a).msgs.map fun b => bytes b.val
      (∀ a ∉ Ch, Given.Fits B a (s a) p) → (∀ a ∉ Ch, (s a).drive geo p ⦃ _ => True ⦄) ∧
      ((∀ a ∉ Ch, (((w a).after O (l a)).held O (w a) 0).1 = τ a ∧ (((w a).after O (l a)).held O (w a) 1).1 = τ' a) →
        Authentic O Ch w l → ¬ Clash O Ch w l → ∀ x : Fin g.M → _, (∀ a ∉ Ch, (s a).drive geo p = ok (x a)) →
        ∀ j ∉ Ch, (x j).step = .Passed → (∀ V r, V ++ [.coin r] <+: ((w j).after O (l j)).view → r ∉ bad V) →
        ∃ o, TrueGroups (B := B) Ch P.a.2 τ o ∧ ∀ a ∉ Ch, (x a).step = .Passed → engine.Helper.impl.program groupsInst (x a) ⦃ r =>
          ∃ m ∈ r, List.Forall₂ (GivesOut P.kid) m.parts.val (ofFn (o a)) ⦄)
end Refine.GyreHelpedBatch
