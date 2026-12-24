import Graupel.Keygen.Quantum.Proof.Early.Flat
import Common.Hops.Main
import Graupel.Keygen.Quantum.Proof.Early.Plan
/-! # The compiler on cells that return values, and on cells that return finite strings -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Early
open Classical Common MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open Moulin.Engine (Setup Face Crs distM)
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G}

variable (α F Γ) in
def wide (L : Limits) : Layer (F.I × Crs G) (Asking F Γ) α (F.I × Crs (naming L G).N) (Moulin.Engine.Move.Reply (F := F)) α where
  σ := (compiler α F Γ L).σ
  Z := Lifted.Cell Γ.plan
  V := Lifted.Cell.Ans
  ν := Lifted.Cell.law
  first x := let s := (naming L G).str x.2 ⟨.make L.first⟩
    pure ((x.1, s), x.2, Program.Fixed.desk L s.W, fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
  host x u := (fun r => (r.1.1, u.1, r.1.2, r.2)) <$>
    (wiring L ((naming L G).str u.1 ⟨.make L.first⟩).W x u.2.1).serve (compiling L u.1) u.2.2
  last a _ := pure a
theorem host_wide (L : Limits) (x u) : (compiler α F Γ L).host x u = written ((wide α F Γ L).host x u) := rfl

section
variable {p : Below F Γ β} {c : Moulin.Engine.Move F ⊕ Lifted.Cell Γ.plan → Bool} {o : Moulin.Engine.Move F → Bool} {n k : ℕ}
theorem spends_written {P : β → ℕ → Prop} (u : Law.Spends c p n P) : Law.Spends c (written p) n P := by
  induction p generalizing n with
  | ret => exact u
  | draw l g ih => exact fun b hb => ih b (u b hb)
  | ask x g ih => rcases x with x | x <;> exact ⟨u.1, fun r => ih _ (u.2 _)⟩
theorem calls_written (u : p.Calls c n) : (written p).Calls c n := by
  induction p generalizing n with
  | ret => exact u
  | draw l g ih => exact fun b => ih b (u b)
  | ask x g ih => rcases x with x | x <;> exact ⟨u.1, fun r => ih _ (u.2 _)⟩
theorem leans_written (u : Leans o p n) : Leans o (written p) n := by
  induction p generalizing n with
  | ret => trivial
  | draw => exact u.elim
  | ask x g ih =>
    rcases x with x | x
    · exact ⟨u.1, fun r => let ⟨b, e⟩ := u.2 r; ⟨b, show written (g r) = _ by rw [e]; rfl⟩⟩
    · exact ⟨u.1, fun r => ih _ (u.2 _)⟩
theorem weigh_written (u : Hop.Weigh o k p n) : Hop.Weigh o k (written p) n := by
  induction p generalizing n with
  | ret => trivial
  | draw => exact u.elim
  | ask x g ih => rcases x with x | x; exacts [⟨u.1, u.2.1, fun r => ih _ (u.2.2 _)⟩, ⟨u.1, fun r => ih _ (u.2 _)⟩]
theorem fix_written (f : (z : Lifted.Cell Γ.plan) → Raw z) (p : Below F Γ β) :
    _root_.Quantum.fixSide f (written p) = _root_.Quantum.fixSide (fun z => Raw.value z (f z)) p := by
  induction p with
  | ret => rfl
  | draw l g ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x g ih => rcases x with x | x; exacts [congrArg (Prog.ask x) (funext ih), ih _]
end
variable {L : Limits} {o : Move F Γ ⊕ Small Γ → Bool} {o' : Moulin.Engine.Move F → Bool}
theorem passes_of_wide {k w m} (u : Passes (wide α F Γ L) o o' k w m) : Passes (compiler α F Γ L) o o' k w m := by
  have steps {c w} : (∃ B, (wide α F Γ L).Steps o c B w) → ∃ B, (compiler α F Γ L).Steps o c B w := fun ⟨B, a⟩ =>
    ⟨B, a.first, fun x s hx hs => spends_written (a.host x s hx hs), a.last⟩
  refine ⟨fun x s hx => ?_, steps u.calls, steps u.sends⟩
  obtain ⟨f, a, e⟩ := u.marked x s hx
  exact ⟨written f, leans_written a, by rw [host_wide, e]; exact via_map ..⟩
theorem profile_of_wide {c} (u : (wide α F Γ L).Profile o o' c) : (compiler α F Γ L).Profile o o' c := fun x s hx =>
  let ⟨f, e, a⟩ := u x s hx; ⟨written f, by rw [host_wide, e]; exact via_map .., fun k => weigh_written (a k)⟩

theorem each_unif {β γ : Type} [Fintype β] [Nonempty β] (n : ℕ) (f : β → γ) :
    (each n fun _ => (unif β).map f) = (unif (Fin n → β)).map fun v i => f (v i) := by rw [unif_pi, Ladder.each_map]
attribute [local irreducible] each distM PMF.bind PMF.map in
theorem grid_law : (unif Grid).map Grid.matrices = each 128 fun _ => matrix := by
  have e : distM 0 (Moulin.Engine.below Moulin.Engine.Q0) = (unif (Fin (Moulin.Engine.Q0 - 1 + 1))).map fun i => (i.val : ℤ) := by
    with_unfolding_all rfl
  rw [matrix, distM_alike, distM_alike, Moulin.Engine.elt, distM_map, distM_all]
  simp only [e]
  rw [each_unif, PMF.map_comp, each_unif, each_unif, each_unif]
  refine congrArg (PMF.map · _) (funext fun y => funext fun a => funext fun b => funext fun c => ?_)
  exact congrArg (Moulin.Engine.poly 16) (funext fun i => rfl)
theorem raw_law (z : Lifted.Cell Γ.plan) : (Raw.law z).map (Raw.value z) = Lifted.Cell.law z := by
  cases z; exacts [PMF.map_id _, PMF.map_id _, PMF.map_id _, grid_law]
end Graupel.Keygen.Quantum.Early
