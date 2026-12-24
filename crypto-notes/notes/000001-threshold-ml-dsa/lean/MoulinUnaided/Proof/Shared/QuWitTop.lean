import Moulin.Proof.Majority.Link.ComCoin
import MoulinUnaided.Layout.Placing
import MoulinUnaided.Proof.Shared.QuIdle
import MoulinUnaided.Proof.Whole.Coins.SourceTop
import MoulinUnaided.Statement.EngineShared
import MoulinUnaided.Whole.Leak
open MoulinUnaided.Layout
noncomputable section
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Whole.Draws MoulinUnaided.Whole.Draws.Quit
open Moulin.Engine
open _root_.Common (Game odds)
open Common.Hop (raise lower)
open Shared.Gauss.Core (leaves_any)
open Common.Hop (leaves_bind leaves_map)
set_option exponentiation.threshold 600
namespace MoulinUnaided.Whole.Draws.Quit
theorem twofold {ι I Q α : Type} [Fintype ι] {R : Q → Type} {Γ : Game I R α} {text : Marking ι Unit Γ → Prop} {o P y} {c : ℝ}
    (hm : ∃ m, text m) (hn : Fintype.card ι ≤ 2 ^ 100) (a : α) (hP : P fun _ => .ret a) (hy : 1.002 * y (fun _ => .ret a) < c) :
    Twofold text o P c y := by
  obtain ⟨m, hm⟩ := hm
  refine ⟨m, hm, fun B B' ι' _ _ _ _ _ K K' name h => ?_⟩
  obtain ⟨m', hm'⟩ := (counts _ _ _ _ (m.hashed K (exact B)) (marked o)).1 ι' name
  have f := full B' m' K' h (marked o) a
  refine ⟨m', hm', Moulin.Proof.Joint.quits a, ⟨le_rfl, exact_reads B, hn, f.1⟩, f, hP, ?_⟩
  show c + 1.002 * (y (fun _ => .ret a) + _ * _ * 0 + _ * _ * 0) < _
  linarith
end MoulinUnaided.Whole.Draws.Quit

namespace MoulinUnaided.Whole.Parts.Quit
open Moulin.Proof.Chain (toKey toSis)
open Moulin.Proof.Box (X)
attribute [local irreducible] crs Engine.Shared.trapdoors LatticeCommit.comKeys layoutOf placing
variable {G : Box.Setup} {α : Type} {last : α → State G → X Bool} {a : α}
theorem verdict_init (New) : Leaves (· = false) (verdict New (.found 0 0) (State.init (G := G))) := rfl
theorem leaked_init : Leaves (· = false) (leaked (.modQ 0 0) (State.init (G := G))) := by
  show decide _ = false
  simp [State.init]
variable (h0 : Leaves (· = false) (last a .init))
include h0
attribute [local irreducible] Layer.run
omit h0 in
theorem plant_le (h : G.coins ≤ 2 ^ 30) : ((G.coins : ℝ) + 1) * (256 / 2 ^ 431) ≤ 1 / 2 ^ 80 := by
  have h : (G.coins : ℝ) ≤ 2 ^ 30 := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right (add_le_add_left h 1) (by positivity)).trans (by norm_num)
end MoulinUnaided.Whole.Parts.Quit
