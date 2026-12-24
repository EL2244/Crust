import Gyre.Engine.Proof.Defs
import Gyre.Circuit.Main
/-! # The Gyre circuit meets what the engine needs -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset

theorem getD_ofFn {n : ℕ} (d : Fin n → Fq) : (fun k : Fin n => (List.ofFn d).getD k 0) = d := by
  funext k; simp
theorem finish_plain {S : Type} [AddCommGroup S] [Module Fq S] [One S] (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 S)
    (r : Ready S) (mu : Bytes) : PlainRounds (finish H A t s1 r mu) 2 3 := by
  refine ⟨rfl, by omega, fun o => ⟨rfl, by omega, fun o' => ?_⟩⟩
  show PlainRounds (ite _ _ _) 0 1
  split_ifs
  · exact ⟨rfl, by omega, fun _ => rfl⟩
  · rfl
theorem gyre_pub {S : Type} (r : Ready S) : gyre.pub r = List.ofFn r.d := by
  simp only [gyre]
theorem gyre_back (r : Ready Fq) : (fun k : Fin (6 * 256) => (gyre.pub r).getD k 0) = r.d := by rw [gyre_pub, getD_ofFn]
theorem gyre_redraw (A : Mat) (τ : Tape Fq) (δ : Circuit.Draw) : (prepare A (choose (Main.prepares A) (τ, δ)).1).run =
    ((prepare A τ).run.1, (prepare A τ).run.2.map fun r => δ.ready A fun k => (gyre.pub r).getD k 0) := 
  (choose_spec (Main.prepares A) τ δ).trans (congrArg (fun g : Ready Fq → Ready Fq => ((prepare A τ).run.1, (prepare A τ).run.2.map g))
    (funext fun r => congrArg (fun d => Circuit.Draw.ready A d δ) (gyre_back r).symm))
theorem gyre_pub_ready (A : Mat) (δ : Circuit.Draw) (r : Ready Fq) :
    gyre.pub (δ.ready A fun k => (gyre.pub r).getD k 0) = gyre.pub r := by
  rw [gyre_back, gyre_pub, gyre_pub]; exact congrArg List.ofFn rfl
def gyreGood : gyre.Good where
  map := Ready.map
  pub_map _ _ := rfl
  prepare_map S S' _ _ _ _ _ _ φ h := (Main.natural S S' φ h).2.2.1
  finish_map S S' _ _ _ _ _ _ φ h := (Main.natural S S' φ h).2.2.2
  joint_pos := by decide
  plain _ _ _ _ := finish_plain
  Draw := Circuit.Draw
  ready A d δ := δ.ready A fun k => d.getD k 0
  redraw A := choose (Main.prepares A)
  redraw_run A τ δ := gyre_redraw A τ δ
  pub_ready A _ δ r _ := gyre_pub_ready A δ r
end Gyre.Engine
