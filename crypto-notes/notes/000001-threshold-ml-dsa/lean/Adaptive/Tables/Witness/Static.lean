import Adaptive.Tables.Proof.Static
import Adaptive.Tables.Witness.Examples
/-! # The linear form on small boxes -/
noncomputable section
namespace Adaptive.Tables.Witness
open Classical Common Box
open Quantum.Textbook (pr)
open scoped ENNReal

abbrev table {b : Bool} (H : Finset Unit) (A : (toy b).Player None Prop) : ℝ := pr (Env.closed.law ((opened H Prop).run A.shadow ())) id
/-- If the ciphertext shows a secret of H, the gap is 15/16 with no failure, and the search term is 1/1024. So the bound
fails without the advantage. -/
def Needed : Prop := (toy true).Apart ∧ Fits (reader true) 0 0 1 ∧ (toy true).fails = 0 ∧
  intact (M := toy true) {()} .closed (reader true) id = 1 ∧ table {()} (reader true) = 1 / 16
/-- Outside H the same secret costs nothing, since the table game exposes it at the start. -/
def Free : Prop := intact (M := toy true) ∅ .closed (reader true) id = 1 ∧ table ∅ (reader true) = 1
/-- A win after an exposure in H does not count. -/
def Void : Prop := chance State.point .closed late id = 1 ∧ intact (M := toy false) {()} .closed late id = 0
def StaticClaim : Prop := Needed ∧ Free ∧ Void

theorem twice {Z : Type} (a : Z) : Env.closed.law (aside (V := None) (fun _ : Z => unif (Fin 16))
    (.ask (.inr a) fun y => .ask (.inr a) fun y' => .ret ((some y : Option (Fin 16)) = some y'))) True = 1 := by
  rw [← mean_ind_true]; exact (two_reads a a).trans (if_pos rfl)
theorem read_intact (H : Finset Unit) : intact (M := toy true) H .closed (reader true) id = 1 := by
  rw [intact_eq, mean_congr (g' := fun _ => 1) _ fun z _ => ?_, mean_const, ENNReal.toReal_one]
  refine Eq.trans (congrArg (fun p => Env.closed.law (aside _ p) True) ?_) (twice ((fun _ => z.2 () : Fin 1 → Fin 1024), ()))
  simp [reader, agree, Quantum.Attacker.shadow, Quantum.Tree.shadow, Prog.serve, host, State.Allows, Prog.bind, bind, won, State.Intact,
    start, deal, pure]
  exact ⟨rfl, rfl⟩
theorem statics : StaticClaim := by
  refine ⟨⟨fun _ _ _ _ _ _ _ => rfl, shown.1, shown.2.1, read_intact _, ?_⟩, ⟨read_intact _, ?_⟩, exposed.2.1, ?_⟩
  · rw [← read_entry true, table, show opened (M := toy true) (RG := None) {()} Prop = game State.entry Prop by
      simp only [opened, game]; congr; funext _; congr; funext z; simp [deal]]; rfl
  · rw [table, opened_eq, mean_congr (g' := fun _ => 1) _ fun z _ => ?_, mean_const, ENNReal.toReal_one]
    refine Eq.trans (congrArg (fun p => Env.closed.law (aside _ p) True) ?_) (twice ((fun _ => .inl () : Fin 1 → Unit ⊕ Fin 1024), ()))
    simp [reader, agree, Quantum.Attacker.shadow, Quantum.Tree.shadow, Prog.serve, host, State.Allows, Prog.bind, bind, pure]
    rw [entry_str _ _ _ (.inl ()) fun j => by
      dsimp only [State.symbol]; unfold pickOne; rw [dif_pos ⟨(), trivial, trivial, rfl⟩]; rfl]
    exact ⟨rfl, rfl⟩
  · rw [intact_eq, mean_congr (g' := fun _ => 0) _ fun z _ => ?_, mean_const, ENNReal.toReal_zero]
    rw [endOf_eq]
    refine (mean_congr _ fun e _ => (mean_ind_eq_zero ..).2 fun r m w => w.2 () (Finset.mem_singleton_self _) ?_).trans (mean_const ..)
    refine lawWith_serve_inv (Inv := fun (s : (toy false).State) _ => () ∈ s.seen) (fun c s t h y hy => ?_)
      ((agree false (z.2 ())).shadow (Quantum.Wit.first 1)) (s := { start z with seen := insert () ∅ }) (Set.mem_insert ..) r m
    exact (lawWith_leaves (host_keeps _ _ _ c s) t y hy).2.2.2 h
end Adaptive.Tables.Witness
