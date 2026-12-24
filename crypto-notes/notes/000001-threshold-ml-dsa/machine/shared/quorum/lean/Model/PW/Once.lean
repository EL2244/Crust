import Model.PW.Stmt
import Model.PF2.LinkA
/-! Cells that are read once are fresh draws. -/
namespace E2E.PW
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
attribute [local instance] Semiring.natCast Ring.intCast

noncomputable def masked {J α : Type} (U : Nat × J → Prop) (κ : Nat × J → α) (b : Nat) (j : J) : Option α :=
  if U (b, j) then some (κ (b, j)) else none
theorem once_run {J α β : Type} [DecidableEq J] {d : Dist α} (a₀ : α) (ix : List J) (hd : d.mass = 1) (g : β → Rat) (hg : ∀ x, 0 ≤ g x)
    (T : Prog (CQ J) α β) : ∀ (l : List (Nat × J)) (U : Nat × J → Prop), (∀ x, U x → x ∈ l) →
    (prodF (fun _ => d) (fun _ => a₀) l).E (fun κ => (T.run (once d a₀ ix) (masked U κ)).E fun r => g r.1) ≤
      (T.run (fresh d a₀) ()).E fun r => g r.1 := by
  induction T with
  | ret a => intro l U _; simp only [run, E_pure]; exact E_le_const _ (hg a) fun _ _ => Rat.le_refl
  | coin c f ih => intro l U h; simp only [run, E_bind]; rw [E_comm]; exact E_mono _ fun b => ih b l U h
  | ask q f ih =>
    intro l U h
    cases q with
    | fill b =>
      simp only [run, once, fresh, E_bind, E_map, E_pure]
      refine Rat.le_trans (le_of_eq' ?_) (ih a₀ (ix.map (b, ·) ++ l) (fun x => if x.1 = b then x.2 ∈ ix else U x) fun x hx => ?_)
      · rw [PF.prodF_append, E_comm, ← PF.prodF_reindex (fun _ => d) (fun _ => a₀) (fun j : J => (b, j)) (fun _ _ e => (Prod.mk.inj e).2)]
        refine E_congr _ fun a => E_congr _ fun κ => ?_
        refine congrArg (fun s => (run (once d a₀ ix) (f a₀) s).E fun r => g r.1) (funext fun b' => funext fun j => ?_)
        by_cases c : b' = b
        · subst c
          rw [setAt_self]; unfold masked
          by_cases m : j ∈ ix
          · have : (b', j) ∈ ix.map (b', ·) := List.mem_map.2 ⟨j, m, rfl⟩
            simp only [m, this, if_true]
          · simp only [m, if_true, if_false]
        · have : (b', j) ∉ ix.map (b, ·) := fun m => by obtain ⟨_, _, e⟩ := List.mem_map.1 m; exact c (Prod.mk.inj e).1.symm
          rw [setAt_ne _ _ c]; unfold masked
          simp only [c, this, if_false]
      · split at hx
        · next e => exact List.mem_append_left _ (List.mem_map.2 ⟨x.2, hx, by rw [← e]⟩)
        · exact List.mem_append_right _ (h x hx)
    | read b j =>
      by_cases c : U (b, j)
      · rw [resample hd a₀ (h _ c)]
        simp only [run, fresh, E_bind, E_map]
        refine E_mono _ fun x => Rat.le_trans (le_of_eq' (E_congr _ fun κ => ?_)) (ih x l (fun y => U y ∧ y ≠ (b, j)) fun y hy => h y hy.1)
        have e : masked U (setAt κ (b, j) x) b j = some x := by unfold masked; rw [if_pos c, setAt_self]
        simp only [once, e, E_pure]
        refine congrArg (fun s => (run (once d a₀ ix) (f x) s).E fun r => g r.1) (funext fun b' => funext fun j' => ?_)
        by_cases z : (b', j') = (b, j)
        · cases z; rw [setAt_self, setAt_self]; unfold masked; rw [if_neg fun y => y.2 rfl]
        · have q : masked U (setAt κ (b, j) x) b' j' = masked (fun y => U y ∧ y ≠ (b, j)) κ b' j' := by
            unfold masked; rw [setAt_ne _ _ z]; simp only [ne_eq, z, not_false_eq_true, and_true]
          by_cases w : b' = b
          · subst w; rw [setAt_self, setAt_ne _ _ fun y => z (by rw [y])]; exact q
          · rw [setAt_ne _ _ w]; exact q
      · have e : ∀ κ : Nat × J → α, masked U κ b j = none := fun κ => if_neg c
        refine Rat.le_trans (le_of_eq' ?_) (E_nonneg _ fun r => hg r.1)
        simp only [run, once, e, E_bind, E_zero_dist, E_zero]
theorem onceLe : StOnce := fun J α β _ d a₀ ix hd _ T g hg => by
  have := once_run a₀ ix hd g hg T [] (fun _ => False) fun _ h => h.elim
  rw [prodF, E_pure] at this
  have e : masked (fun _ : Nat × J => False) (fun _ => a₀) = fun _ _ => none := funext fun _ => funext fun _ => if_neg id
  rwa [e] at this

end E2E.PW
