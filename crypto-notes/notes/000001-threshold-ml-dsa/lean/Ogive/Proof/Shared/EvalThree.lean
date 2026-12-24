import Ogive.Proof.Shared.Eval
import Ogive.Statement.Three.Game
/-! # Three signers: steps with no draw, and their values at fixed tables -/
noncomputable section
namespace Ogive.Three
open Classical Finset Function Common Common.Hop
variable {Γ : Setting} {α β : Type} (g : Table .three Γ) (pid : Hash) (S : Seats Γ) (x : Named Γ) (A : Mat) (t : Vec 6 Fq) (s : Γ.Party → Pair)
  (i : Γ.Party) (k : Keeper Γ)

theorem noDraw_own [Zero α] {p : Fin 3} {y : Fin 3 → Code Γ α} (h : ∀ c, NoDraw (y c)) : NoDraw (own p y) := noDraw_each fun _ => noDraw_ite trivial (h _)
theorem noDraw_staged [Zero α] {l : List β} {y : Fin 64 → β → Code Γ α} (h : ∀ m b, NoDraw (y m b)) : NoDraw (staged l y) :=
  noDraw_each fun _ => noDraw_elim trivial fun _ => h _ _
theorem noDraw_mask (n c) : NoDraw (mask pid S x n c) := noDraw_ite (noDraw_F _) trivial
theorem noDraw_loose (n c) : NoDraw (loose pid S x n c) := noDraw_ite (noDraw_F _) trivial
theorem noDraw_piece (n c) : NoDraw (piece pid S x n c) := noDraw_ite (noDraw_bind (noDraw_F _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_mask _ _ _ _ _)
  fun _ => noDraw_bind (noDraw_loose _ _ _ _ _) fun _ => noDraw_bind (noDraw_loose _ _ _ _ _) fun _ => trivial) (noDraw_loose _ _ _ _ _)
theorem noDraw_list (pk r) : NoDraw (list k pk r).run := noDraw_optionBind (Ogive.noDraw_list _ _ _ _ _) fun ⟨_, _, _⟩ =>
  noDraw_optionBind (noDraw_up (noDraw_own fun _ => noDraw_halfOf _ _ _ _ _)) fun _ => trivial
theorem noDraw_count (y ch c) : NoDraw (count A s S y ch c) := noDraw_bind (noDraw_nonce _ _ _ _ _ _) fun _ => noDraw_bind (noDraw_stream _ _ _ _) fun _ => trivial
theorem noDraw_pieces (P : Pool Γ) (st) : NoDraw (pieces pid P st) := noDraw_own fun _ => noDraw_staged fun _ _ => noDraw_piece _ _ _ _ _
theorem noDraw_claim (P : Pool Γ) (d st told claimed n) : NoDraw (claim pid P d st told claimed n).run :=
  noDraw_optionBind (noDraw_test _) fun _ => noDraw_optionBind (noDraw_up (noDraw_pieces _ _ _)) fun _ => noDraw_up (noDraw_H _)
theorem noDraw_enter (d₁ l) (P : Pool Γ) (r) : NoDraw (enter d₁ l P r).run := by
  cases r with
  | first n kit coin =>
    simp only [enter]; split
    · exact noDraw_optionBind (noDraw_up (noDraw_own fun _ => noDraw_halves _ _ _ _)) fun _ => noDraw_optionBind (noDraw_test _) fun _ =>
        noDraw_optionBind (noDraw_up (noDraw_H _)) fun _ => trivial
    · trivial
  | later n kit told =>
    simp only [enter]; split
    · exact noDraw_optionBind (noDraw_claim _ _ _ _ _ _ _) fun _ => trivial
    · trivial
  | release n told => trivial
theorem noDraw_veils (P : Pool Γ) (d₂ places kit c) : NoDraw (veils pid P d₂ places kit c) := noDraw_staged fun _ _ => noDraw_stream _ _ _ _
theorem noDraw_score (d₁ r) : NoDraw (score A t s k d₁ r) :=
  noDraw_orElse <| noDraw_optionBind (noDraw_need _) fun _ => noDraw_optionBind (noDraw_need _) fun _ => noDraw_optionBind (noDraw_enter _ _ _ _)
    fun ⟨_, _, _, _, _, _⟩ => noDraw_optionBind (noDraw_test _) fun _ => noDraw_up <| noDraw_bind (noDraw_H _) fun _ =>
    noDraw_bind (noDraw_picks _ _ _ _ _ _ _) fun _ => noDraw_bind (noDraw_H _) fun _ =>
    noDraw_bind (noDraw_own fun _ => noDraw_staged fun _ _ => noDraw_bind (noDraw_mask _ _ _ _ _) fun _ => noDraw_bind (noDraw_count _ _ _ _ _ _) fun _ => trivial)
    fun _ => noDraw_bind (noDraw_own fun _ => noDraw_stream _ _ _ _) fun _ => noDraw_bind (noDraw_veils _ _ _ _ _ _) fun _ =>
    noDraw_bind (noDraw_veils _ _ _ _ _ _) fun _ => noDraw_bind (noDraw_pieces _ _ _) fun _ => trivial
theorem noDraw_sealOf (p lb) : NoDraw (sealOf S p lb) := noDraw_bind (noDraw_F _) fun _ => noDraw_bind (noDraw_F _) fun _ => trivial
theorem noDraw_covered (p lb) : NoDraw (covered pid S p lb) :=
  noDraw_each fun _ => noDraw_ite trivial (noDraw_bind (noDraw_F _) fun _ => noDraw_bind (noDraw_stream _ _ _ _) fun _ => trivial)
theorem noDraw_release (d₁ n told) : NoDraw (release A s i k d₁ n told) := by
  refine noDraw_orElse <| noDraw_optionBind (noDraw_need _) fun _ => noDraw_optionBind (noDraw_need _) fun _ => ?_
  split
  · exact noDraw_optionBind (noDraw_test _) fun _ => noDraw_optionBind (noDraw_need _) fun ⟨_, _, _⟩ => noDraw_optionBind (noDraw_claim _ _ _ _ _ _ _) fun _ =>
      noDraw_up <| noDraw_bind (noDraw_H _) fun _ => noDraw_bind (noDraw_H _) fun _ => noDraw_bind (noDraw_sealOf _ _ _) fun _ =>
      noDraw_bind (noDraw_own fun _ => noDraw_map _ (noDraw_nonce _ _ _ _ _ _)) fun _ => noDraw_bind (noDraw_F _) fun _ => noDraw_bind (noDraw_H _) fun _ =>
      noDraw_bind (noDraw_H _) fun _ => noDraw_bind (noDraw_covered _ _ _ _) fun _ => trivial
  · trivial

/-! ## Values -/
theorem eval_own [Zero α] (p : Fin 3) (y : Fin 3 → Code Γ α) : eval g (own p y) = fun c => if c = p + 1 then 0 else eval g (y c) := by
  simp only [own, eval_each, eval_ite, eval_pure]
theorem eval_staged [Zero α] (l : List β) (y : Fin 64 → β → Code Γ α) : eval g (staged l y) = fun m => l[m.val]?.elim 0 fun b => eval g (y m b) := by
  simp only [staged, eval_each, eval_elim, eval_pure]
end Ogive.Three
