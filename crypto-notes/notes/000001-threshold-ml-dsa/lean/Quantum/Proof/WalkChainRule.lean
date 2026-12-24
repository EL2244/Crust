import Quantum.Proof.WalkTree
import Quantum.Proof.WalkMarked
import Quantum.Proof.WalkChain
import Quantum.Proof.WalkClosed
import Quantum.Proof.WalkValues
import Quantum.Proof.WalkChainRuleCut
import Common.Oracle
import Common.Prog
/-! # The rules HashChain and HashChain with a closed part for quantum adversaries -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Quantum Compressed
open scoped ENNReal
variable {X V A α : Type} {Y : X → Type} {S : Regs}

/-- The steps that both rules share: a bound on the finite runs of each cut game bounds the chance in the game. -/
theorem Linked.of_runs {Q W X Y T : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] (A : Attacker Unit Q R α)
    {o k : Q → Bool} {q d h n m : ℕ} {z : HashChain.Sizes} (hA : A.Meets (fun x => o x && k x) (Marked o k) q d h)
    {Γ : HashChain.Game W X Y T} (hΓ : Γ.Ok z) (H : W → Relay R fun _ : Probe X => Y) (a : W → Probe X → Bool)
    (ha : ∀ w c, a w c → c matches .ask _) (op : W → X → Prop) (ho : ∀ w c, a w c → op w c.point)
    (hH : ∀ w, (H w).Fits o (a w) (fun _ => true) (A.shadow ()) 1 n ∧
      (H w).Fits o (a w) (fun c => (Γ.part w c.point).isSome) (A.shadow ()) 1 m ∧
      ∀ x s, o x → ¬ k x → Law.Calls (fun _ => true) ((H w).answer x s) 0)
    (e : ℝ) (he : 0 ≤ e)
    (hr : ∀ w (F : Finset X) (B : Type) [Fintype B] (r : Run B F Y) (ψ : B → ℂ), ∑ b, ‖ψ b‖ ^ 2 ≤ 1 →
      r.Sound (fun c => op w c.1) → r.Fit (fun c => (Γ.part w c.1).isSome) (start ψ) (q + h) (d + h) n m →
      r.chance ψ (fun D => (Linked.cutGame Γ w F).Wins () (entries D)) ≤ e) :
    HashChain.chance Γ (fun w => (fun _ => ()) <$> (H w).run (A.shadow ())) ≤ e := by
  refine Linked.chance_le Γ H o _ e he fun w => ?_
  have : Nonempty α := Linked.nonempty_out (H w) (A.shadow ())
  obtain ⟨h1, h2, h0⟩ := hH w
  refine marked_trees (Y := fun _ => Y) A (H w) o (fun x => o x && k x) (Marked o k) (a w)
    (fun x => (Γ.part w x).isSome) 1 1 q d h n m (ha w) hA (fun _ hf => hf.1)
    (fun x s hx hk => h0 x s hx fun hk' => hk (by simp [hx, hk']))
    (fun f s v ⟨⟨_, u⟩, c⟩ => Linked.plain_marked (H w) h1.1 h0 s v u c) h1 h2 _ _ _ fun t C => ?_
  refine tree_le C _ (fun _ => Set.toFinite _) _ (Linked.part_mono Γ w) (op w) (fun c => ho w c.1) e
    (fun F => ⟨Y, inferInstance, inferInstance, fun _ v => v, fun _ _ => PMF.map_id _, fun B _ r ψ hψ hs hf => ?_⟩) _ hA.1
  refine (Linked.chance_mono (Linked.wins_cut hΓ w F) r ψ).trans (hr w F B r ψ hψ hs ?_)
  simpa only [Nat.mul_one, Nat.add_one_sub_one, Nat.one_mul] using hf
theorem linkRule : HashChainRule := by
  intro Q α R A o k q d h z n m ε hA hε hz W X Y T _ _ Γ H hΓ hH
  refine Linked.of_runs A hA hΓ H (fun _ c => c matches .ask _) (fun _ _ e => e) (fun _ _ => True) (fun _ _ _ => trivial)
    hH _ (sq_nonneg _) fun w F B _ r ψ hψ hs hf => ?_
  have := link_run r ψ (Linked.cutGame Γ w F) z ε (Linked.cut_ok hΓ w F) hε hz hψ hs hf
  rw [link_eq] at this
  exact_mod_cast this
theorem closedRule : ClosedChainRule := by
  intro Q α R A o k q d h ν n m γ ε hA hε W X Y T _ _ Γ H hΓ hn hH
  refine Linked.of_runs A hA hΓ H (fun w c => c matches .ask _ && (Γ.part w c.point).isNone)
    (fun _ _ e => (Bool.and_eq_true_iff.1 e).1) (fun w x => (Γ.part w x).isNone)
    (fun _ _ e => (Bool.and_eq_true_iff.1 e).2) hH _ (sq_nonneg _) fun w F B _ r ψ hψ hs hf => ?_
  have := closed_run r ψ (Linked.cutGame Γ w F) ν γ ε (Linked.cut_ok hΓ w F) hε (fun x => hn w x.1) hψ hs hf
  rw [closed_eq] at this
  exact_mod_cast this
end Common.Walk
