import Gyre.Prf.Words.Statement
import Gyre.Prf.Main
import Quantum.Borrow.Proof.Core
/-! # From blocks to single words -/
noncomputable section
namespace Gyre.Prf.Words
open Common Classical Function Quantum Quantum.Lifting
variable {K X X' O : Type} {n : ℕ}
abbrev Gives (O : Type) {X : Type} : Empty ⊕ X → Type := Two (fun _ => Unit) fun _ => O

theorem lazy_words (μ : (c : Empty ⊕ X') → PMF (Gives O c)) (κ : PMF O) (hμ : ∀ x, μ (.inr x) = κ) : ∀ {n : ℕ} (e : Fin n → X'), Injective e →
    ∀ T : (c : Empty ⊕ X') → Option (Gives O c), (∀ i, T (.inr (e i)) = none) →
    lazy μ (each n fun i => (call (R := Gives O) (.inr (e i)) : Prog _ _ O)) T = each n fun _ => κ
  | 0, _, _, _, _ => rfl
  | n + 1, e, he, T, hT => by
    rw [each, each]
    refine (Common.lazy_ask_none (ν := μ) _ (hT 0)).trans ((congrArg (PMF.bind · _) (hμ _)).trans (congrArg κ.bind (funext fun a => ?_)))
    refine (Common.lazy_map (ν := μ) (fun v => (Fin.cons a v : Fin (n + 1) → O)) _ _).trans ?_
    rw [lazy_words μ κ hμ (fun i => e i.succ) (he.comp (Fin.succ_injective n)) _ fun i =>
      (@update_of_ne _ _ (_) _ _ (fun c => Fin.succ_ne_zero i (he (Sum.inr_injective c))) _ _).trans (hT _)]
    rfl
theorem plain_spelling (spot : X → Fin n → X') {o : Empty ⊕ X' → Bool} (x : X) (h : ∀ i, o (.inr (spot x i))) :
    Law.Plain o (spelling (O := O) spot (.inr x)) n := by
  have := Borrow.plain_each (o := o) (spot x) (fun y => (call (R := Gives O) (.inr y) : Prog _ _ O)) (fun i => ⟨h i, one_pos, fun _ => trivial⟩) id
  rwa [id_map] at this
theorem fix_words {β : Type} (g : X' → O) : ∀ {n : ℕ} (e : Fin n → X') (k : (Fin n → O) → Prog (Empty ⊕ X') (Gives O) β),
    fixSide g ((each n fun i => (call (R := Gives O) (.inr (e i)) : Prog _ _ O)) >>= k) = fixSide g (k fun i => g (e i))
  | 0, _, k => congrArg (fun v => fixSide g (k v)) (Subsingleton.elim _ _)
  | n + 1, e, k => by
    rw [each]
    show fixSide g (((each n fun i => (call (R := Gives O) (.inr (e i.succ)) : Prog _ _ O)) >>= fun v => pure (Fin.cons (g (e 0)) v)) >>= k) = _
    rw [LawfulMonad.bind_assoc, fix_words g (fun i => e i.succ), LawfulMonad.pure_bind]
    exact congrArg (fun v => fixSide g (k v)) (funext fun i => by cases i using Fin.cases <;> rfl)
theorem by_place [Fintype K] [Nonempty K] [Fintype O] [Nonempty O] (g : K → X' → O) (spot : X → Fin n → X') (D : Attacker Unit (Empty ⊕ X) (Gives (Fin n → O)) Prop)
    {k q d m : ℕ} (hs : Injective (uncurry spot)) (u : D.Caps (ownCalls _ _) k q d m) :
    let D' := D.inside ⟨Unit, fun i => pure (i, ()), fun c u => (·, u) <$> spelling (O := O) spot c, fun a _ => pure a⟩
    D'.Caps (ownCalls _ _) (k * n) q d (n * m) ∧
      - prf .closed (fun k x => pure fun i => g k (spot x i)) (D.shadow ()) = - prf .closed (fun k y => pure (g k y)) (D'.shadow ()) := by
  intro D'
  have e : (D.shadow ()).via (spelling spot) = D'.shadow () := (id_map _).symm.trans (Borrow.shadow_via (spelling spot) id D ())
  refine ⟨⟨u.1, fun i => Borrow.caps_via (spelling spot) id (a := ownCalls _ _) (fun c => ?_) (u.2 i) fun f v =>
    plain_served (fun c s hc => ⟨_, ?_, rfl⟩) v ()⟩, ?_⟩
  · rcases c with y | x; exacts [y.elim, by simpa using (plain_spelling spot x fun _ => rfl).calls]
  · rcases c with y | x; exacts [y.elim, plain_spelling spot x fun _ => rfl]
  rw [← Lift.tied, ← Lift.tied, ← e]
  refine congrArg₂ (· - ·) ?_ (congrArg _ (congrArg _ (funext fun key => ?_)))
  · rw [Prf.closed_random (fun y => y.elim), Prf.closed_random (fun y => y.elim), Prf.pr_aside, Prf.pr_aside]
    unfold Env.Pr
    rw [Env.law_random, Env.law_random]
    refine congrArg (fun l : PMF Prop => (l True).toReal) (blocks (fun c x => decide (∃ y i, x = .inr y ∧ c = .inr (spot y i))) ?_ _ n ?_ ?_ _).symm
    · intro c x x' h h'
      obtain ⟨y, i, rfl, a⟩ := of_decide_eq_true h; obtain ⟨y', i', rfl, b⟩ := of_decide_eq_true h'
      cases @hs (y, i) (y', i') (Sum.inr_injective (a.symm.trans b)); rfl
    · rintro (y | x); exacts [y.elim, plain_spelling spot x fun i => decide_eq_true ⟨x, i, rfl, rfl⟩]
    · rintro (y | x)
      · exact y.elim
      · exact (lazy_words _ (unif O) (fun _ => rfl) (spot x) (fun i i' h => by cases @hs (x, i) (x, i') h; rfl) _ fun _ => rfl).trans (Ladder.each_unif n)
  · generalize D.shadow () = P
    induction P with
    | ret a => rfl
    | draw l c ih => exact congrArg (Prog.draw l) (funext ih)
    | ask c f ih => rcases c with y | x; exacts [y.elim, (ih _).trans (fix_words (g key) (spot x) fun v => (f v).via (spelling spot)).symm]
theorem placed_injective : Injective (uncurry placed) := by
  rintro ⟨x, i⟩ ⟨x', i'⟩ h
  have := List.append_inj' h (by simp)
  have e := List.ofFn_injective this.2
  have e0 := congrArg Fin.val (congrFun e 0); have e1 := congrArg Fin.val (congrFun e 1)
  have e2 := congrArg Fin.val (congrFun e 2); have e3 := congrArg Fin.val (congrFun e 3)
  simp [Fin.val_ofNat] at e0 e1 e2 e3
  have := i.2; have := i'.2
  exact Prod.ext ‹_ ∧ _›.1 (Fin.ext (by dsimp only; omega))
end Gyre.Prf.Words
