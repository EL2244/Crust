import Rime.Mldsa87.Proof.EndStopMove
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.Stopping
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn]

def Grows (σ σ' : Slots ρ T) : Prop := ∀ tk, σ tk ≠ none → σ' tk = σ tk
omit [Fintype Cn] [Nonempty Cn] in
theorem Tie.grow {σ σ' : Slots ρ T} {U U' : Tb ρ T Cn} (t : Tie σ U U') (g : Grows σ σ') : Tie σ' U U' := by
  have back (tk : Fin T) (e : σ' tk = none) : σ tk = none := by
    by_contra n; exact n ((g tk n).symm.trans e)
  refine ⟨t.1.trans (funext fun z => ?_), fun tk e o mu => t.2 tk (back tk e) o mu⟩
  cases z with
  | seed x =>
    obtain ⟨o, tk, mu⟩ := x
    by_cases h1 : o = none
    · subst h1
      by_cases h2 : σ tk = none
      · simp only [pull, if_true]
        rw [h2, (t.2 tk h2 none mu).1, (t.2 tk h2 (σ' tk) mu).1]
      · simp only [pull, if_true]; rw [g tk h2]
    · simp [pull, h1]
  | coins x =>
    obtain ⟨o, tk, mu⟩ := x
    by_cases h1 : o = none
    · subst h1
      by_cases h2 : σ tk = none
      · simp only [pull, if_true]
        rw [h2, (t.2 tk h2 none mu).2, (t.2 tk h2 (σ' tk) mu).2]
      · simp only [pull, if_true]; rw [g tk h2]
    · simp [pull, h1]
  | _ => rfl
omit [Fintype Cn] [Nonempty Cn] in
theorem tie_empty : Tie (ρ := ρ) (T := T) (Cn := Cn) (fun _ => none) (fun _ => none) (fun _ => none) := by
  refine ⟨funext fun z => ?_, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  cases z <;> simp [pull]
theorem lazy_route {σ : Slots ρ T} {p : X ρ T Cn Bool} (hp : Keygen.Asks (Allowed σ) p) {U U' : Tb ρ T Cn} (t : Tie σ U U') :
    lazy Cell.law p U = lazy Cell.law (p.via (route σ)) U' := by
  rw [lazy_eq_map, lazy_eq_map, PMF.map, PMF.map]
  exact route_bind σ hp (P := fun _ => True) (Keygen.leaves_mono (leaves_true p) fun _ _ => trivial) _ _
    (fun _ _ _ _ _ => rfl) U U' t
theorem on_route {S I Q β : Type} {R : Q → Type} (sl : S → Slots ρ T) (f : X ρ T Cn (I × S))
    (h : (x : Q) → S → X ρ T Cn (R x × S)) (l : β → S → X ρ T Cn Bool) (hf : Keygen.Asks (fun _ => False) f)
    (hf' : Leaves (fun r => sl r.2 = fun _ => none) f)
    (hh : ∀ x s, Keygen.Asks (Allowed (sl s)) (h x s) ∧ Leaves (fun r => Grows (sl s) (sl r.2)) (h x s))
    (hl : ∀ a s, Keygen.Asks (Allowed (sl s)) (l a s)) (A : I → Prog Q R β) :
    (Game.on Cell.law f h l).chance A =
      (Game.on Cell.law f (fun x s => (h x s).via (route (sl s))) fun a s => (l a s).via (route (sl s))).chance A := by
  have run (p : Prog Q R β) : ∀ s U U', Tie (sl s) U U' → lazy Cell.law (p.serve h s >>= fun r => l r.1 r.2) U =
      lazy Cell.law (p.serve (fun x s => (h x s).via (route (sl s))) s >>= fun r => (l r.1 r.2).via (route (sl r.2))) U' := by
    induction p with
    | ret a => exact fun s U U' t => lazy_route (hl a s) t
    | draw q k ih => exact fun s U U' t => congrArg q.bind (funext fun b => ih b s U U' t)
    | ask x k ih =>
      intro s U U' t
      refine ((congrArg (lazy Cell.law · U) (Law.bind_assoc (h x s) _ _)).trans (lazy_bind _ _ _)).trans
        (Eq.trans ?_ ((congrArg (lazy Cell.law · U') (Law.bind_assoc ((h x s).via (route (sl s))) _ _)).trans
          (lazy_bind _ _ _)).symm)
      exact route_bind (sl s) (hh x s).1 (hh x s).2 _ _ (fun r W W' g tW => ih r.1 r.2 W W' (tW.grow g)) U U' t
  rw [chance_on, chance_on, play, play, lazy_bind, lazy_bind]
  have e : f.via (route (fun _ => none)) = f := by
    clear hf'
    induction f with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hf b))
    | ask z k ih => exact hf.1.elim
  conv_rhs => rw [← e]
  have hf2 : Keygen.Asks (Allowed (ρ := ρ) (T := T) fun _ => none) f := by
    clear hf' e
    induction f with
    | ret a => trivial
    | draw q k ih => exact fun b => ih b (hf b)
    | ask z k ih => exact hf.1.elim
  exact congrArg (fun p : PMF Bool => (p true).toReal) (route_bind (fun _ => none) hf2 hf'
    (fun r => lazy Cell.law ((A r.1.1).serve h r.1.2 >>= fun r => l r.1 r.2) r.2)
    (fun r => lazy Cell.law ((A r.1.1).serve (fun x s => (h x s).via (route (sl s))) r.1.2 >>= fun r => (l r.1 r.2).via (route (sl r.2))) r.2)
    (fun r W W' e' tW => run (A r.1) r.2 W W' (e' ▸ tW)) _ _ tie_empty)
end Rime.Mldsa87.Ideal.Stopping
