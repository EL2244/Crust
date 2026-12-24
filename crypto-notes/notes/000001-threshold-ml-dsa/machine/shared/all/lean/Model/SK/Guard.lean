import Model.RO.Stmt2
namespace E2E.SK
open Skel Skel.Dist Classical E2E.RO
variable {K : Kem1}

theorem fair_step (cd : Codec) (S : Sys (BQ K) (BA K)) (h : List (BQ K × BA K)) (s : S.σ) (q : BQ K)
    (f : BA K × (List (BQ K × BA K) × S.σ) → Rat) (f' : BA K × S.σ → Rat) (hf : ∀ a l t, f (a, (l, t)) ≤ f' (a, t)) (hf' : ∀ r, 0 ≤ f' r) :
    (if Fair cd h q then (S.step s q).map fun r => (r.1, ((q, r.1) :: h, r.2)) else Dist.zero).E f ≤ (S.step s q).E f' := by
  by_cases c : Fair cd h q
  · rw [if_pos c, E_map]; exact E_mono _ fun r => hf _ _ _
  · rw [if_neg c, E_zero_dist]; exact E_nonneg _ hf'

theorem fair_le (cd : Codec) (S : Sys (BQ K) (BA K)) (T : BP K Bool) : (T.out (fair cd S)).Pr id ≤ (T.out S).Pr id := by
  simp only [Prog.out, Dist.Pr, E_map, E_bind, fair]
  refine E_mono _ fun s => ?_
  refine Prog.run_sim (σ := List (BQ K × BA K) × S.σ) (st := (fair cd S).step) (st' := S.step) (fun a b => a.2 = b) ?_ T ([], s) s rfl _ _
    (fun x t t' _ => Rat.le_refl) (fun _ => ind_nonneg _)
  intro a b q h f f' hf hf'
  subst h
  exact fair_step cd S a.1 a.2 q f f' (fun _ _ _ => hf _ _ _ rfl) hf'

theorem liftB_calls {α : Type} (T : Prog Bytes Y α) : Prog.Budget (BQ.isCall (K := K)) (liftB T) 0 := by
  induction T with
  | ret x => trivial
  | ask x k ih =>
    refine ⟨Nat.le_refl 0, fun a => ?_⟩
    cases a <;> first | exact ih _ | (intro b hb; exact b.elim)
  | coin d k ih => exact fun b _ => ih b
theorem onlyH_forged (exc : RWorld K → Key → Bytes → Prop) : OnlyH (rforged exc) := fun E o s => by
  unfold rforged; split
  · exact liftB_calls _
  · trivial
theorem onlyH_guessed : OnlyH (K := K) rguessed := fun _ _ _ => trivial
theorem onlyH_keyed : OnlyH (K := K) rkeyed := fun _ _ _ => trivial

theorem γ_nonneg {K : Kem} {δ γ : Rat} (G : K.Good δ γ) : 0 ≤ γ := by
  apply Classical.byContradiction; intro h
  have a : K.gen.mass ≤ 0 := by
    refine Rat.le_trans (E_mono_supp (g := fun _ => 0) fun x hx => ?_) (le_of_eq' (E_zero _))
    have b : (K.enc x.1).mass ≤ 0 := by
      refine Rat.le_trans (E_mono_supp (g := fun _ => 0) fun r _ => ?_) (le_of_eq' (E_zero _))
      exact absurd (Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (G.spread x hx r.1)) h
    rw [G.enc_mass] at b; exact b
  rw [G.gen_mass] at a; exact absurd a (by decide)

theorem env_le {f g : Env → Rat} {x : Rat} (hx : 0 ≤ x) (h : ∀ E, f E ≤ g E + x) : envLaw.E f ≤ envLaw.E g + x := by
  refine Rat.le_trans (E_mono _ h) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ hx fun _ _ => Rat.le_refl)

end E2E.SK
