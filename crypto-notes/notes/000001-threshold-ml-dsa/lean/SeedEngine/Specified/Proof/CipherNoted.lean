import SeedEngine.Specified.Proof.CipherBase
import SeedEngine.Keyed.Proof.EachKey
import SeedEngine.Keyed.Proof.KeepsCount
/-! A table of the answers of a random oracle changes no chance and adds no call. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Keyed
variable {O L N K α : Type} {RO : O → Type} {Y : L → Type}

theorem noted_calls {o : O ⊕ L → Bool} {D : Prog (O ⊕ L) (Two RO Y) α} {n : ℕ} (h : D.Calls o n) : (noted D).Calls o n := by
  refine (Nat.one_mul n ▸ Prog.Calls.serve (k := 1) (fun x s => ?_) h _).map
  rcases x with y | l
  · simp only [noting]
    split
    · trivial
    · exact ((Prog.Calls.call _).mono (by simp)).map
  · exact ((Prog.Calls.call _).mono (by simp)).map

variable [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [Fintype N] (F : K → (l : L) → Y l) (key : L → N) (S : Finset N)
  (ν : (y : O) → PMF (RO y))

theorem lazy_noting (k : N → K) (D : Prog (O ⊕ L) (Two RO Y) α) (u T : (y : O) → Option (RO y)) (t : (l : L) → Option (Y l))
    (hu : ∀ y v, u y = some v → T y = some v) :
    lazy ν ((fun r => r.1.1) <$> (D.serve noting u).serve (mixing F key S k) t) T =
      lazy ν (Prod.fst <$> D.serve (mixing F key S k) t) T := by
  induction D using Prog.induction_do generalizing u T t with
  | hp a => rfl
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, map_bind]
    exact congrArg l.bind (funext fun b => ih b u T t hu)
  | hc x f ih =>
    rcases x with y | l
    · rcases e : u y with _ | v
      · simp only [serve_seq, serve_call, noting, e, serve_map, mixing, bind_map_left, map_bind]
        show lazy ν (.ask y _) T = lazy ν (.ask y _) T
        rcases e' : T y with _ | w <;> simp only [lazy, e']
        · refine congrArg (ν y).bind (funext fun v => ih v _ _ t fun z w hz => ?_)
          by_cases a : z = y
          · subst a; simpa using hz
          · rw [update_of_ne a] at hz ⊢; exact hu z w hz
        · refine ih w _ _ t fun z w' hz => ?_
          by_cases a : z = y
          · subst a; rw [update_self] at hz; exact e'.trans hz
          · rw [update_of_ne a] at hz; exact hu z w' hz
      · simp only [serve_seq, serve_call, noting, e, pure_bind, mixing, bind_map_left, map_bind]
        show _ = lazy ν (.ask y _) T
        simp only [lazy, hu y v e]
        exact ih v u T t hu
    · simp only [serve_seq, serve_call, noting, serve_map, mixing, bind_map_left, map_bind]
      split_ifs
      · unfold fetch
        cases t l with
        | some v => exact ih v u T t hu
        | none => exact congrArg (unif (Y l)).bind (funext fun v => ih v u T _ hu)
      · exact ih _ u T t hu

variable [Fintype K] [Nonempty K]

theorem mixed_noted (D : Prog (O ⊕ L) (Two RO Y) Prop) :
    (Env.random ν).Pr (mixed F key S (noted D)) = (Env.random ν).Pr (mixed F key S D) := by
  simp only [Env.Pr, mixed, Env.law_sample_seq, Env.law_random, noted, serve_map, Functor.map_map]
  congr 3
  funext k
  exact lazy_noting F key S ν k D _ _ _ nofun

/-- The terms of the solvers with the table sum to those of the solvers without it. -/
theorem terms_noted (D : Prog (O ⊕ L) (Two RO Y) Prop) :
    ∑ a ∈ S, prf (Env.random ν) F (toKey F key ∅ S a (noted D)) = ∑ a ∈ S, prf (Env.random ν) F (toKey F key ∅ S a D) := by
  have a := Keyed.Proof.eachKey _ _ _ _ _ _ (Env.random ν) F key ∅ S (noted D) (empty_subset _)
  have b := Keyed.Proof.eachKey _ _ _ _ _ _ (Env.random ν) F key ∅ S D (empty_subset _)
  rw [sdiff_empty] at a b
  rw [← a, ← b, mixed_noted, mixed_noted]

end SeedEngine.Specified.Proof
