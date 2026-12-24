import AllLive.Proof.Plan.Box
import Common.Hops.Main
/-! # The table at 48 bytes, drawn whole or read by calls -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
variable {β : Type}

/-- The answers at 48 bytes laid over a table. -/
def laid (g : Table) (T : Bytes → Option Out) : Bytes → Option Out :=
  fun y => if y.length = 48 then some (g fun i => y.getD i 0) else T y
theorem lazy_laid (g : Table) (p : P β) (T : Bytes → Option Out) :
    lazy (fun _ => unif Out) (p.via (base (some g))) T = lazy (fun _ => unif Out) p (laid g T) := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask y k ih =>
    by_cases h : y.length = 48
    · have o : laid g T y = some (g fun i => y.getD i 0) := if_pos h
      rw [lazy_ask_some k o, ← ih]
      simp only [Prog.via, base, h, if_true]; rfl
    · have e : (Prog.ask y k).via (base (some g)) = .ask y fun r => (k r).via (base (some g)) := by
        simp only [Prog.via, base, h, if_false]; rfl
      have o : laid g T y = T y := if_neg h
      rw [e]
      cases hT : T y with
      | some v => rw [lazy_ask_some _ hT, lazy_ask_some k (o.trans hT), ih]
      | none =>
        rw [lazy_ask_none _ hT, lazy_ask_none k (o.trans hT)]
        refine congrArg _ (funext fun v => (ih v _).trans (congrArg _ (funext fun x => ?_)))
        by_cases hx : x = y
        · subst hx; simp [laid, h]
        · simp [laid, Function.update, hx]
theorem unif_any (i i' : Fintype β) (n n' : Nonempty β) : @unif β i n = @unif β i' n' := by rw [Subsingleton.elim i i']
/-- The table may be drawn first. -/
theorem whole (p : P β) : lazy (fun _ => unif Out) p (fun _ => none) =
    (unif Table).bind fun g => lazy (fun _ => unif Out) (p.via (base (some g))) fun _ => none := by
  refine (tables.2.2.2 Bytes Seed Out β List.ofFn p fun _ _ h => List.ofFn_injective h).trans ?_
  refine congrArg₂ PMF.bind (unif_any ..) (funext fun g => ?_)
  rw [lazy_laid]; refine congrArg (lazy _ p) (funext fun y => ?_)
  by_cases h : y.length = 48
  · have e : List.ofFn (fun i : Fin 48 => y.getD i 0) = y := List.ext_getElem (by rw [List.length_ofFn, h]) fun i h1 h2 => by
      simp only [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h2
    have x : ∃ f : Seed, List.ofFn f = y := ⟨_, e⟩
    rw [dif_pos x, laid, if_pos h, List.ofFn_injective (x.choose_spec.trans e.symm)]
  · rw [dif_neg fun ⟨f, e⟩ => h (e ▸ List.length_ofFn), laid, if_neg h]
end AllLive.Proof.Steps
