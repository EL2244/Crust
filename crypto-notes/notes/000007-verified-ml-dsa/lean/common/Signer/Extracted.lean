import Params
import Signer.Uses
import Pins.Idle
import Leaky.RedDef
/-! What the solvers hand out is computed from the forgery. -/
namespace MlDsa.Signer
open Skel Skel.Dist Classical
attribute [local irreducible] maskLaw passLaw Problems.unifT Problems.tab Problems.sigW1
theorem extracted : ∀ E M t,
  (∀ g r, (only g r).2 = r.1.2) ∧
  (∀ ρ r, Cover.Rets (fun x => x.z = Problems.sigFlat r.1.2.2.nat ∧ Problems.sigW1 E ⟨ρ, t⟩ r.1.2.2.nat = some x.w1) (claim E ⟨ρ, t⟩ r)) ∧
  (∀ O r, Gives O (free E M t r) (decide (look r.2.ov (solPt r.1) = none ∧ r.1.Ok M t (E.chal (O (solPt r.1)))))) ∧
  (∀ r, gap E M t r = (fun _ => 0) ∨ ∃ e ∈ r.2, ∀ n < Params.cols, gap E M t r n = r.1.z n - e.2.getD n 0) ∧
  ∀ l, (∀ p, Cover.Rets (·.2 = l) (simStep M E.chal t l (.inl p))) ∧ ∀ q (σ : Type) (st : Step σ XQ Problems.Y) s (f : List (List Int) → Rat),
    ((simStep M E.chal t l (.inr q)).run st s).E (fun r => f (r.1.2.map (·.2))) =
      (passLaw q.b).E fun z => f (Problems.tab Params.cols z :: l.map (·.2)) := fun E M t => by
  refine ⟨fun _ _ => rfl, fun ρ r => ?_, fun O r => ?_, fun r => ?_, fun l => ⟨fun p => Cover.rets_map _ fun _ => rfl, fun q σ st s f => ?_⟩⟩
  · unfold claim
    split
    · next h => exact Cover.rets_map _ fun _ => ⟨rfl, h⟩
    · exact Cover.rets_fail _
  · unfold free
    cases look r.2.ov (solPt r.1) <;> simp [Gives]
  · unfold gap
    cases h : r.2.find? fun e => hpt (e.1.1.μ ++ e.1.2.w1) = solPt r.1 with
    | some e => exact .inr ⟨e, List.mem_of_find?_eq_some h, fun n hn => if_pos hn⟩
    | none => exact .inl rfl
  · have m : maskLaw.mass = 1 := by
      unfold maskLaw
      exact Problems.PF.draws_mass ((Problems.PF.mass_map _ _).trans (Problems.PF.unifNat_mass (by decide))) _ _
    simp only [simStep, simView, Prog.run, E_bind, E_map, E_pure, List.map_cons, Problems.PF.E_one m,
      Problems.PF.E_one (Problems.PF.unifT_mass (α := Problems.Y))]
    rfl
section
open Cover Pins
variable {P : Octets → Prop}
theorem claim_z (E k) (r : Forgery × Top) (h : P r.1.2.2) : Rets (fun x => ∃ σ, P σ ∧ x.z = Problems.sigFlat σ.nat) (claim E k r) := by
  unfold claim
  split
  · exact rets_map _ fun _ => ⟨_, h, rfl⟩
  · exact rets_fail _
theorem handed {ι : Type} (code tr) {A : Prog (Cmd × ι × Processor.Shell Entry) Ans Forgery} (h : Rets (P ·.2.2) A) (g sb M t) :
    Rets (fun x => ∃ σ, P σ ∧ x.z = Problems.sigFlat σ.nat) ((reduceM code tr A g).solve sb M t) := by
  have k : Rets (P ·.2.2) (one (fun e => Processor.opened (code e)) (Processor.through (toMachine tr) () A) g) :=
    (keeps (p := fun o : Forgery => P o.2.2) ((keeps (p := fun o : Forgery => P o.2.2) ((keeps h _ _).map fun _ a => a) _ _).map
      fun _ a => a) _ _).map fun _ a => a
  unfold reduceM
  generalize one _ _ g = B at k
  refine (keeps (p := fun x : Problems.Sol => ∃ σ, P σ ∧ x.z = Problems.sigFlat σ.nat) ?_ _ _).map fun _ a => a
  exact fun x _ => (keeps ((keeps k _ _).bind fun r a => claim_z _ _ r a) _ _).map fun _ a => a
theorem handedL {A : Prog (Cmd × Unit) Ans Forgery} (h : Rets (P ·.2.2) A) (g sb M t) :
    Rets (fun x => ∃ σ, P σ ∧ x.z = Problems.sigFlat σ.nat) ((Leaky.reduce A g).solve sb M t) := by
  have m : Rets (P ·.2.2) (A.mapQ (·.1)) := by
    induction A with
    | ret => exact h
    | ask q k ih => exact fun a => ih a (h a)
    | coin d k ih => exact fun b hb => ih b (h b hb)
  have k : Rets (P ·.2.2) (Leaky.one (A.mapQ (·.1)) g) := (keeps (p := fun o : Forgery => P o.2.2) m _ _).map fun _ a => a
  unfold Leaky.reduce
  generalize Leaky.one _ g = B at k
  refine (keeps (p := fun x : Problems.Sol => ∃ σ, P σ ∧ x.z = Problems.sigFlat σ.nat) ?_ _ _).map fun _ a => a
  exact fun x _ => (keeps ((keeps k _ _).bind fun r a => claim_z _ _ r a) _ _).map fun _ a => a
end
end MlDsa.Signer
