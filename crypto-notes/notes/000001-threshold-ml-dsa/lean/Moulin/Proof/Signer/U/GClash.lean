import Common.Hops.Proof.LawVal
import Common.Hops.Proof.Tools
import Common.Tools.Prog
import Moulin.Proof.Signer.U.GSpec
import MoulinUnaided.Proof.Box.Base
open Common.Hop MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.FirmUp
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open Common.Hop (Tools Apart logger)
open Common (Gains Sends)
open Common.Hop (fixed_run chance_on bind_true)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def pointOf (O : Table) (e : Entry) : Option Bytes := (O.pick e.row e.A e.mu e.wt).map (Firm.picked e.A e.mu e.wt)
def pointsAt (O : Table) (l : Book) (of : ℕ) (m : Option Bytes) : List Bytes :=
  (l.filter fun e => e.counted ∧ e.of = of ∧ m.all (· = e.m)).filterMap (pointOf O)
theorem fixed_mapM_map (O : Table) (l : List Entry) :
    fixed O (l.mapM fun e => (Option.map (Firm.picked e.A e.mu e.wt)) <$> pickOffset e.row MoulinUnaided.Box.hash e.A e.mu e.wt) =
      PMF.pure (l.map (pointOf O)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.mapM_cons, MoulinUnaided.Box.fixed_bind, MoulinUnaided.Box.fixed_map, fixed_steer, PMF.pure_map, PMF.pure_bind, ih,
      MoulinUnaided.Box.fixed_pure, List.map_cons]
    rfl
theorem fixed_given (O : Table) (l : Book) (of : ℕ) (m : Option Bytes) :
    fixed O (given l of m) = PMF.pure (pointsAt O l of m) := by
  rw [given, MoulinUnaided.Box.fixed_map, fixed_mapM_map, PMF.pure_map, pointsAt, List.filterMap_map]
  rfl

def clash : Plea → State G → Book → X Bool
  | .pair no f, s, l => s.stored[no]?.elim (pure false) fun x => do
    let pk := x.2.pk (← call (Ora.a x.2.rho)); let y ← Firm.spots MoulinUnaided.Box.hash pk f
    pure (decide (∃ z ∈ y, ∃ e ∈ l.filter (fun e => e.counted ∧ e.of = x.2.of), e.m ≠ f.1 ∧ ∃ w, z.1 = e.mu ++ w))
  | .found .., _, _ => pure false
theorem pure_le {P Q R : Prop} {dP : Decidable P} {dQ : Decidable Q} {dR : Decidable R} (h : P → Q ∨ R) :
    (PMF.pure (@decide P dP)) true ≤ (PMF.pure (@decide Q dQ)) true + (PMF.pure (@decide R dR)) true := by
  by_cases p : P
  · rcases h p with q | r
    · simp [p, q]
    · simp [p, r]
  · simp [p]
theorem verdict_le (O : Table) (o : Plea) (s : State G) (l : Book) : fixed O (verdict true o s l) true ≤
    fixed O (verdict false o s l) true + fixed O (clash o s l) true := by
  cases o with
  | found no k => simp only [verdict, clash]; exact le_self_add
  | pair no f =>
    simp only [clash, verdict]
    cases s.stored[no]? with
    | none => exact le_self_add
    | some x =>
      simp only [Option.elim, MoulinUnaided.Box.fixed_bind, fixed_call, PMF.pure_bind, fixed_given, MoulinUnaided.Box.fixed_pure,
        if_true, Bool.false_eq_true, if_false, bind_true, ← mean_add]
      refine mean_mono _ fun y _ => pure_le fun h => ?_
      by_cases a : ∃ z ∈ y, z.1 ∉ pointsAt O l x.2.of none ∨ z.2
      · exact .inl a
      · push Not at a
        obtain ⟨z, hz, h⟩ := h
        have n := h.resolve_right (a z hz).2
        obtain ⟨e, he, pe⟩ := List.mem_filterMap.1 (a z hz).1
        obtain ⟨p, -, pz⟩ := Option.map_eq_some_iff.1 pe
        refine .inr ⟨z, hz, e, ?_, fun em => n ?_, _, pz.symm⟩
        · simp only [List.mem_filter, Option.all_none, and_true] at he ⊢; exact he
        · refine List.mem_filterMap.2 ⟨e, ?_, pe⟩
          simp only [List.mem_filter, Option.all_some, Option.all_none, and_true, decide_eq_true_eq] at he ⊢
          exact ⟨he.1, he.2.1, he.2.2, em.symm⟩
def clashed : Game Unit (Call.Reply (G := G)) Plea :=
  .on Ora.law (pure ((), (.init, []))) (noting answer adds) fun o s => clash o s.1 s.2
theorem split (T : Tools) (A : Attacker G Plea) :
    (game true).chance A ≤ (game false).chance A + (clashed : Game Unit (Call.Reply (G := G)) Plea).chance A := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have := (T.fixes _ _ _ _ _ _ _ Ora.law (pure ((), ((.init : State G), ([] : Book)))) (noting answer adds)
    (fun o s => verdict true o s.1 s.2) A).2.2
    (play (pure ((), ((.init : State G), ([] : Book)))) (noting answer adds) (fun o s => verdict true o s.1 s.2) A)
    (play (pure ((), ((.init : State G), ([] : Book)))) (noting answer adds) (fun o s => verdict false o s.1 s.2) A)
    (play (pure ((), ((.init : State G), ([] : Book)))) (noting answer adds) (fun o s => clash o s.1 s.2) A)
    1 0 ENNReal.one_ne_top ENNReal.zero_ne_top fun O => by
      simp only [play, pure_bind, one_mul, add_zero]
      rw [fixed_run O (noting answer adds) (fun (o : Plea) (s : State G × Book) => verdict true o s.1 s.2),
        fixed_run O (noting answer adds) (fun (o : Plea) (s : State G × Book) => verdict false o s.1 s.2),
        fixed_run O (noting answer adds) (fun (o : Plea) (s : State G × Book) => clash o s.1 s.2)]
      simp only [Hop.val, ← mean_add]
      exact mean_mono _ fun r _ => verdict_le O r.1 r.2.1 r.2.2
  simpa only [game, clashed, chance_on, ENNReal.toReal_one, one_mul, ENNReal.toReal_zero, add_zero] using this
end Moulin.Proof.FirmUp
