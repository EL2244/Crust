import Graupel.Proof.Tamper.Strong.Mus
import Graupel.Proof.Tamper.Through
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: the counts of the reduction to the PRF for the packed list -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Whole (Pays costs_map)
open Graupel.Proof.Solver (oracles)
open Graupel.Marked.Up (steps hosting_grows)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
attribute [local irreducible] Short

theorem pays_toPrf : Pays (toPrf F T N C) (fun _ => 1) 0
    (Sum.elim (fun x => if x.isOracle then 0 else 8960 * 0 + 14504 * 1) fun _ => 0) (0 * 3) 0 := by
  unfold toPrf
  refine pays_late ⟨fun i => ?_, fun x s => ?_, fun f s => ?_⟩ fun _ _ => trivial
  · exact costs_map (pays_keeping F T N C (fun z => Whole.costs_call (Sum.inr z) le_rfl) i)
  · exact costs_map (costs_map ((Graupel.pays_toPrf F T N .opened C).host x s.1.2))
  refine costs_map (Whole.costs_via (w := fun _ => 0) (fun _ => Whole.costs_call _ le_rfl) ?_)
  induction Graupel.Release.Marks.beyondGoal F T N (blank s.2) f s.1.2.1 with
  | ret _ => trivial
  | draw _ _ ih => exact fun b _ => ih b
  | ask _ _ ih => exact ⟨le_rfl, ih⟩
/-- The reduction makes at most 2 ^ 15 calls of its own oracles for each message. -/
theorem budget_toPrf (M : ℕ) : (toPrf F T N C).Budget (isOracle F T N) (oracles fun _ => false)
    (fun s m => 17920 * m + 8960 * steps F T N s.2.1.2.1.log + 4) M (2 ^ 15 * (M + 2)) := by
  have pay := Graupel.pays_toPrf F T N .opened C (d := 1) (e := 0)
  have mark : ∀ y : PrfCall ⊕ Oracle, (oracles (fun _ => false) y).toNat ≤ Whole.sided (fun _ => 0) 1 y := by
    rintro (_ | _) <;> exact le_rfl
  have start : Leaves (fun y => steps F T N y.2.2.log = 0) (opening F T N C) :=
    leaves_map _ fun d => List.countP_eq_zero.2 fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; nofun
  unfold toPrf
  refine ⟨fun i => Law.spends_map.2 (Law.spends_map.2 (Out.Mu.spends_more
      ((pays_keeping F T N C (d := 1) (fun z => Whole.costs_call (Sum.inr z) le_rfl) i).calls mark)
      (P := fun y => steps F T N y.2.2.1.log = 0) (Text.leaves_then (Text.leaves_via start _) fun _ => id) (by omega)
      fun y r h e => ?_)),
    fun x s m hx => ?_,
    fun f s m => calls_lastLate f s (Law.calls_map.2 (Law.calls_mono (calls_via (k := 1)
      (Graupel.Release.Marks.Up.calls_beyond F T N (c := fun _ => true) (j := 1) (fun _ _ _ _ => le_rfl) (blank s.2.2) f s.2.1.2.1)
      fun _ => calls_one _) (by omega)))⟩
  · dsimp only; omega
  have stay : 17920 * m + 8960 * steps F T N s.2.1.2.1.log + 4 ≤ 17920 * (m + 1) + 8960 * steps F T N s.2.1.2.1.log + 4 := by omega
  rcases x with x | d <;> simp only [late] <;> split_ifs
  · refine Law.spends_map.2 (Law.spends_map.2 (Law.spends_map.2 (Out.Mu.spends_more
      (((pay.host x s.2.1.2).mono (if_neg hx).le).calls mark) (P := fun y => steps F T N y.2.1.log ≤ steps F T N s.2.1.2.1.log + 1 ∧
        y.2.1.log.events.length ≤ s.2.1.2.1.log.events.length + 1)
      (by dsimp only [Graupel.toPrf]; exact hosting_grows F T N _ _ x s.2.1.2) (by omega) fun y r h e => ?_)))
    have := h.1; dsimp only; omega
  all_goals exact stay
theorem profile_toPrf : (toPrf F T N C).Profile (isOracle F T N) (fun _ => false) fun _ => 1 := profile_late <| by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr z), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem asks_prf (A : Adversary F T N) (M : ℕ) (sends : Sends (isOracle F T N) A M) :
    Asks ((toPrf F T N C).run A ()) (2 ^ 14 * (M + 2)) :=
  Hop.Pass.sends_layer (profile_toPrf F T N C) ((pays_toPrf F T N C).own (k := 2 ^ 14) sends
    (by rintro (x | _) hx; exacts [(if_neg hx).trans_le (by norm_num), Nat.zero_le _]) (by rintro (_ | _) <;> simp) (by omega)) ()
end Graupel.Tamper.Strong
