import MoulinTables.Proof.Two.Engine.Specified.Swap
import MoulinTables.Proof.Engine.Opened.StepDraws

/-! # The late world at the game on keys is the game on the functionality, in two rounds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Two.Run.Carry
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame Common.Prog
open Opened (Build first opened late)
open Opened.Step
open MoulinCores.Run (Enters.passing)
open MoulinCores.Run.Swap (lift aside_serve)
open Swap (hosting barePorts play_eq play_passing)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {α : Type}

/-- A uniform table with uniform pieces put in is uniform. -/
theorem table_unif : ((unif (F.setting C C').Table).bind fun k => (unif (F.Dg → F.Rounds)).map fun υ => table υ k) =
    unif ((F.setting C C').Dg → (F.setting C C').Sets → (F.setting C C').Stream) :=
  put_unif (fun k υ => table υ k) (fun t rid U => (t rid U).1.round) (fun _ _ => rfl) (fun _ => rfl) fun _ _ _ _ e => by funext rid U; simp only [table, withRounds, e]

variable [Draws] (N : ℕ) {V : Build (F.setting C C')} (X : F.Rules C C')
theorem entered_serve (key : Key) (υ) (P : KeyedPlayer V α) :
    (entered P).serve (hosting N (keyedPorts V) key υ) {} = P.serve (upper N key υ) (entry {}) := by
  have e : turnBy N (keyedPorts V) key υ (.fix (Classical.arbitrary _)) {} = pure ((), entry {}) := if_neg not_false
  simp only [entered]
  rw [serve_seq, serve_call, hosting, e, pure_bind, serve_via]
  congr 1; funext c h
  rcases c with z | x <;> exact serve_call ..
/-- The game on the functionality, after all draws. -/
def core (P : Draws.W → KeyedPlayer V (Bytes × Sig)) (key : Key) (w : Draws.W) (υ : F.Dg → F.Rounds) (k : (F.setting C C').Table)
    (u : (V.P.Dg → V.S.short.Fn) × V.S.long.Streams × Opened.State V.S V.O.simulator) : Prog (F.setting C C').Both (Both.Ans _) Prop :=
  aside (fun _ => unif Out) (aside Wire.Table.law do
    let r ← ((P w).serve (relay X k u.1 u.2.1) (u.2.2.1, u.2.2.2, fun _ => none)).serve (hosting N (barePorts F C C') key υ) {}
    pure ((← accepts hashed 55 key.pub.pk r.1.1.1 r.1.1.2) ∧ r.2.desk.book.key ≠ none ∧ r.1.1.1 ∉ r.2.desk.book.signed))
variable (P : Draws.W → KeyedPlayer V (Bytes × Sig))
theorem above_eq (υ k) (u : (V.P.Dg → V.S.short.Fn) × V.S.long.Streams × Opened.State V.S V.O.simulator) (hu : u ∈ (first V.S V.O.simulator).support) :
    Prod.fst <$> (playBy N (keyedPorts V) fun w => entered (P w)).serve (below X υ k u.1 u.2.1) (u.2.2.1, u.2.2.2, fun _ => none) =
      sample (ideal Stock.key) >>= fun key => sample (Draws.shown key) >>= fun w => sample (unif (F.Dg → F.Rounds)) >>= fun _ => core N X P key w υ k u := by
  have i : Inv (V := V) {} (u.2.2.1, u.2.2.2, fun _ => none) := ⟨first_holds _ hu not_false, fun a => absurd rfl a⟩
  have s (key w υ') := swap entry Inv (step N X key υ υ' k u.1 u.2.1) (P w) {} _ i
  rw [play_eq, aside_serve, aside_serve, map_aside, map_aside]
  simp only [core, ← aside_sample]
  congr 2
  simp only [serve_seq, serve_sample, bind_map_left, map_bind, entered_serve, s, serve_pure, map_pure]
  rfl
theorem runs_eq : playBy N (barePorts F C C') (fun w => carried X (P w)) =
    sample (ideal Stock.key) >>= fun key => sample (Draws.shown key) >>= fun w => sample (unif (F.Dg → F.Rounds)) >>= fun υ =>
      sample (unif (F.setting C C').Table) >>= fun k => sample (first V.S V.O.simulator) >>= fun u => core N X P key w υ k u := by
  rw [play_eq]
  simp only [core, ← aside_sample, carried_eq, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, serve_map]

/-- **The swap.** -/
theorem late_eq : late X.profile matching (opened V.T X.profile V.I matching V.O.opens V.O.simulator (playBy N (keyedPorts V) fun w => entered (P w))) =
    onRunsBy N X fun w => carried X (P w) := by
  haveI : Subsingleton ((F.setting C C').Read → (F.setting C C').Entry) := inferInstanceAs (Subsingleton (Unit → Unit))
  rw [onRunsBy, ← play_passing, runs_eq, late_passing _ _ _ _ _ id, Env.Pr, ← table_unif]
  simp only [via_bind, via_sample, law_sample, PMF.bind_bind, PMF.bind_map, comp_def]
  rw [← perm]
  refine congrArg (fun x : PMF Prop => (x True).toReal) (congrArg _ (funext fun k => congrArg _ (funext fun υ => bind_congr_support _ fun u hu => ?_)))
  refine (congrArg (fun x => (func X.profile matching).law (Prog.via (Enters.passing id) x)) (above_eq N X P υ k u hu)).trans ?_
  simp only [via_bind, via_sample, law_sample, PMF.bind_const]

end MoulinTables.Two.Run.Carry
