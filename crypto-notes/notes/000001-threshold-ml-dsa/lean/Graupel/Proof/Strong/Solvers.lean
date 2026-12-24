import Graupel.Proof.OneMore.Solvers
import Graupel.Proof.Strong.Top
import Graupel.Statement.Strong.Costs
open Common.Hop Graupel.LastMessage Graupel.OneMore Graupel.Proof Graupel.Solver
/-! # Graupel: the counts of the reductions for strong unforgeability -/
noncomputable section
namespace Graupel.Marked.Solver
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends onBelow)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (Pays byMark sided costs_call costs_map)
open Graupel.Proof.Solver (oracles messages own_oracles own_messages lifts Lifts)
open Graupel.Solver (shaped_profile Counted)
open Graupel.Proof.Sign.Once (drop_counts)
open Graupel.OneMore (guard toMsis toPrfMarked)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
section
variable {α β : Type} (f : α → β) (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) α)
theorem run_mapping : (mapping F T N f).run A = fun x => f <$> A x := funext fun x => by
  have all (p : Prog (Move (scheme F T N)) (Moves F T N) α) (U) : (·.1) <$> (p.serve (mapping F T N f).host () >>= fun r =>
      (mapping F T N f).last r.1 r.2).serve (keeps (mapping F T N f).ν) U = f <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
  exact all (A x) _
theorem profile_mapping : (mapping F T N f).Profile Move.isOracle Move.isOracle id := fun _ _ h => ⟨_, rfl, fun _ => weigh_below h le_rfl⟩
theorem pays_mapping {d k e : ℕ} : Pays (mapping F T N f) (fun x => if x.isOracle then d else k) e
    (fun x => if x.isOracle then d else k) 0 0 :=
  ⟨fun _ => costs_pure, fun _ _ => costs_map (costs_call _ le_rfl), fun _ _ => costs_pure⟩
theorem own_mapping {I Q γ : Type} {R : Q → Type} {L : Layer (Given E) (Moves F T N) β I R γ} {o : Q → Bool} {n : ℕ}
    (u : L.Own Move.isOracle (oracles o) (fun x => f <$> A x) n) : ((mapping F T N f).comp L).Own Move.isOracle (oracles o) A n := by
  have mine (p : Prog (Move (scheme F T N)) (Moves F T N) α) : ∀ s n, L.Mine Move.isOracle (oracles o) (f <$> p) s n →
      ((mapping F T N f).comp L).Mine Move.isOracle (oracles o) p ((), s) n := by
    induction p with
    | ret a => exact fun s n u => Law.calls_iff.2 (Solver.spends_right (Law.calls_iff.1 u))
    | draw q k ih => exact fun s n u b hb => ih b s n (u b hb)
    | ask x k ih =>
      intro s n u
      replace u : (if x.isOracle then _ else _) := u
      show (if x.isOracle then _ else _)
      split_ifs at u ⊢
      · exact fun r => ih r s n (u r)
      · exact Law.spends_map.2 (Law.spends_bind.2 ((Solver.spends_right u).imp fun r m v => ih r.1 r.2 m v))
  exact fun i => Law.spends_bind.2 ((Solver.spends_right (u i)).imp fun y m v => mine _ _ _ v)
end
variable (A : StrongAdversary F T N)
theorem run_keeping : (keeping F T N).run A = first F T N A := run_mapping ..
theorem run_central : (central F T N C).run A = Marked.central F T N C (first F T N A) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _
    ((composes ..).trans (congrArg _ ((composes ..).trans ((composes ..).trans (congrArg (fun B => (marking _ caps).run
      ((toWide F T N C).run B)) (run_keeping F T N A)))))))))))))
theorem run_tableless : (tableless F T N C).run A = Marked.tableless F T N C (first F T N A) :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_fresh : (freshBlocks F T N C).run A = Marked.freshBlocks F T N C (first F T N A) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_tableless F T N C A))))
theorem run_opening : (opening F T N C).run A = LastMessage.toOpening.run (Marked.central F T N C (first F T N A)) :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_circular : (circular F T N C).run A = LastMessage.toCircular.run (Marked.central F T N C (first F T N A)) :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_generator : (generator F T N C).run A =
    (Sign.Blind.toBlocks caps engine).run (Marked.tableless F T N C (first F T N A)) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A))
theorem run_lock (m) : (lock F T N C m).run A = (Lock.reduction (Sign.setup caps engine) m).run
    ((Sign.Blind.toLock caps engine).run (Marked.freshBlocks F T N C (first F T N A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N C A))))
theorem run_forger : (forger F T N C).run A = (OneMore.toForger caps engine).run (Marked.freshBlocks F T N C (first F T N A)) :=
  (composes ..).trans (congrArg _ (run_fresh F T N C A))
theorem run_msis : (msis F T N C).run A = (toMsis F T N C 2).run (both F T N A) := (composes ..).trans (congrArg _ (run_mapping ..))
theorem run_keyed : (keyed F T N C).run A = (toPrfMarked F T N C).run (first F T N A) :=
  (composes ..).trans (congrArg _ (run_keeping F T N A))
theorem run_collision : (collision F T N C).run A = (toCollision F T N C).run (first F T N A) :=
  (composes ..).trans (congrArg _ (run_keeping F T N A))
theorem named : Named := fun _ F T N C A => by
  simp only [run_msis, run_keyed, run_collision, run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem tallied_guard : Whole.Tallied (OneMore.guard caps (setup E T N C)) Up.Held.Ask.isOra Up.Held.Ask.isOra id 34 1 0 := by
  obtain ⟨a, b, c⟩ := Sign.Low.guard_counts (S := setup E T N C) caps
  have e : (onBelow Up.Held.Ask.isOra : Up.Held.Ask (setup E T N C) ⊕ (OneMore.guard caps (setup E T N C)).Z → Bool) =
      Sum.elim Up.Held.Ask.isOra fun _ => true :=
    funext (by rintro (_ | e); exacts [rfl, e.elim])
  have e' : (onSide fun _ => true : Up.Held.Ask (setup E T N C) ⊕ (OneMore.guard caps (setup E T N C)).Z → Bool) = fun _ => false :=
    funext (by rintro (_ | e); exacts [rfl, e.elim])
  exact ⟨a, e ▸ b, c, e' ▸ Up.steps_of (fun _ => calls_none _) (fun _ _ _ => calls_none _) fun _ _ => calls_none _⟩
theorem pays_central : Pays (central F T N C) (byMark Sign.Call.isOra 1 1) 1
    (fun x => if x.isOracle then max 2 1 else 16 * 2 + 112 * 55104 + 312 * 1)
    (134 + (265 + (299 + (430 + (55104 + (0 + (3 * 2 + 55104) + 0)))))) (0 + (0 + 2 * 2) + 55104 + 430 + 299 + 265 + 134) := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  have w := (pays_mapping F T N fun y : Forgery types × Sig => y.1).comp
    (pays_marked (F := F) (T := T) (N := N) (C := C) (d := 2) (g := 55104) (e := 1))
  rw [show rateBelow (E := E) (T := T) (N := N) (C := C) 2 55104 = byMark Wide.Call.isOra 2 55104 from rfl] at w
  exact ((((w.comp (a.pays (d := 2) (d' := 2) (g := 430) (k := 55104) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 299) (k := 430) le_rfl le_rfl (by norm_num))).comp
    ((tallied_guard T N C).pays (d := 1) (d' := 1) (g := 265) (k := 299) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 134) (k := 265) le_rfl le_rfl (by norm_num))).comp
    (f.pays (d := 1) (d' := 1) (g := 1) (k := 134) le_rfl le_rfl (by norm_num))
theorem profile_central : (central F T N C).Profile Move.isOracle Sign.Call.isOra fun k => max (max k 2) 1 := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  exact Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp
    (profile_mapping F T N _) profile_marked) a.1) b.1) (tallied_guard T N C).1) e.1) f.1
theorem profile_forger : (forger F T N C).Profile Move.isOracle (fun _ => true) (max · 2) :=
  let ⟨core, mid, _⟩ := Sign.profiles caps engine
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp
    (profile_central F T N C) (shaped_profile core.1)) (shaped_profile mid.1)) (drop_counts caps).1)
    (shaped_profile (Sign.Once.forger_shaped caps engine))) fun k => by simp only [id]; omega
variable {A} {M : ℕ} (sends : Sends Move.isOracle A M)
include sends
theorem counted_central : Solver.Counted (central F T N C) Move.isOracle Sign.Call.isOra A 2 (6200000 * (M + 2)) ∧
    (central F T N C).Own Move.isOracle (messages Sign.Call.isOra) A (14336 * (M + 2) + 264) := by
  refine ⟨⟨⟨_, profile_central F T N C, rfl⟩, (pays_central F T N C).own sends (k := 6200000) (fun x hx => by simp [hx])
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩, ?_⟩
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  have first : (keeping F T N).Own Move.isOracle (messages Move.isOracle) A M :=
    (pays_mapping F T N _ (d := 0) (k := 1) (e := 0)).own sends (k := 1) (fun x hx => by simp [hx])
      (by rintro (y | y); exacts [by show (!y.isOracle).toNat ≤ if y.isOracle then 0 else 1; cases y.isOracle <;> rfl, le_rfl]) (by omega)
  have := own_messages f.1 f.2.2.1 (own_messages e.1 e.2.2.1 (own_messages (tallied_guard T N C).1 (tallied_guard T N C).2.2.1
    (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1
      (own_messages profile_marked (counts_marked (F := F) (T := T) (N := N) (C := C)).sends first)))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_fresh : Solver.Counted (freshBlocks F T N C) Move.isOracle Sign.Call.isOra A 2
      (6200000 * (M + 2) + 34 * (14336 * (M + 2) + 264 + 2 + 2 + 2)) ∧
    (freshBlocks F T N C).Own Move.isOracle (messages Sign.Call.isOra) A (14336 * (M + 2) + 264 + 2 + 2 + 2) := by
  obtain ⟨core, mid, -⟩ := Sign.profiles caps engine
  obtain ⟨one, told⟩ := counted_central F T N C sends
  have s := drop_counts caps
  have told2 := own_messages (shaped_profile core.1) core.2 told
  have told3 := own_messages (shaped_profile mid.1) mid.2 told2
  have three := ((one.comp told (shaped_profile core.1) rfl core.1.2).comp told2 (shaped_profile mid.1) rfl mid.1.2).comp told3
    s.1 rfl s.2.1
  have told4 := own_messages s.1 s.2.2 told3
  simp only [zero_mul, add_zero, one_mul] at three told4
  exact ⟨three, told4⟩
theorem counted_forger : Solver.Counted (forger F T N C) Move.isOracle (fun _ => true) A 2
    (6200000 * (M + 2) + 34 * (14336 * (M + 2) + 264 + 2 + 2 + 2) + 66 * (14336 * (M + 2) + 264 + 2 + 2 + 2 + 2)) :=
  (counted_fresh F T N C sends).1.comp (counted_fresh F T N C sends).2 (shaped_profile (Sign.Once.forger_shaped caps engine)) rfl
    (Sign.Once.forger_shaped caps engine).2
theorem sends_first : Sends Move.isOracle (first F T N A) M := fun x => Law.calls_map.2 (sends x)
theorem sends_both : Sends Move.isOracle (both F T N A) M := fun x => Law.calls_map.2 (sends x)
omit sends
attribute [local irreducible] Law.Calls
theorem _root_.Graupel.Marked.costs : Costs := fun _ F T N C A qH M b => by
  refine ⟨Solver.asks_msis F T N C 2 (sends_both F T N fun x => (b x).2),
    Marked.Up.asks_toPrfMarked F T N C (sends_first F T N fun x => (b x).2), LastMessage.opening_asks _, LastMessage.circular_asks _,
    asks_blocks F T N C _, asks_lock F T N C _, fun x => ?_⟩
  rw [← run_forger]
  exact Law.calls_mono (calls_layer (k := 2) (profile_forger F T N C) (by decide) (Solver.own_weaker
    (by rintro (_ | _) _ <;> rfl) (counted_forger F T N C fun x => (b x).2).2) (fun x => (b x).1) x) (by omega)
theorem lifted : Lifted := fun E F T N C B q d h M caps' sends => by
  obtain ⟨pCore, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  have pGen := Sign.Blind.labelled_shaped caps engine (R := fun _ : Unit => Streams × PlainBlock) _ fun _ => calls_one ()
  have pLock := lock_shaped caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  obtain ⟨one, told⟩ := counted_central F T N C sends
  have two : Solver.Counted (tableless F T N C) _ _ _ _ _ := one.comp told (shaped_profile pCore.1) rfl pCore.1.2
  have told2 : (tableless F T N C).Own _ _ _ _ := own_messages (shaped_profile pCore.1) pCore.2 told
  obtain ⟨three, told3⟩ := counted_fresh F T N C sends
  have four := three.comp told3 (shaped_profile pLock.1) rfl pLock.1.2
  have told4 := own_messages (shaped_profile pLock.1) pLock.2 told3
  have a : Solver.Counted (opening F T N C) _ _ _ _ _ := one.comp told (shaped_profile LastMessage.opening_shaped.1) rfl LastMessage.opening_shaped.1.2
  have b : Solver.Counted (circular F T N C) _ _ _ _ _ := one.comp told (shaped_profile LastMessage.circular_shaped.1) rfl LastMessage.circular_shaped.1.2
  have g : Solver.Counted (generator F T N C) _ _ _ _ _ := two.comp told2 (shaped_profile pGen.1) rfl pGen.1.2
  have e (m) : Solver.Counted (lock F T N C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  have s : Solver.Counted (msis F T N C) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 14 * (M + 2)) :=
    ⟨⟨_, Pass.profile_comp (profile_mapping F T N _) (Solver.profile_toMsis F T N C 2), rfl⟩, ((pays_mapping F T N _).comp
      (Solver.pays_toMsis F T N C 2 (d := 1))).own (k := 2 ^ 14) sends (fun x hx => by simp [hx])
        (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
  have u : Solver.Counted (keyed F T N C) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, Pass.profile_comp (profile_mapping F T N _) (Marked.Up.profile_toPrfMarked F T N C), rfl⟩,
      own_mapping F T N _ _ (Marked.Up.own_toPrfMarked F T N C (sends_first F T N sends))⟩
  have v : Solver.Counted (collision F T N C) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, Pass.profile_comp (profile_mapping F T N _) (profile_toCollision F T N C), rfl⟩, ((pays_mapping F T N _).comp
      (pays_toCollision F T N C (d := 1))).own (k := 2 ^ 15) sends (fun x hx => by simp [hx]) (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
  refine ⟨s.row caps' (by omega) ?_, u.row caps' (by omega) ?_, v.row caps' (by omega) fun _ => Graupel.Solver.calls_closed _,
    a.row caps' (by omega) ?_, b.row caps' (by omega) ?_, g.row caps' (by omega) ?_, fun m => (e m).row caps' (by omega) ?_,
    (counted_forger F T N C sends).row caps' (by omega) fun _ => calls_none _, fun a k m => ?_⟩
  · rw [run_msis F T N C B.shadow]; exact Solver.asks_msis F T N C 2 (sends_both F T N sends)
  · rw [run_keyed F T N C B.shadow]; exact fun _ => Marked.Up.asks_toPrfMarked F T N C (sends_first F T N sends)
  · rw [run_opening F T N C B.shadow]; exact fun _ => LastMessage.opening_asks _
  · rw [run_circular F T N C B.shadow]; exact fun _ => LastMessage.circular_asks _
  · rw [run_generator F T N C B.shadow]; exact fun _ => asks_blocks F T N C _
  · rw [run_lock F T N C B.shadow]; exact fun _ => asks_lock F T N C _ m
  · simpa only [one_mul] using Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 k m a (profile_forger F T N C) caps' (by decide)
end Graupel.Marked.Solver
