import Graupel.Adaptive.Keys.Main
import Graupel.Adaptive.Keys.Refused.Statement
import Graupel.Adaptive.Quantum.Ideal.Main
import Graupel.Adaptive.Refused.Proof
/-! # Proofs for the count in the clear and for the game in three stages -/
noncomputable section
namespace Graupel.Adaptive.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {q d h : ℕ}
theorem quiet_by (test κ) : Quiet (After.entries F T N test κ) :=
  ⟨fun g w x r => by unfold After.entries; split <;> rfl,
    fun g i run x => by rcases x with c | (_ | _ | _ | _ | _ | _ | _) <;> rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
theorem clear_transfer (A) : forgeClear F T N A = Adaptive.forgeClear F T N (behind F T N A) := by
  refine Prog.Same.pr (.right _ fun y => ?_) _
  have := recorded (M := model F T N) (R := refusal F T N) (C := ∅) (I := fun _ => True)
    (fun _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun g _ => foretoldAt g) (quiet_by Tamper.Release.Clear y.1)
    (fun l => (model F T N).forged 4 fun w f => ∀ y z, (model F T N).New w (Released F T N l w y z) true 4 f) A
    (y.1.table, fun _ => none) (fun i => (y.2 i, [])) () trivial
  simp only [toList_empty, List.map_nil] at this
  exact this
theorem clear_stricter (A) : Adaptive.forgeClear F T N A ≤ forgeClear F T N A := by
  refine Prog.Le.pr _ (Prog.Le.bind fun d => Prog.Le.bind fun r => ?_)
  simp only [Goal.heeded, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  refine Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, protects_heeded b⟩, fun y z => ?_⟩
  have : Released F T N r.2.2 (r.2.1.log.heeded Output.refused) y z = Released F T N r.2.2 r.2.1.log y z := by
    funext c q
    exact propext (and_congr (iff_of_eq (congrFun (congrFun (congrFun (finished_heeded _) y) c) q))
      (exists_congr fun _ => and_congr_left' started_sign))
  exact this.symm ▸ new_heeded (c y z)
theorem clearTransfers : ClearTransfers := fun _ _ _ _ A => ⟨clear_transfer A, clear_stricter A⟩
theorem inClear_holds : InClear := fun E F T N A ε qH M a b c e r u => ⟨by
    rw [clear_transfer, release_transfer]
    exact (unforgeable_in_clear E F T N (behind F T N A) ε qH M a b c e r (bounded u)).1,
  (clear_transfer A).trans_le (unforgeable_in_clear E F T N (behind F T N A) ε qH M a b c e r (bounded u)).2⟩
theorem quantumInClear_holds : QuantumInClear := fun E F T N B ε q d h M a b c e r u m =>
  ((clear_transfer _).trans (Prog.Same.pr (.right _ fun _ => .left (.serve (.of_alike (alike_behind u _)) _ _) _) _)).trans_le
    (quantum_unforgeable_in_clear E F T N (quantumBehind F T N B) ε q d h M a b c e r (caps_behind u) fun x => sends_behind u (m x))
end Graupel.Adaptive.Refused

namespace Graupel.Adaptive.After.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof Graupel.Falls
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {qH M q d h : ℕ}
theorem blocks_voided (w : Log (scheme F T N)) : blocks F T N w.voided = blocks F T N w := by
  unfold blocks Log.voided
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _, o, n⟩ | i <;> rfl
theorem attempts_voided (w : Log (scheme F T N)) : attempts F T N w.voided = attempts F T N w :=
  Set.ext fun _ => exists₄_congr fun _ _ _ _ => and_congr_left' sign_voided
theorem deaf : (model F T N).Deaf := by
  refine ⟨fun i run x => ?_, fun w i run x => ?_, fun w i => ?_⟩
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  · exact and_congr (iff_of_eq (congrArg (· ≤ _) (blocks_voided (w.add (.step i run x Output.refused [])))))
      (iff_of_eq (congrArg (·.ncard ≤ _) (attempts_voided (w.add (.step i run x Output.refused [])))))
  · exact iff_of_eq (congrArg (fun P : Party → Prop => #{j | P j} + 1 < T) (corrupt_voided (w := w)))
/-- The state with its log voided. -/
def void (s : Play F T N) : Play F T N := { s with g := { s.g with log := s.g.log.voided } }
def host (x : Call S F T N) (u : Unit) : Prog (Call S F T N) (Reply S F T N) (Reply S F T N x × Unit) := (swap S F T N).host x u
theorem run_eq (A : Adversary S F T N) (y) : (swap S F T N).run A y = Prod.fst <$> (A y).serve host () := rfl
theorem below (x : Move (scheme F T N)) (g : Config (scheme F T N)) (k : ∀ i run y, x ≠ .step i run y) :
    (model F T N).answer x { g with log := g.log.voided } =
      (fun r => (r.1, { r.2 with log := r.2.log.voided })) <$> (model F T N).answer x g := by
  have := congrArg ((fun r => (r.1.1, r.2)) <$> ·) (swap_answer deaf x g)
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  case step => exact (k _ _ _ rfl).elim
  all_goals simpa only [swapHost, Scheme.swap, serve_map, serve_call, Functor.map_map, Prod.mk.eta, id_map'] using this
theorem below_step (i run x) (g : Config (scheme F T N)) :
    (model F T N).answer (.step i run (voided x)) { g with log := g.log.voided } =
      (fun r => (r.1, { r.2 with log := r.2.log.voided })) <$> (model F T N).answer (.step i run x) g := by
  have := congrArg ((fun r => (r.1.1, r.2)) <$> ·) (swap_answer deaf (.step i run x) g)
  simpa only [swapHost, Scheme.swap, serve_map, serve_call, Functor.map_map, Prod.mk.eta, id_map'] using this
theorem host_answer (test x) (s : Play F T N) : (host x ()).serve (answer S F T N test) (void s) =
    (fun r => ((r.1, ()), void r.2)) <$> answer S F T N test x s := by
  obtain ⟨chosen, moved, κ, g, l⟩ := s
  rcases x with ((z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | c) | c <;> simp only [host, swap, serve_map, serve_call]
  · cases moved <;> rfl
  · cases moved
    · rfl
    · have e (r) : entries F T N test κ { g with log := g.log.voided } (.step i run (voided x)) r =
          entries F T N test κ g (.step i run x) r := by
        refine ((Adaptive.Refused.quiet_by test κ).log ..).trans ?_
        rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
      simp only [answer, void, if_true, below_step, Functor.map_map, e]
  · cases moved
    · simp only [answer, void, early, Bool.false_eq_true, if_false, below (.corrupt i) g fun _ _ _ => nofun, Functor.map_map]
    · simp only [answer, void, if_true, below (.corrupt i) g fun _ _ _ => nofun, Functor.map_map]
      rfl
  · exact x.elim
  · have e : changed F T N c κ { g with log := g.log.voided } =
        { changed F T N c κ g with log := (changed F T N c κ g).log.voided } := by
      simp only [changed, corrupt_voided]
      rfl
    simp only [answer, void, e, map_pure]
    split_ifs <;> rfl
  · cases chosen
    · simp only [answer, void, Bool.false_eq_true, if_false, Functor.map_map]
    · rfl
theorem host_serve {α : Type} (test) (p : Prog (Call S F T N) (Reply S F T N) α) (s : Play F T N) :
    (p.serve host ()).serve (answer S F T N test) (void s) =
      (fun r => ((r.1, ()), void r.2)) <$> p.serve (answer S F T N test) s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, host_answer, bind_map_left, _root_.map_bind, ih]
theorem transfer (test new) (A : Adversary S F T N) :
    chance S F T N test new A = After.chance S F T N test new ((swap S F T N).run A) := by
  refine congrArg (Env.random Query.law).Pr ?_
  unfold opening
  simp only [bind_map_left]
  refine congrArg (_ >>= ·) (funext fun y => ?_)
  have := host_serve test (A (fill 0 y.1.table, fun _ => none)) ⟨false, false, y.1, ⟨⟨y.1.table, []⟩, fun i => (y.2 i, []), ()⟩, []⟩
  rw [run_eq, serve_map]
  erw [this]
  rw [bind_map_left, bind_map_left]
  rfl
theorem message_voided {w : Log (scheme F T N)} {i run x o n} :
    .step i run (.inr x) o n ∈ w.voided.events ↔ .step i run (.inr x) o n ∈ w.events := by
  refine mem_voided.trans ⟨fun ⟨y, e, m⟩ => ?_, fun m => ⟨_, rfl, m⟩⟩
  rcases y with (_ | _ | _ | _ | _) | _ <;> cases e
  exact m
theorem finished_voided (w : Log (scheme F T N)) : Finished F T N w.voided = Finished F T N w := by
  funext y c r
  exact propext (and_congr_right' (exists₃_congr fun _ _ _ => and_congr sign_voided (and_congr
    (iff_of_eq (congrFun (congrFun (congrFun noted_voided _) _) _)) (and_congr message_voided message_voided))))
theorem chance_le {test new} (u : ∀ l w f, new l w f → new l w.voided f) (A : Adversary S F T N) :
    After.chance S F T N test new A ≤ chance S F T N test new A := by
  refine Prog.Le.pr _ (Prog.Le.bind fun d => Prog.Le.bind fun r => ?_)
  simp only [Goal.voided, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨s, t, ⟨a, b⟩, c⟩ => ⟨s, t, ⟨a, protects_voided b⟩, u _ _ _ c⟩
theorem transfers_hold : Transfers := fun S E F T N => by
  refine ⟨deaf, transfer, fun A => ⟨fun m => chance_le (fun _ w f u => ?_) A, fun test => chance_le (fun l w f u y z => ?_) A⟩,
    fun w strict h => ⟨protects_voided_iff fun _ _ t => t, fun _ => line_voided⟩⟩
  · cases m
    · exact fun y => (congrFun (released_voided (w := w)) y).symm ▸ new_voided (u y)
    · exact fun y => (congrFun (finished_voided w) y).symm ▸ new_voided (u y)
  · have : Released F T N l w.voided y z = Released F T N l w y z := by
      funext c q
      exact propext (and_congr (iff_of_eq (congrFun (congrFun (congrFun (finished_voided w) y) c) q))
        (exists_congr fun _ => and_congr_left' sign_voided))
    exact this.symm ▸ new_voided (u y z)
theorem few_move (x) (g : Config (scheme F T N)) (h : #{j | g.log.Corrupt j} < T) :
    Leaves (fun r => #{j | r.2.log.Corrupt j} < T) ((model F T N).answer x g) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> rw [Model.answer]
  · exact fun _ => h
  · split_ifs
    swap; · exact h
    intro c
    show Leaves _ ((((scheme F T N).step i run x c (g.state i)).serve ((scheme F T N).link g.log.Corrupt i) g.shared) >>= _)
    refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ => lt_of_le_of_lt (card_le_card fun j m => ?_) h
    exact mem_filter.2 ⟨mem_univ _, (List.mem_cons.1 (mem_filter.1 m).2).resolve_left nofun⟩
  · split_ifs with a
    · refine lt_of_le_of_lt ((card_le_card fun j m => ?_).trans (card_insert_le i _)) a.1
      rcases List.mem_cons.1 (mem_filter.1 m).2 with e | e
      · cases e; exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, e⟩)
    · exact h
  · exact x.elim
theorem few_call (test x) (s : Play F T N) (h : #{j | s.g.log.Corrupt j} < T) :
    Leaves (fun r => #{j | r.2.g.log.Corrupt j} < T) (answer S F T N test x s) := by
  obtain ⟨chosen, moved, κ, g, l⟩ := s
  rcases x with (x | c) | c
  · cases moved
    · refine Leaves.map _ ?_
      rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
      · exact few_move (.oracle z) g h
      · exact h
      · exact Leaves.map _ (few_move (.corrupt i) g h)
      · exact x.elim
    · exact Leaves.map _ (few_move x g h)
  · cases chosen <;> cases moved <;> exact h
  · cases chosen
    · exact Leaves.map _ (Leaves.of_forall (fun _ => h) _)
    · exact h
theorem few_serve {α} (test) (p : Prog (Call S F T N) (Reply S F T N) α) : ∀ s : Play F T N, #{j | s.g.log.Corrupt j} < T →
    Leaves (fun r => #{j | r.2.g.log.Corrupt j} < T) (p.serve (answer S F T N test) s) := by
  induction p with
  | ret a => exact fun _ h => h
  | draw q k ih => exact fun s h b => ih b s h
  | ask x k ih => exact fun s h => Leaves.bind (few_call test x s h) fun r u => ih r.1 r.2 u
theorem kept_holds : Kept := fun S E F T N test A strict one => by
  refine Leaves.bind (P := fun y => y.2.2.log.events = []) (Leaves.map _ (Leaves.of_forall (fun _ => rfl) _)) fun y e =>
    (few_serve test _ _ (by simp [Log.Corrupt, e]; omega)).mono fun r b => ?_
  refine (((transfers_hold S E F T N).2.2.2 _ _ _).1).2 ⟨.inl rfl, lt_of_le_of_lt (card_le_card fun j m =>
    mem_filter.2 ⟨mem_univ _, by_contra fun n => (mem_filter.1 m).2 ⟨⟨j, rfl, trivial⟩, ?_⟩⟩) b⟩
  rintro ⟨_, rfl, c, -⟩
  exact n c
theorem host_calls (x : Call S F T N) (u) : Law.Calls (isOracle F T N) (host x u) (isOracle F T N x).toNat ∧
    Law.Calls (!isOracle F T N ·) (host x u) (!isOracle F T N x).toNat := by
  rcases x with ((z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | c) | c <;> exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
theorem sends {A : Adversary S F T N} {x} (b : Law.Calls (!isOracle F T N ·) (A x) M) :
    Law.Calls (!isOracle F T N ·) ((swap S F T N).run A x) M :=
  Law.calls_map.2 (one_mul M ▸ calls_serve (h := host) (k := 1) (fun x s => by simpa using (host_calls x s).2) b _)
theorem bounded {A : Adversary S F T N} (b : Bounded F T N A qH M) : Bounded F T N ((swap S F T N).run A) qH M := fun x =>
  ⟨Law.calls_map.2 (one_mul qH ▸ calls_serve (h := host) (k := 1) (fun x s => by simpa using (host_calls x s).1) (b x).1 _), sends (b x).2⟩
theorem pointwise : Law.Pointwise (isOracle F T N) (isOracle F T N) 1 (host (S := S) (F := F) (T := T) (N := N)) := fun x s hx => by
  rcases x with ((z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | c) | c
  · exact ⟨call (R := Reply S F T N) (.inl (.inl (.oracle z))), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  all_goals cases hx
variable {B : QuantumAdversary S F T N}
theorem caps (u : B.Caps (isOracle F T N) 1 q d h) : (B.inside (swap S F T N)).Caps (isOracle F T N) 1 q d h :=
  ⟨u.1, fun _ => caps_serve (h := host) (fun x s => (host_calls x s).1)
    (fun _ s v => mul_one 1 ▸ Quantum.plain_served pointwise v s) (u.2 _) _⟩
theorem alike (u : B.Caps (isOracle F T N) 1 q d h) (y) : Alike ((swap S F T N).run B.shadow y) ((B.inside (swap S F T N)).shadow y) := by
  generalize e : swap S F T N = c
  have pw : Law.Pointwise (isOracle F T N) (isOracle F T N) 1 c.host := e ▸ pointwise
  refine (congrArg (Alike _) (Quantum.shadow_after (c.first y) _ B.start)).mpr ?_
  exact Alike.bind_right _ fun v => Quantum.shadow_serve c.last (u.2 v.1) (fun f w => Quantum.stays_plain pw w) _ _
theorem quantum_transfer (u : B.Caps (isOracle F T N) 1 q d h) (test new) :
    chance S F T N test new B.shadow = After.chance S F T N test new (B.inside (swap S F T N)).shadow :=
  (transfer test new _).trans (Prog.Same.pr (.right _ fun _ => .left (.serve (.of_alike (alike u _)) _ _) _) _)
theorem counts_hold : Counts := fun _ _ _ _ _ => ⟨fun _ _ _ => bounded, fun _ _ _ _ M ⟨a, b, c, u, m⟩ =>
  ⟨⟨a, b, c, caps u, fun x => ((alike u x).calls_iff M).1 (sends (m x))⟩, alike u⟩⟩
theorem bounds {D : Drift S} {table Correct} (k : After.Bounds D table Correct) : Bounds D table Correct :=
  fun E F T N A ε qH M a b c e r u =>
  have v := k E F T N ((swap S F T N).run A) ε qH M a b c e r (bounded u)
  ⟨(transfer _ _ A).trans_le v.1, (transfer _ _ A).trans_le v.2.1, (transfer _ _ A).trans_le v.2.2.1,
    (transfer _ _ A).trans_le v.2.2.2.1, (transfer _ _ A).trans_le v.2.2.2.2⟩
theorem quantumBounds {D : Drift S} {table Correct} (k : Steady.Bounds D table Correct) : QuantumBounds D table Correct :=
  fun E F T N B ε q d h M a b c e r u m =>
  have v := k E F T N (B.inside (swap S F T N)) ε q d h M a b c e r (caps u) fun x => ((alike u x).calls_iff M).1 (sends (m x))
  ⟨(quantum_transfer u _ _).trans_le v.1, (quantum_transfer u _ _).trans_le v.2.1, (quantum_transfer u _ _).trans_le v.2.2.1,
    (quantum_transfer u _ _).trans_le v.2.2.2.1, (quantum_transfer u _ _).trans_le v.2.2.2.2⟩
end Graupel.Adaptive.After.Refused
