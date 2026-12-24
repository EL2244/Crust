import Graupel.Reshare.Refused.Proof.Foretold
import Graupel.Reshare.Refused.Statement.Dealt
import Graupel.Reshare.Main
import Graupel.Reshare.Release.Main
import Graupel.Reshare.Strong.Main
/-! # The bounds from a dealt key -/
noncomputable section
namespace Graupel.Reshare.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {α : Type}

theorem finished_heeded (w : Log (scheme F)) (no) : Finished (w.heeded no) = Finished w := by
  funext y c r
  simp only [Finished, started_sign, noted_heeded, mem_heeded, Event.Refused, not_false_eq_true, and_true]
theorem released_heeded' (l) (w : Log (scheme F)) (no) : Release.Released l (w.heeded no) = Release.Released l w := by
  funext y z c r
  simp only [Release.Released, finished_heeded, started_sign]
theorem unsigned_heeded (l) (w : Log (scheme F)) (no f) (u : Release.Unsigned F l w f) : Release.Unsigned F l (w.heeded no) f :=
  fun y z => by rw [released_heeded']; exact new_heeded (u y z)
theorem forged_below (l) (f) (g : Config (scheme F)) (no) :
    ((model F).forged 4 (Release.Unsigned F l) f g).Le (((model F).forged 4 (Release.Unsigned F l)).heeded no f g) := by
  unfold Goal.heeded Model.forged Model.valid
  simp only [LawfulMonad.bind_assoc, pure_bind]
  exact Prog.Le.bind fun _ => Prog.Le.ret fun a => ⟨⟨a.1.1, protects_heeded a.1.2⟩, unsigned_heeded _ _ _ _ a.2⟩
theorem moment_heeded (moment) (w : Log (scheme F)) (no f) (u : Unsigned F moment w f) : Unsigned F moment (w.heeded no) f := by
  cases moment
  · exact fun y => by rw [released_heeded]; exact new_heeded (u y)
  · exact fun y => by rw [finished_heeded]; exact new_heeded (u y)
theorem forge_eq (moment) (A : Adversary F) : forge F C moment A = Reshare.forge F moment C ((sieve F C).run A) :=
  exact _ _ _ _ _ (model F) (refusal F) C (foretold E L kem F C) _ _ A
attribute [local irreducible] Model.adv Model.forged Goal.heeded in
theorem forge_le (moment) (A : Adversary F) : Reshare.forge F moment C A ≤ forge F C moment A :=
  forged_le (M := model F) (P := Unsigned F moment) 4 (fun w f => moment_heeded moment w _ f) _ C A
theorem quiet : Quiet fun g : Config (scheme F) => Release.entries F fun s => (g.state s).1 :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ x => by rcases x with _ | x | x; exacts [rfl, by cases x <;> rfl, rfl], fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
attribute [local irreducible] Model.answer Model.forged Goal.heeded in
theorem release_eq (A : Adversary F) : forgeAtRelease F C A = Release.forge F C ((sieve F C).run A) := by
  have := recorded_play (foretold E L kem F C) quiet (fun l => (model F).forged 4 (Release.Unsigned F l)) A
  simp only [LawfulMonad.bind_assoc] at this
  exact this.pr _
attribute [local irreducible] Model.answer Model.forged Goal.heeded in
theorem release_le (A : Adversary F) : Release.forge F C A ≤ forgeAtRelease F C A :=
  Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun _ => forged_below _ _ _ _)
theorem forge_alike {A A' : Adversary F} (moment) (e : ∀ x, Alike (A x) (A' x)) :
    Reshare.forge F moment C A = Reshare.forge F moment C A' :=
  Prog.Same.pr (.left (.right _ fun _ => .serve (.of_alike (e _)) _ _) _) _
theorem release_alike {A A' : Adversary F} (e : ∀ x, Alike (A x) (A' x)) : Release.forge F C A = Release.forge F C A' :=
  Prog.Same.pr (.right _ fun _ => .left (.serve (.of_alike (e _)) _ _) _) _
theorem success_alike {Q : Type} {R : Q → Type} (G : Strong.Course F R) (win : Strong.Win E L kem α) {A A' : Given F → Prog Q R α}
    (e : ∀ x, Alike (A x) (A' x)) : G.success win A = G.success win A' :=
  Prog.Same.pr (.right _ fun _ => .right _ fun _ => .left (.serve (.of_alike (e _)) _ _) _) _
theorem course_serve (e : Strong.Dealt.Rule F) (κ) (p : Prog (Move (scheme F)) Move.Reply α) (s : Config (scheme F) × List (Release.Entry L)) :
    p.serve (Strong.Dealt.course F C e).answer (κ, s) = (fun r => (r.1, κ, r.2)) <$>
      p.serve (noted (model F) fun g => e κ fun s => (g.state s).1) s :=
  Witness.Pg.serve_simulate (Strong.Dealt.course F C e).answer _ (fun s => (κ, s))
    (fun x s => by simp only [noted, Functor.map_map]; rfl) p s
theorem points_with (e : Strong.Dealt.Rule F) (q : ∀ κ, Quiet fun g : Config (scheme F) => e κ fun s => (g.state s).1)
    (win : Strong.Win E L kem α) (A : Given F → Prog (Move (scheme F)) (Moves F) α) :
    (Strong.Dealt.course F C e).success (heeded win) A = (Strong.Dealt.course F C e).success win ((sieve F C).run A) := by
  refine Prog.Same.pr (.right _ fun k => .right _ fun y => ?_) _
  have := recorded (M := model F) (R := refusal F) (C := C) Named.answer Named.foretold (q y.1) (fun l a g => win F l a g.log) A
    ((y.1.table, k.1), fun i => if i ∈ C then some (cores F k.1 y.1.table y.2 i, k.2 i, k.1) else none) _ _
    (named_cores k.1 y.1.table y.2 k.2 _)
  refine (Prog.Same.of_eq ?_).trans (this.trans (.of_eq ?_))
  · exact (congrArg (· >>= _) (course_serve ..)).trans (bind_map_left ..)
  · refine Eq.symm ?_
    exact (congrArg (· >>= _) (course_serve ..)).trans (bind_map_left ..)
theorem points_eq (win : Strong.Win E L kem α) (A : Given F → Prog (Move (scheme F)) (Moves F) α) :
    (Strong.Dealt.course F C (Strong.Dealt.onCiphertexts F)).success (heeded win) A =
      (Strong.Dealt.course F C (Strong.Dealt.onCiphertexts F)).success win ((sieve F C).run A) :=
  points_with _ (fun _ => quiet) win A
theorem quiet_clear (κ) : Quiet fun g : Config (scheme F) => Release.clearEntries F κ fun s => (g.state s).1 :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ x => by rcases x with _ | x | x; exacts [rfl, by cases x <;> rfl, by cases x <;> rfl],
    fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
theorem quiet_test (test κ) : Quiet fun g : Config (scheme F) => AfterKeygen.entries F test κ fun s => (g.state s).1 :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ x => by rcases x with _ | x | x; exacts [rfl, by cases x <;> rfl, by cases x <;> rfl],
    fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
attribute [local irreducible] rings dealt Prog.via keyGen in
theorem clear_eq (A : Adversary F) : forgeInClear F C A = Release.forgeWith F C ((sieve F C).run A) (Release.clearEntries F) :=
  Prog.Same.pr (.right _ fun _ => .right _ fun κ => .right _ fun _ => recorded (M := model F) (R := refusal F)
    (I := Named (F := F) (dealtName F)) Named.answer Named.foretold (quiet_clear κ)
    (fun l => (model F).forged 4 (Release.Unsigned F l)) A (_, _) _ _ (named_cores _ _ _ _ _)) _
theorem Bounded.sieve {A : Adversary F} {qH M} (b : Bounded F A qH M) : Bounded F ((sieve F C).run A) qH M :=
  fun x => ⟨run_law (b x).1, run_law (b x).2⟩
theorem listed_sieve {A : Strong.Lister F (Moves F)} {qH M n} (b : Strong.Bounded Move.isOracle A qH M n) :
    Strong.Bounded Move.isOracle ((sieve F C).run A) qH M n := fun x => ⟨run_law (b x).1, run_law (b x).2.1, run_leaves (b x).2.2⟩
theorem transfers : Transfers := fun _ _ _ _ _ =>
  ⟨fun A => ⟨fun m => ⟨forge_eq m A, forge_le m A⟩, ⟨release_eq A, release_le A⟩, clear_eq A, fun _ _ => Bounded.sieve⟩,
    fun A => ⟨fun e m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      obtain rfl | rfl | rfl := m
      exacts [points_eq _ A, points_with _ quiet_clear _ A, points_with _ (quiet_test _) _ A], fun _ _ _ => listed_sieve⟩⟩
section
variable {B : Quantum.Attacker (Given F) (Move (scheme F)) (Moves F) α} {q d h M : ℕ}
theorem caps (u : B.Caps Move.isOracle 1 q d h) : (B.inside (sieve F C)).Caps Move.isOracle 1 q d h :=
  inside_caps (M := model F) (R := refusal F) u
theorem alike (u : B.Caps Move.isOracle 1 q d h) (x) : Alike ((sieve F C).run B.shadow x) ((B.inside (sieve F C)).shadow x) :=
  inside_alike (M := model F) (R := refusal F) (C := C) (B := B) u x
theorem sends (u : B.Caps Move.isOracle 1 q d h) {o x} (c : Law.Calls o (B.shadow x) M) :
    Law.Calls o ((B.inside (sieve F C)).shadow x) M :=
  inside_calls (M := model F) (R := refusal F) (C := C) (B := B) u c
theorem lists (u : B.Caps Move.isOracle 1 q d h) {P} (l : ∀ x, Leaves P (B.shadow x)) (x) :
    Leaves P ((B.inside (sieve F C)).shadow x) :=
  inside_leaves (M := model F) (R := refusal F) (C := C) (B := B) u l x
end
attribute [local irreducible] Strong.Course.success Strong.Solvers.terms Strong.Solvers.outer Quantum.Attacker.inside
  Quantum.Attacker.shadow Quantum.Code.run Strong.Dealt.solvers Strong.Dealt.course forge Reshare.forge bound quantumBound
  forgeAtRelease Release.forge Quantum.Attacker.Caps Law.Calls Leaves
theorem unforgeable : Unforgeable := fun E L kem F C ε A qH M a b c u =>
  (forge_eq _ A).trans_le (Reshare.unforgeable E L kem F C ε _ qH M a b c u.sieve)
theorem atLastMessage : UnforgeableAtLastMessage := fun E L kem F C ε A qH M a b c u =>
  (forge_eq _ A).trans_le (Reshare.unforgeable_at_last_message E L kem F C ε _ qH M a b c u.sieve)
theorem atRelease : UnforgeableAtRelease := fun E L kem F C ε A qH M a b c u =>
  (release_eq A).trans_le (Reshare.unforgeable_at_release E L kem F C ε _ qH M a b c u.sieve)
theorem byPoints : ByPoints := fun E L kem F C ε A qH M n a b c u =>
  (points_eq _ A).trans_le (Reshare.by_points E L kem F C ε _ qH M n a b c (listed_sieve u))
theorem quantumUnforgeable : QuantumUnforgeable := fun E L kem F C ε B q d h M a b c u =>
  ((forge_eq _ _).trans (forge_alike _ (alike u.1))).trans_le
    (Reshare.quantum_unforgeable E L kem F C ε (B.inside (sieve F C)) q d h M a b c (caps u.1) fun x => sends u.1 (u.2 x))
theorem quantumAtLastMessage : QuantumUnforgeableAtLastMessage := fun E L kem F C ε B q d h M a b c u =>
  ((forge_eq _ _).trans (forge_alike _ (alike u.1))).trans_le (Reshare.quantum_unforgeable_at_last_message E L kem F C ε
    (B.inside (sieve F C)) q d h M a b c (caps u.1) fun x => sends u.1 (u.2 x))
theorem quantumAtRelease : QuantumUnforgeableAtRelease := fun E L kem F C ε B q d h M a b c u =>
  ((release_eq _).trans (release_alike (alike u.1))).trans_le (Reshare.quantum_unforgeable_at_release E L kem F C ε
    (B.inside (sieve F C)) q d h M a b c (caps u.1) fun x => sends u.1 (u.2 x))
theorem quantumByPoints : QuantumByPoints := fun E L kem F C ε B q d h M n a b c u =>
  ((points_eq _ _).trans (success_alike _ _ (alike u.1))).trans_le
    (Reshare.quantum_by_points E L kem F C ε (B.inside (sieve F C)) q d h M n a b c
      ⟨caps u.1, fun x => ⟨sends u.1 (u.2 x).1, lists u.1 (fun x => (u.2 x).2) x⟩⟩)
end Graupel.Reshare.Refused
