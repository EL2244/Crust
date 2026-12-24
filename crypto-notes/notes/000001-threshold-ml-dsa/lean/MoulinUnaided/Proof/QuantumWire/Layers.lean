import MoulinUnaided.Statement.QuantumWire
import MoulinUnaided.Proof.Quantum.Solvers
import MoulinUnaided.Proof.Light
import Moulin.IdealSigner.Proof.Cheap
import Common.Channels.Quantum.Proof.Named
import Common.Hops.Main
/-! # The three layers of a solver: what they read, and what a step costs -/
noncomputable section
namespace MoulinUnaided.QuantumWire
open Classical Common Common.Hop Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting
open Common.Channels.Quantum (quantumMove simLayer quantumMove_cases sim_reads sim_steps QSim looking Moves SimProg)
open IdealSigner (Oracle Instance Output State Table)

/-! ## The simulator of the channels -/
section
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
theorem looking_quiet {β : Type} (p : SimProg ρ Γ β) : (looking (P := P) p).Calls (onBelow Move.isOracle) 0 := by
  induction p with
  | ret => trivial
  | draw q k ih => exact ih
  | ask x k ih => cases x <;> exact ⟨le_rfl, fun _ => ih _⟩
theorem answer_quiet (s : QSim Γ) (b : ℕ) (x : Move (Real P Γ)) (hx : ¬ quantumMove x) : (s.answer b x).Calls (onBelow Move.isOracle) 0 := by
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩
  · exact absurd rfl hx
  · refine (looking_quiet _).bind_le (b := 0) (fun r => ⟨le_rfl, fun o => ?_⟩) le_rfl
    cases o with
    | none => trivial
    | some o => exact (looking_quiet _).bind_le (fun _ => .pure _ 0) le_rfl
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases y
    case G => exact absurd rfl hx
    all_goals
      simp only [QSim.answer]
      split_ifs
      exacts [(looking_quiet _).map, trivial]
/-- The simulator makes no call of an oracle of its own. -/
theorem sim_quiet (b : ℕ) : (simLayer (P := P) (Γ := Γ) (α := α) b).Steps quantumMove (onBelow Move.isOracle) (fun _ => True) 0 :=
  ⟨fun _ => trivial, fun x s hx _ => spends_of (answer_quiet s b x hx).law (Hop.leaves_true _), fun _ _ _ => trivial⟩
theorem sim_moves' (b : ℕ) : (simLayer (P := P) (Γ := Γ) (α := α) b).Steps quantumMove (onBelow (!Move.isOracle ·))
    (fun s => Channels.Quantum.Sized s.loc) (b + 3) :=
  ⟨fun _ _ _ h => by simp [QSim.init, Suite.Local.init] at h, fun x s hx h => spends_of
    (Channels.Quantum.answer_moves s b x hx).law (Channels.Quantum.answer_sized s b x hx h), fun _ _ _ => trivial⟩
end

/-! ## The reduction over the board -/
variable (f : Functions) (Q : Caps) (C : Finset ℕ)
theorem board_facts : (∀ A, (board Q C).run A = reduction Q C A) ∧
    (board Q C).Steps Move.isOracle (Sum.elim IdealSigner.Call.isOracle fun _ => true) (fun _ => True) 462 ∧
    (board Q C).Steps Move.isOracle (onBelow (!IdealSigner.Call.isOracle ·)) (fun _ => True) 96 := by
  obtain ⟨run, -, -, a, b⟩ := lightHosts Quantum.Start _ _ (Forgery τ) Output (Quantum.code Q C).σ _ _ _ _ _ _ _
    (((), fun i => if i ∈ C then some .init else none),
      ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩,
      .init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩)
    (fun r => ⟨some (r.1.msg, r.1.sig), r.2.2.2.guesses⟩) (Quantum.code_light Q C)
  refine ⟨fun A => funext fun _ => (run A).trans ?_, a, b⟩
  rw [Quantum.code_run]
  exact (bind_pure_comp _ _).symm
theorem board_reads : (board Q C).Reads Move.isOracle IdealSigner.Call.isOracle (fun _ => ()) (fun _ => forward Q) id := by
  refine ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩ <;> cases x <;> cases hx
  · rfl
  · exact ⟨rfl, le_rfl, fun _ => trivial⟩
theorem board_own : (board Q C).Steps Move.isOracle (onBelow IdealSigner.Call.isOracle) (fun _ => True) 462 := by
  obtain ⟨a, b, c⟩ := (board_facts Q C).2.1
  have e : (onBelow IdealSigner.Call.isOracle : IdealSigner.Call ⊕ (board Q C).Z → Bool) = Sum.elim IdealSigner.Call.isOracle fun _ => true :=
    funext fun | .inl _ => rfl | .inr z => z.elim
  exact e ▸ ⟨a, b, c⟩

/-! ## The simulator of the ideal signer -/
section
open IdealSigner
variable {β : Type} (last : Output → Instance → State × Table → IdealSigner.Code β) (K : IdealSigner.Caps)
theorem signer_reads : (IdealSigner.reduction K last).Reads Call.isOracle (fun _ => true) (fun u => (u.1, u.2.2)) reading (max · 1) := by
  refine ⟨?host, ?weigh⟩
  case host =>
    rintro u ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _) hx <;> (try cases hx) <;> obtain ⟨⟨i, sd⟩, σ, T⟩ := (u : IdealSigner.Held)
    · simp only [IdealSigner.reduction, simulate, reading, Functor.map_map]; rfl
    · simp only [IdealSigner.reduction, simulate, reading]; split_ifs <;> rfl
    · rfl
  case weigh =>
    rintro ⟨d, T⟩ ((y | r | ⟨s, w⟩) | _ | _ | _ | _ | _ | _ | _ | _) k hx <;> try cases hx
    · simp only [reading, Table.read]; cases T y; exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, trivial]
    · simp only [reading]; split_ifs; exacts [trivial, ⟨by omega, fun _ => trivial⟩]
    · exact ⟨by omega, fun _ => trivial⟩
theorem signer_steps (h : ∀ c o i u, Law.Calls c (last o i u) 64) : (IdealSigner.reduction K last).Steps Call.isOracle
    (Sum.elim (fun _ => true) fun _ => true) (fun u => Sound K u.1.1 u.2) 64 :=
  ⟨fun i => spends_of (fun _ _ => trivial) fun _ => sound_empty .., fun x u _ hu => spends_of
    (Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_simulate K _ _ _ x _) (by omega))) (leaves_bind (sound K _ _ x _ hu) fun _ h => h),
    fun o u _ => h _ _ _ _⟩
theorem calls_verdict (c o i u) : Law.Calls c (lastVerdict o i u) 64 := by
  refine Shared.Gauss.Core.calls_map _ ?_
  unfold wins; split
  · trivial
  refine calls_add (n := 6) (m := 58) ?_ fun _ => trivial
  cases o.forgery with
  | none => trivial
  | some f =>
    exact calls_add (n := 4) (m := 2) (calls_add (m := 0) (calls_add (n := 3) (m := 1) (Shared.Gauss.Core.calls_recompute (calls_read c _) ..)
      fun _ => calls_add (m := 0) (calls_read ..) fun _ => trivial) fun _ => trivial) fun _ =>
      calls_add (m := 0) (Proof.Chain.calls_digest (calls_read c _) ..) fun _ => trivial
theorem calls_target (c o i u) : Law.Calls c (lastTarget o i u) 64 := by
  unfold lastTarget; split
  exacts [Shared.Gauss.Core.calls_map _ (Law.calls_mono (Shared.Gauss.Core.calls_recompute (calls_read c _) ..) (by omega)), trivial]
end

/-! ## The solvers -/
variable {β : Type} {last : Output → Instance → State × Table → IdealSigner.Code β}
theorem solver_run (A) : (solver f Q C last).run A = (IdealSigner.reduction Q.signer last).run (caller f Q C A) := by
  rw [solver, Hop.composes, Hop.composes, (board_facts Q C).1]; rfl
theorem solves [Nonempty β] (h : ∀ c o i u, Law.Calls c (last o i u) 64) : Solves last := fun f Q C => by
  have r₂ := (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (board_reads Q C)).2.1 _ _ _ _ _ _ _ _ _ _ (signer_reads last Q.signer)
  have r := (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sim_reads (τ := τ) (P := protocol Q) (Γ := suite f) (α := Forgery τ) 2)).2.1
    _ _ _ _ _ _ _ _ _ _ r₂
  have s₂ := Hop.stepsCompose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (signer_reads last Q.signer)).1 (board_facts Q C).2.1 (board_facts Q C).2.2 (signer_steps last Q.signer h)
  have s := Hop.stepsCompose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r₂).1
    (sim_steps (τ := τ) (P := protocol Q) (Γ := suite f) (α := Forgery τ) 2) (sim_moves' 2) s₂
  have r' : (solver f Q C last).Reads (quantumMove (τ := τ)) (fun _ => true) (fun s => (Channels.Quantum.data (τ := τ) s.1, s.2.2.1, s.2.2.2.2))
      (fun t x => (Channels.Quantum.ans (τ := τ) t.1 x).via (Hop.readsBoth (fun u y => (forward Q y).via (Hop.readsBoth IdealSigner.reading u)) t.2))
      (fun k => max (max k 1) 2) := ⟨r.host, fun t => r.weigh (t.1, (), t.2)⟩
  have := Hop.reduces_layer _ _ _ _ _ _ _ _ _ (solver f Q C last) _ _ _ (fun t => {y | t.2.2 y ≠ none}.encard ≤ (16 * Q.attempts : ℕ)) _
    [Octets 64, Bits, Out, Mat, Weights] _ _ 40532 4 r' s
    (fun u hu => hu.2.2.few.trans (by exact_mod_cast Nat.mul_le_mul_left 16 hu.2.2.cap)) ⟨?flat, ?kinds⟩
    (Hop.small_of_kinds [Out, Mat, Weights, Option (suite f).Com] (by
      simp only [List.forall_mem_cons]; exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, nofun⟩) ?small)
    (Hop.small_const Out) (.inl le_rfl)
  · rwa [show (solver f Q C last).run = fun A => (IdealSigner.reduction Q.signer last).run (caller f Q C A) from
      funext (solver_run f Q C)] at this
  case flat =>
    rintro ((_ | _) | z | _ | _ | _)
    case inr.inl => exact z.elim
    all_goals exact ⟨inferInstanceAs (Fintype (_ → _)), inferInstanceAs (Nonempty (_ → _)), rfl⟩
  case kinds =>
    rintro ((_ | _) | z | _ | _ | _)
    exacts [.head _, .tail _ (.head _), z.elim, .tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _))),
      .tail _ (.tail _ (.tail _ (.tail _ (.head _))))]
  case small =>
    refine quantumMove_cases (fun y => ?_) fun _ _ _ _ => .tail _ (.tail _ (.tail _ (.head _)))
    rcases y with _ | _ | _
    exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))]
instance : Nonempty Sig := ⟨⟨[], 0, fun _ => false⟩⟩
variable {pre S N} {F : (Instance → World.rom.Prog β) → Instance → World.rom.Prog (Bytes × Sig)} {Z : Type} {V : Z → Type}
theorem carry_host : (carry pre S N F V).host = Quantum.widen := funext fun | .inl _ => rfl | .inr _ => rfl
theorem carry_pointwise : Law.Pointwise (Sum.elim (fun _ => true) fun _ => true) (Sum.elim Sum.isLeft fun _ => true) 1
    (carry pre S N F V).host
  | .inl y, _, _ => ⟨.ask (.inl (.inl y)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | .inr z, _, _ => ⟨.ask (.inr z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem carry_run (ν : (z : Z) → PMF (V z)) (hF : ∀ D k, F D k = D k >>= fun b => F (fun _ => pure b) k)
    (D : Instance → Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) β) (k) : aside ν ((carry pre S N F V).run D k) =
      LowBits.reduce .rom pre S N (LowBits.silent .rom (F fun i => aside ν (D i))) k := by
  unfold Code.run
  rw [carry_host]
  refine (Quantum.widen_run ν (each N fun _ => LowBits.probe .rom pre k) _ D fun b k => F (fun _ => pure b) k).trans ?_
  exact congrArg (Prog.bind _) (funext fun rows => congrArg (Prog.via _) (hF (fun i => aside ν (D i)) _).symm)
theorem carries {w} (l : Solves last) (hF : ∀ D k, F D k = D k >>= fun b => F (fun _ => pure b) k)
    (hw : ∀ b k, (F (fun _ => pure b) k).Calls (fun _ => true) w) : Carries last pre S N F w := fun f Q C 𝒜 n q d h M u => by
  have r := (((l f Q C).2.2.2.2.2.2 𝒜 q d h M u.2.1).1 u.1).1
  have a (i) : Same ((IdealSigner.reduction Q.signer last).run (caller f Q C 𝒜.shadow) i)
    (aside (solver f Q C last).ν ((𝒜.through (solver f Q C last)).shadow i)) := (r i).1
  have m : (𝒜.through (solver f Q C last)).Meets (fun _ => false) (Law.Plain (Sum.elim (fun _ => true) fun _ => true) · 2) q d 0 :=
    ⟨u.1.1, fun i => (r i).2.1.2 ()⟩
  have live (i) : ((𝒜.through (solver f Q C last)).tree i).Live (Sum.elim (fun _ => true) fun _ => true) 𝒜.start (calls h M) := (r i).2.2.2
  refine ⟨fun k => ?_, ⟨m.1, fun k => caps_after_none fun y => caps_serve _ (m.2 y.1)
    (fun f s v => plain_served carry_pointwise v s) _⟩, fun k => ?_⟩
  · have b : Alike ((carry pre S N F _).run (𝒜.through (solver f Q C last)).shadow k)
        (((𝒜.through (solver f Q C last)).inside (carry pre S N F _)).shadow k) := by
      refine (congrArg (Alike _) (shadow_after _ _ _)).mpr ?_
      exact Alike.bind_right _ fun y => shadow_serve _ (m.2 y.1) (fun f v => stays_plain carry_pointwise v) _ _
    refine Prog.Same.trans ?_ (.of_alike (Alike.fmap (Alike.serve_left b _ _) _))
    refine Prog.Same.trans ?_ (.of_eq (carry_run _ hF _ k).symm)
    refine Prog.Same.right _ fun rows => Prog.Same.via ?_ _
    exact (Prog.Same.of_eq (hF _ _)).trans ((Prog.Same.left (a _) _).trans (.of_eq (hF (fun i => aside (solver f Q C last).ν
      ((𝒜.through (solver f Q C last)).shadow i)) _).symm))
  · rw [add_assoc]
    refine live_after (Law.spends_map.2 ((Law.calls_iff.1 (Quantum.calls_up ?_)).imp fun _ _ _ => (Quantum.live_passed (by rintro (_ | _) <;> rfl)
      carry_pointwise (fun b k => ?_) (m.2 _) (live _)).mono (Nat.le_add_left ..)))
    · refine (Prog.Calls.each (a := 1) fun _ => ?_).mono (by omega)
      refine fun m => ⟨Nat.zero_le _, ?_⟩
      rintro (_ | s)
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · refine law_mono (Prog.Calls.via (k := 1) (fun y => ?_) (hw b k)).law (by omega)
      exact ⟨le_rfl, fun _ => trivial⟩
theorem solvers : Solvers :=
  ⟨⟨solves fun _ _ _ _ => trivial, solves fun _ _ _ _ => trivial, solves calls_verdict, solves calls_target⟩, fun pre S N L =>
    ⟨carries (solves fun _ _ _ _ => trivial) (fun D k => (bind_pure _).symm) fun _ _ => trivial,
      carries (solves fun _ _ _ _ => trivial) (fun _ _ => rfl) fun b k => Prog.Calls.sample_bind fun m => Prog.Calls.bind_le
        (Prog.Calls.sign (k := 1) (fun _ => Prog.Calls.call_one _) 55 L k.1 b m) (fun _ => Prog.Calls.pure _ 0) (by omega)⟩⟩
end MoulinUnaided.QuantumWire
