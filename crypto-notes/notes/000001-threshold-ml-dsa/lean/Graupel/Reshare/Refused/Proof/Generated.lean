import Graupel.Reshare.Refused.Proof.Dealt
import Graupel.Reshare.Refused.Proof.Left
import Graupel.Reshare.Refused.Statement.Generated
import Graupel.IdealKeygen.Resharing.Main
/-! # The bounds after the ideal key generation -/
noncomputable section
namespace Graupel.Reshare.Refused.Generated
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof
open Graupel.Tamper.Release (Test Opens)
open Graupel.IdealKeygen (Correct fill Choice)
open AfterKeygen (Phase title view dealing isOracle Rings entries handles changed machines)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {α β : Type} {test : Test E}
  {k : Rings L kem} {x : Party → RQ}

variable (F C) in
/-- The sieve's answers. -/
def answers (y : AfterKeygen.Call F) (s : Watch F) : Prog (AfterKeygen.Call F) (Replies F) (Replies F y × Watch F) :=
  (sieve F C (α := Unit)).host y s
theorem run_eq' (A : Given F → Prog (AfterKeygen.Call F) (Replies F) α) (y) :
    (sieve F C).run A y = Prod.fst <$> (A y).serve (answers F C) (.dealt y.1) := rfl
theorem answers_running (y h w) : answers F C (.inl (.inl y)) (.running h w) = (fun r => (r.1, .running h r.2)) <$>
    (host (model F) (forecast F h) y w).via fun z => call (R := Replies F) (.inl (.inl z)) := rfl
theorem answers_form (y s) : (∃ v, answers F C y s = pure v) ∨ ∃ f, answers F C y s = f <$> call y := by
  rcases y with (y | d) | c <;> rcases s with p | p | ⟨h, w⟩
  case inl.inl.running =>
    rw [answers_running]
    rcases host_form (M := model F) (R := forecast F h) y w with ⟨v, e⟩ | ⟨f, e⟩ <;> rw [e]
    exacts [.inl ⟨_, rfl⟩, .inr ⟨fun r => ((f r).1, .running h (f r).2), rfl⟩]
  all_goals exact .inr ⟨_, rfl⟩
theorem answers_calls (o : AfterKeygen.Call F → Bool) (y s) : Law.Calls o (answers F C y s) (o y).toNat := by
  rcases answers_form (C := C) y s with ⟨v, e⟩ | ⟨f, e⟩ <;> rw [e]
  exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
theorem run_law' {A : Given F → Prog (AfterKeygen.Call F) (Replies F) α} {o n y} (u : Law.Calls o (A y) n) :
    Law.Calls o ((sieve F C).run A y) n := by
  rw [run_eq']
  exact Law.calls_map.2 (Law.calls_mono (calls_serve (k := 1) (fun y s => by simpa using answers_calls o y s) u _) (by omega))
theorem run_leaves' {A : Given F → Prog (AfterKeygen.Call F) (Replies F) α} {P y} (u : Leaves P (A y)) :
    Leaves P ((sieve F C).run A y) := by
  rw [run_eq']
  exact Leaves.map _ (leaves_serve u _ _)
theorem pointwise : Law.Pointwise (isOracle F) (isOracle F) 1 (answers F C) := fun y s hy => by
  rcases y with ((z | _ | _ | _) | d) | c
  case inl.inl.oracle => exact ⟨call (R := Replies F) (.inl (.inl (.oracle z))), ⟨rfl, one_pos, fun _ => trivial⟩, by cases s <;> rfl⟩
  all_goals cases hy
section
variable {B : Quantum.Attacker (Given F) (AfterKeygen.Call F) (Replies F) α} {j q d n : ℕ}
theorem caps' (u : B.Caps (isOracle F) j q d n) : (B.inside (sieve F C)).Caps (isOracle F) j q d n :=
  ⟨u.1, fun _ => caps_serve (answers_calls _) (fun _ s v => mul_one j ▸ Quantum.plain_served pointwise v s) (u.2 _) _⟩
theorem alike' (u : B.Caps (isOracle F) j q d n) (y) : Alike ((sieve F C).run B.shadow y) ((B.inside (sieve F C)).shadow y) :=
  Quantum.shadow_serve (sieve F C).last (u.2 y) (fun _ w => Quantum.stays_plain pointwise w) _ _
theorem leaves' {P} (l : ∀ y, Leaves P (B.shadow y)) (y) : Leaves P ((B.inside (sieve F C)).shadow y) := leaves_tree _ (l y) _
theorem calls' (u : B.Caps (isOracle F) j q d n) {o m y} (c : Law.Calls o (B.shadow y) m) :
    Law.Calls o ((B.inside (sieve F C)).shadow y) m := ((alike' u y).calls_iff m).1 (run_law' c)
end

/-! ## The sieve plays the game -/
theorem served_running (κ h' y w g l f) (R : Refusal (scheme F)) :
    ((host (model F) R y w).via fun z => call (R := Replies F) (.inl (.inl z))).serve (AfterKeygen.answer F C test k x)
      (.running κ h' g l f) = (fun r => (r.1, Phase.running κ h' r.2 (entries F test κ (fun s => (g.state s).1) y r.1.1 ++ l)
        (handles F (fun s => (g.state s).1) y r.1.1 ++ f))) <$> (host (model F) R y w).serve (model F).answer g := by
  have pass (φ : y.Reply → y.Reply × Log (scheme F)) (keeps : ∀ r, (φ r).1 = r) :
      ((φ <$> call y).via fun z => call (R := Replies F) (.inl (.inl z))).serve (AfterKeygen.answer F C test k x)
      (.running κ h' g l f) = (fun r => (r.1, Phase.running κ h' r.2 (entries F test κ (fun s => (g.state s).1) y r.1.1 ++ l)
        (handles F (fun s => (g.state s).1) y r.1.1 ++ f))) <$> (φ <$> call y).serve (model F).answer g := by
    rw [Witness.Pg.via_map, show (call y).via _ = call (R := Replies F) (.inl (.inl y)) from rfl, serve_map, serve_map, serve_call,
      serve_call, Functor.map_map]
    simp only [keeps, AfterKeygen.answer, Functor.map_map]
  rcases y with z | ⟨i, run, y⟩ | i | ⟨c, y⟩ <;> simp only [host, Model.sieve]
  · exact pass _ fun _ => rfl
  · split_ifs with c t
    · obtain ⟨a, b, d, rfl⟩ : ∃ a b d, y = .inl (.reshare a b d) := by
        rcases y with (_ | _ | _ | _ | _) | _
        all_goals first | exact ⟨_, _, _, rfl⟩ | exact t.elim
      rfl
    · exact pass _ fun _ => rfl
    · rcases y with _ | (_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _) <;> rfl
  · split_ifs
    · exact pass _ fun _ => rfl
    · rfl
  · exact y.elim
variable (k) in
/-- The phase of the game that the adversary plays, beside what the sieve keeps and the phase of the game below. -/
def Tied (s : Phase F) (u : Watch F × Phase F) : Prop := u.2 = heeded s ∧ match s with
  | .dealt κ => u.1 = .dealt (fill 0 κ.table, k.1)
  | .drawn κ => u.1 = .drawn (κ.table, k.1)
  | .running _ h g _ _ => Named (fun t => F.hash (title h t)) g ∧ u.1 = .running h g.log
theorem draw_table (c : Choice) (κ) {κ'} (m : κ' ∈ (c.draw κ).support) :
    κ'.table = fill (κ'.table.bodiesSk, κ'.table.bodiesOk) (fill 0 κ.table) := by
  unfold Choice.draw at m
  simp only [Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := m
  rfl
theorem named_changed (d κ) : Named (fun t => F.hash (title d.handle t)) (changed F C d κ x k) := fun i => by
  unfold changed
  dsimp only
  rw [shown_start]
  refine ⟨rfl, rfl, rfl, ?_, fun _ => trivial⟩
  dsimp only [machines, cores]
  split_ifs <;> rfl
attribute [local irreducible] Model.answer Choice.draw in
theorem inStep' : InStep (AfterKeygen.answer F C test k x)
    (fun y u => (fun r => (r.1.1, r.1.2, r.2)) <$> (answers F C y u.1).serve (AfterKeygen.answer F C test k x) u.2) β (Tied k) := by
  rintro y s ⟨w, _⟩ κ κ' ⟨rfl, t⟩ u
  have pass (y s w) (φ : Replies F y → Replies F y × Watch F) (e : answers F C y w = φ <$> call y) (κ' : _ → Prog Oracles Oracles.Ans β) :
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (answers F C y w).serve (AfterKeygen.answer F C test k x) s) >>= κ' =
        AfterKeygen.answer F C test k x y s >>= fun r => κ' ((φ r.1).1, (φ r.1).2, r.2) := by
    rw [e, serve_map, serve_call, bind_map_left, bind_map_left]
  rcases s with a | a | ⟨a, h, g, l, f⟩ <;> dsimp only [heeded] at t ⊢
  · subst t
    rcases y with (y | d) | c
    · rw [pass _ _ _ (·, .dealt _) rfl]
      simp only [AfterKeygen.answer, bind_map_left]
      exact .right _ fun r => u r _ _ ⟨rfl, rfl⟩
    · exact u () _ _ ⟨rfl, rfl⟩
    · rw [pass _ _ _ _ rfl]
      simp only [AfterKeygen.answer, bind_map_left]
      exact .sample_right _ fun κ₁ m => u _ _ _ ⟨rfl, congrArg (fun t => Watch.drawn (t, k.1)) (draw_table c a m).symm⟩
  · subst t
    rcases y with (y | d) | c
    · rw [pass _ _ _ (·, .drawn _) rfl]
      simp only [AfterKeygen.answer, bind_map_left]
      exact .right _ fun r => u r _ _ ⟨rfl, rfl⟩
    · refine u () _ _ ⟨?_, named_changed d a, rfl⟩
      exact congrArg (fun w => Phase.running (d.moved a) d.handle { changed F C d a x k with log := w } [] [])
        (heeded_start (S := scheme F) (d.table a.table, k.1) C.toList (Sum.inr Reply.refused)).symm
    · exact u none _ _ ⟨rfl, rfl⟩
  · obtain ⟨n, rfl⟩ := t
    rcases y with (y | d) | c
    · rw [answers_running, serve_map, served_running]
      simp only [AfterKeygen.answer, bind_map_left]
      have := inStepOn (M := model F) (R := forecast F h) Named.answer Named.foretold y g _
        (fun r => κ (r.1, .running a h r.2 (entries F test a (fun s => (g.state s).1) y r.1 ++ l)
          (handles F (fun s => (g.state s).1) y r.1 ++ f)))
        (fun r => κ' (r.1, .running h r.2.1, .running a h r.2.2 (entries F test a (fun s => (g.state s).1) y r.1 ++ l)
          (handles F (fun s => (g.state s).1) y r.1 ++ f))) ⟨n, rfl⟩
        fun r g' _ ⟨n', e⟩ => e ▸ u r _ _ ⟨rfl, n', rfl⟩
      rwa [Common.Threshold.Refused.Proof.joined, bind_map_left] at this
    · exact u () _ _ ⟨rfl, n, rfl⟩
    · exact u none _ _ ⟨rfl, n, rfl⟩
theorem played (A : Given F → Prog (AfterKeygen.Call F) (Replies F) α) (κ) (φ : α → Phase F → Prog Oracles Oracles.Ans β) : Prog.Same
    ((A (view F (issued C k) κ.table x)).serve (AfterKeygen.answer F C test k x) (.dealt κ) >>= fun r => φ r.1 (heeded r.2))
    (((sieve F C).run A (view F (issued C k) κ.table x)).serve (AfterKeygen.answer F C test k x) (.dealt κ) >>= fun r => φ r.1 r.2) := by
  rw [run_eq', serve_map, serve_serve_pair, bind_map_left, bind_map_left]
  exact inStep'.serve _ ⟨rfl, rfl⟩ fun a s u t => .of_eq (congrArg (φ a) t.1.symm)
attribute [local irreducible] Prog.serve Prog.via Quantum.Code.run AfterKeygen.goal AfterKeygen.answer rings dealing Env.Pr closed in
theorem forge_eq' (A) : forge F C test A = AfterKeygen.forge F C test ((sieve F C).run A) := by
  unfold forge AfterKeygen.forge
  refine Prog.Same.pr ?_ _
  refine .right _ fun k => ?_
  refine .right _ fun y => ?_
  exact played (k := k) (x := y.2) A y.1 (AfterKeygen.goal F)
theorem forged_map_le {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (level P no f) (g : Config S) (a b : Prop)
    (h : P g.log f → P (g.log.heeded no) f) : ((fun v => a ∧ b ∧ v) <$> M.forged level P f g).Le
      ((fun v => a ∧ b ∧ v) <$> M.forged level P f { g with log := g.log.heeded no }) := by
  unfold Model.forged Model.valid
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  exact Prog.Le.bind fun _ => Prog.Le.ret fun u => ⟨u.1, u.2.1, ⟨u.2.2.1.1, protects_heeded u.2.2.1.2⟩, h u.2.2.2⟩
attribute [local irreducible] Model.forged Prog.Le in
theorem goal_le (f) (s : Phase F) : (AfterKeygen.goal F f s).Le (AfterKeygen.goal F f (heeded s)) := by
  rcases s with a | a | ⟨a, h, g, l, formed⟩
  iterate 2 exact .refl _
  exact forged_map_le (model F) 4 (Release.Unsigned F l) _ f g _ _ (unsigned_heeded _ _ _ _)
theorem forge_le' (A) : AfterKeygen.forge F C test A ≤ forge F C test A :=
  Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun _ => goal_le _ _)
theorem course_serve' (p : Prog (AfterKeygen.Call F) (Replies F) α) (s : Phase F) :
    p.serve (Strong.Generated.course F C test).answer ((k, x), s) = (fun r => (r.1, (k, x), r.2)) <$>
      p.serve (AfterKeygen.answer F C test k x) s :=
  Witness.Pg.serve_simulate (Strong.Generated.course F C test).answer _ (fun s => ((k, x), s)) (fun _ _ => rfl) p s
theorem success_eq (win : Strong.Win E L kem α) (A : Given F → Prog (AfterKeygen.Call F) (Replies F) α) :
    (Strong.Generated.course F C test).success (Refused.heeded win) A =
      (Strong.Generated.course F C test).success win ((sieve F C).run A) := by
  refine Prog.Same.pr (.right _ fun k => .right _ fun y => ?_) _
  have := played (C := C) (test := test) (k := k) (x := y.2) A y.1 fun a s =>
    ((Strong.Generated.course F C test).ended ((k, y.2), s)).elim (pure False) fun e => win e.1 e.2.2 a e.2.1
  refine (Prog.Same.of_eq ?_).trans (this.trans (.of_eq ?_))
  · refine ((congrArg (· >>= _) (course_serve' ..)).trans (bind_map_left ..)).trans (congrArg _ (funext fun r => ?_))
    rcases r with ⟨a, _ | _ | ⟨κ, h, g, l, f⟩⟩
    exacts [rfl, rfl, by dsimp only [Strong.Generated.course, heeded]; split_ifs <;> rfl]
  · refine Eq.symm ?_
    exact (congrArg (· >>= _) (course_serve' ..)).trans (bind_map_left ..)
theorem forge_alike {A A' : AfterKeygen.Adversary F} (e : ∀ y, Alike (A y) (A' y)) :
    AfterKeygen.forge F C test A = AfterKeygen.forge F C test A' :=
  Prog.Same.pr (.right _ fun _ => .right _ fun _ => .left (.serve (.of_alike (e _)) _ _) _) _
variable (C) in
def Held : Phase F → Prop | .running _ h g _ _ => Kept C (fun t => F.hash (title h t)) g | _ => True
attribute [local irreducible] Model.answer Kept in
theorem Held.answer (y s) (o : Held C s) : Leaves (fun r => Held C r.2) (AfterKeygen.answer F C test k x y s) := by
  rcases s with a | a | ⟨a, h, g, l, f⟩ <;> rcases y with (y | d) | c
  case running.inl.inl => exact Leaves.map _ (Kept.answer y g o)
  case drawn.inl.inr => exact kept_start (named_changed d a)
  case dealt.inr => exact fun _ => trivial
  case dealt.inl.inl => exact Leaves.map _ (Leaves.of_forall (fun _ => trivial) _)
  case drawn.inl.inl => exact Leaves.map _ (Leaves.of_forall (fun _ => trivial) _)
  all_goals exact o
theorem left : Left := fun _ _ _ _ C _ _ _ κ _ p => (Leaves.serve (B := Held C) _ Held.answer p (.dealt κ) trivial).mono fun y o => by
  rcases y with ⟨_, a | a | ⟨a, h, g, l, f⟩⟩ <;> intro _ _ _ _ _ e <;> cases e
  exact ⟨o.2.2, Kept.protects o⟩
theorem transfers : Transfers := fun _ _ _ _ _ _ =>
  ⟨fun A => ⟨forge_eq' A, forge_le' A⟩, fun _ => ⟨fun A => ⟨fun win => success_eq win A, fun _ =>
    ⟨fun _ _ => run_law', fun _ => run_leaves'⟩⟩, fun _ _ _ _ _ u => ⟨caps' u, alike' u, fun _ => leaves'⟩⟩⟩
attribute [local irreducible] Strong.Course.success Strong.Solvers.terms Strong.Solvers.outer Quantum.Attacker.inside
  Quantum.Attacker.shadow Quantum.Code.run Strong.Generated.solvers Strong.Generated.course forge AfterKeygen.forge bound quantumBound
  Quantum.Attacker.Caps Law.Calls Leaves
theorem unforgeable : Unforgeable := fun E L kem F C ε A qH M a b c u =>
  (forge_eq' A).trans_le (Reshare.unforgeable_after_ideal_keygen E L kem F C ε _ qH M a b c fun y => ⟨run_law' (u y).1, run_law' (u y).2⟩)
theorem quantumUnforgeable : QuantumUnforgeable := fun E L kem F C ε B q d h M a b c u m =>
  ((forge_eq' _).trans (forge_alike (alike' u))).trans_le
    (Reshare.quantum_unforgeable_after_ideal_keygen E L kem F C ε (B.inside (sieve F C)) q d h M a b c (caps' u) fun y => calls' u (m y))
theorem byPoints : ByPoints := fun E L kem F C ε A qH M n a b c u =>
  (success_eq _ A).trans_le (Reshare.by_points_after_ideal_keygen E L kem F C ε _ qH M n a b c
    fun y => ⟨run_law' (u y).1, run_law' (u y).2.1, run_leaves' (u y).2.2⟩)
theorem quantumByPoints : QuantumByPoints := fun E L kem F C ε B q d h M n a b c u =>
  ((success_eq _ _).trans (success_alike _ _ (alike' u.1))).trans_le
    (Reshare.quantum_by_points_after_ideal_keygen E L kem F C ε (B.inside (sieve F C)) q d h M n a b c
      ⟨caps' u.1, fun y => ⟨calls' u.1 (u.2 y).1, leaves' (fun y => (u.2 y).2) y⟩⟩)
end Graupel.Reshare.Refused.Generated
