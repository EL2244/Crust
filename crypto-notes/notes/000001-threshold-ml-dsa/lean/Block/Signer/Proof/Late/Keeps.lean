import Block.Signer.Proof.Late.Redraw
/-! # What the second simulator keeps, and a solver's advantage as a chance against it -/
noncomputable section
set_option linter.unusedSectionVars false
namespace BlockSigner.Late.Second
open Moulin Moulin.IdealSigner
open Common Classical Function
open Common.Hop (leaves_map leaves_bind leaves_true calls_add chance_on)
open Shared.Gauss
open Shared.Gauss.Core (leaves_any' leaves_weaken support_fixed)
open Shared.Gauss.Four (ends_then ends_pure ends_map)
attribute [local irreducible] ranked moved firstPassing pick
variable [S : Setting]

theorem sound (i sd) (x : Call) (u) (h : Sound i u.1) : Leaves (Sound i ·.2.1) (simulateLate S.D S.R S.C i sd x u) := by
  obtain ⟨⟨σ, T⟩, D⟩ := u
  have old (x) {f : Verdicts} : Leaves (fun y : Call.Reply x × (State × Table) × Verdicts => Sound i y.2.1)
      ((fun y => (y.1, y.2, f)) <$> BlockSigner.simulate S.D S.R S.C i sd x (σ, T)) := leaves_bind (BlockSigner.sound i sd x _ h) fun _ h => h
  cases x
  case commit no j m r p =>
    rw [new_commit]
    rcases e : opening σ no j with _ | ⟨pk, t, τ⟩
    · exact h
    intro v b
    cases b
    swap; · exact old _
    refine leaves_bind (P := fun y : _ × State × Table => Sound i y.2) (leaves_any' _ fun mu w => leaves_map _ fun k =>
      ⟨h.key, fun x hx => ?_, h.few.trans ?_, (opening_some e).2.2.2⟩) fun _ h => h
    · obtain ⟨n, hn, e⟩ := h.written x hx; exact ⟨n, List.mem_cons_of_mem _ hn, e⟩
    · exact_mod_cast Nat.mul_le_mul_left 16 (Nat.le_succ _)
  case test => simp only [simulateLate]; change Sound i _; split; exacts [⟨h.key, h.written, h.few, h.cap⟩, h]
  case release =>
    simp only [simulateLate]; change Sound i _; split
    · split_ifs; exacts [⟨h.key, h.written, h.few, h.cap⟩, ⟨h.key, h.written, h.few, h.cap⟩, h]
    · exact h
  all_goals exact old _
theorem calls_simulate (c i sd) (x : Call) (u) : Law.Calls c (simulateLate S.D S.R S.C i sd x u) 34 := by
  obtain ⟨⟨σ, T⟩, D⟩ := u
  have old (x) : Law.Calls c (BlockSigner.simulate S.D S.R S.C i sd x (σ, T)) 34 :=
    Law.calls_mono (BlockSigner.calls_simulate i sd c x _) (by omega)
  cases x
  case commit no j m r p =>
    rw [new_commit]
    cases opening σ no j
    · trivial
    refine fun v _ b _ => Law.calls_map.2 ?_
    cases b
    swap; · exact old (.commit no j m r p)
    refine calls_add (n := 2) (m := 32) (Proof.Chain.calls_digest (calls_read c T) ..) fun mu w _ => Law.calls_map.2 ?_
    exact calls_pick (calls_read _ T) ..
  case test => trivial
  case release => trivial
  all_goals exact Law.calls_map.2 (old _)
theorem inv_start (k) (g : Fixed) : Four.Ends g (spareStart k) fun y => Sound y.2.1.1 y.2.2.1 :=
  ends_map (BlockSigner.inv_start k g) fun _ h => h
theorem inv_step (g : Fixed) (x) (u : Kept) (h : Sound u.1.1 u.2.1) :
    Four.Ends g (spareHost x u) fun y => Sound y.2.1.1 y.2.2.1 :=
  ends_map (support_fixed g (sound _ _ x _ h)) fun _ h => h
/-- A last step of the first simulator, as one of the second. -/
def lift (l : Output → Held → Code Bool) (o : Output) (u : Kept) : Code Bool := l o (u.1, u.2.1)
theorem solver_chance {β : Type} (k : Mat → PMF (Vec 6 Fq)) (last) (check : Instance → β → Common.P Prop) (A : Adversary) :
    World.rom.Pr (do let a ← World.rom.matrix; let t ← sample (k a.2); check (a, t) (← (lateReduction S.D S.R S.C last).run A (a, t))) =
    (spare k fun o u => last o u.1.1 u.2.1 >>= fun b => left ((fun b : Prop => decide b) <$> check u.1.1 b)).chance A := by
  have keep (p : Prog Call Call.Reply Output) (u : Kept) (F : Instance → Output × Kept → Code Bool) :
      p.serve (spareHost) u >>= F u.1.1 = p.serve (spareHost) u >>= fun r => F r.2.1.1 r := by
    induction p generalizing u with
    | ret a => rfl
    | draw d c ih => exact congrArg (Prog.draw d) (funext fun b => ih b u)
    | ask x c ih =>
      change (spareHost x u >>= _) >>= _ = (spareHost x u >>= _) >>= _
      simp only [spareHost, LawfulMonad.bind_assoc, bind_map_left]
      exact congrArg _ (funext fun y => ih y.1 (u.1, y.2))
  refine (rom_pr _).trans ?_
  rw [spare, chance_on]
  refine congrArg (fun q : PMF Bool => (q true).toReal) (Eq.trans (congrArg (lazy _ · _) ?_) (lazy_aside _))
  refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun t => ?_))
  change (fun b : Prop => decide b) <$> ((lateReduction S.D S.R S.C last).run A (a, t) >>= check (a, t)) = aside Oracle.law
    (.draw (given (unif LateSeed) (·.rho = a.1)) fun sd =>
      (A ()).serve (spareHost) (((a, t), sd), (State.empty, fun _ => none), fun _ => (0, false)) >>=
      fun r => last r.1 r.2.1.1 r.2.2.1 >>= fun b => left ((fun b : Prop => decide b) <$> check r.2.1.1 b))
  rw [_root_.map_bind]
  refine (aside_then _ _).trans ?_
  refine congrArg (aside _) (congrArg (Prog.draw _) (funext fun sd => ?_))
  change ((A ()).serve (spareHost) (((a, t), sd), (State.empty, fun _ => none), fun _ => (0, false)) >>=
    fun r => last r.1 r.2.1.1 r.2.2.1) >>= _ = _
  rw [LawfulMonad.bind_assoc]
  exact keep (A ()) (((a, t), sd), (State.empty, fun _ => none), fun _ => (0, false)) fun i r =>
    last r.1 r.2.1.1 r.2.2.1 >>= fun b => left ((fun b : Prop => decide b) <$> check i b)
theorem spare_profile (k l) : (spare k l).Profile Call.isOracle (fun _ => false) fun _ => 1 := by
  rintro ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _ | _) ⟨⟨i, sd⟩, ⟨σ, T⟩, D⟩ h <;> try cases h
  · refine ⟨Hop.lower (T.read y), ?_, fun k => ?_⟩
    · change Hop.lower (spareHost _ _) = _
      simp only [spareHost, simulateLate, BlockSigner.simulate, Table.read]; cases T y <;> rfl
    · unfold Table.read; cases T y; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · by_cases c : r = i.1.1
    · exact ⟨pure i.1.2, by change Hop.lower (spareHost _ _) = _; simp only [spareHost, simulateLate, BlockSigner.simulate, if_pos c]; rfl,
        fun _ => trivial⟩
    · exact ⟨.ask (.inr (.inr (.expandA r))) .ret,
        by change Hop.lower (spareHost _ _) = _; simp only [spareHost, simulateLate, BlockSigner.simulate, if_neg c]; rfl,
        fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨.ask (.inr (.inr (.weights s d))) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
end BlockSigner.Late.Second
