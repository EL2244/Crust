import Graupel.Keygen.Quantum.Proof.Early.Fixing
import Graupel.Keygen.Links.Proof.Cut.Top
import Graupel.Keygen.Program.Proof.Fits
/-! # An adversary that cuts sides gives one in the engine's network -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Early
open Classical Function Common Common.Channels MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open Moulin.Engine (Setup Face After Rules Crs Top)
open MoulinUnaided.Engine (Rest)
open Program.Fixed (prims)
open scoped ENNReal
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (L : Limits)

/-! ## The steps that count no call of G -/
open Apart.BySession in
attribute [local irreducible] game gameOne gameTwo gameThree Program.Fixed.openParts guarded Prog.Below Prog.Calls aside Env.Pr in
theorem cut_le (K : After F α) (Φ : Wider Γ) (hρ : ρ.Ok) {A : Links.Cut.Cutter F Γ α} {n q} (hA : Links.Cut.Asks A n q) :
    Links.Cut.chance Φ ρ L K A ≤ (Env.random K.ν).Pr (aside (fun _ => unif _) (Program.Fixed.openParts ρ L K (guarded Φ A))) +
      256 * n / Fintype.card Γ.Tag := by
  let E := Env.random K.ν
  have b := Apart.guess _ _ _ _ (OneKey.tabled E (Handle G × In G) (Γ.Tag × Moulin.Engine.Dealt)) _ _ (fewTests Φ ρ L K hA)
  rw [OneKey.pr_tabled, OneKey.pr_tabled, Nat.cast_mul, Nat.cast_ofNat] at b
  have c := (Apart.fixed _ _ _ _ E ((gameTwo Φ ρ L K A).via Apart.refuse) (gameThree Φ ρ L K A) fun _ => follows Φ hρ A).trans
    (Apart.below_aside E (fromThree Φ ρ L K A))
  exact ((Apart.below_aside E (toOne Φ ρ L K A)).trans (toTwo ρ L K E Φ A)).trans (b.trans (add_le_add_left c _))
theorem open_le (ties : Lifted.Ties) (K : After F α) {C : F.I × Crs G → MoulinUnaided.EngineWire.Code F Γ α} {n : ℕ}
    (h : ∀ x, (C x).Calls (onPrim isTest) (256 * n)) : (Env.random K.ν).Pr (aside (fun _ => unif _) (Program.Fixed.openGame ρ K C)) ≤
      Lifted.realChance (caller ρ K C) + 256 * n / Fintype.card Γ.Tag := by
  have few : (prims ρ K C).Calls isTest (256 * n) := fun s y => calls_inside _ _ (h _) _
  have c := Coupled.run_mean (c := fun _ => 0) (κ := 1) (δ := 0) (Inv := fun _ => Agree) le_rfl
    (fun x s t _ _ hi => by simpa using step_streams x s t hi) (spent_zero (prims ρ K C))
    (s := ((fun _ _ _ => default, .init _), fun _ => none)) (t := .init Γ) ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩ (F := ind) ind_le_one
  simp only [pow_zero, one_mul, mul_zero, add_zero] at c
  have d := c.trans (tags_le true few _)
  rw [Program.Fixed.open_prims, ties, wins_eq_r, caller, ← forms_tosses true _ (.init Γ)]
  refine (toReal_le_add (mean_ne_top _ fun _ => ind_le_one _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)) d).trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv, Nat.cast_mul, Nat.cast_ofNat]
  rfl
theorem ideal_le (mid : Middle) (K : Rest G α) {B : Asker K.face Γ α} {n q} (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K) (hB : EngineWire.Asks B n q) :
    Lifted.idealChance (caller ρ (K.after ρ.lay) (Program.Fixed.wired L (unparted B))) ≤
      (Engine.Shared.game (naming L G) ρ (K.after ρ.lay)).chance ((compiler α K.face Γ L).run B) := by
  rw [run_eq, Lifted.idealChance, pr_raw]
  refine le_chance _ _ _ _ fun f => ?_
  simp only [fixed_raw, fix_written]
  generalize (fun z => Raw.value z (f z)) = g
  have := (mid_prims g ρ (K.after ρ.lay) _).ge.trans (mid G α K ρ Γ L g _ n q hG hρ hK hB.bounded)
  rw [fixed_caller, funext (fix_opened g L B)]
  exact (ENNReal.ofReal_toReal (mean_ne_top _ fun _ => ind_le_one _)).ge.trans (ENNReal.ofReal_le_ofReal this)

/-! ## The marks pass down to the channel code -/
variable {c : F.Q → Bool}
def askMark (c : F.Q → Bool) : Move F Γ ⊕ Small Γ → Bool | .inl x => moveMark c x | .inr _ => true
theorem nonempty_ask : ∀ x : Move F Γ ⊕ Small Γ, Nonempty (Asking F Γ x) := by
  rintro ((_ | _ | _ | _ | _ | (_ | _ | _) | _) | ⟨p | m, i⟩) <;> try infer_instance
  exacts [⟨(entries G).e default i⟩, ⟨elements.e default i⟩]
theorem padded_pointwise (Φ : Wider Γ) : Law.Pointwise (onBelow (askMark c)) (onBelow (onBelow (askMark c))) 1 (Links.Cut.padded (F := F) Φ) := by
  rintro (((y | _ | _ | _ | _ | y | _) | y) | _) b hx <;> try cases hx
  exacts [⟨.ask (.inl (.inl (.inl (.base y)))) .ret, ⟨hx, one_pos, fun _ => trivial⟩, rfl⟩,
    ⟨.ask (.inl (.inl (.inl (.G y)))) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩,
    ⟨.ask (.inl (.inl (.inr y))) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩]
theorem guard_pointwise : Law.Pointwise (onBelow (askMark c)) (askMark c) 1 (Links.Cut.guard (F := F) (Γ := Γ)) := by
  rintro (((y | _ | _ | _ | _ | y | _) | y) | _) b hx <;> try cases hx
  exacts [⟨.ask (.inl (.base y)) .ret, ⟨hx, one_pos, fun _ => trivial⟩, rfl⟩, ⟨.ask (.inl (.G y)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩,
    ⟨.ask (.inr y) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩]
theorem whole_pointwise : Law.Pointwise (askMark c) (moveMark c) 1 fun (x : Move F Γ ⊕ Small Γ) (s : Unit) => (·, s) <$> asWhole x := by
  rintro (y | ⟨p | m, i⟩) _ hx
  all_goals refine ⟨asWhole _, ?_, rfl⟩
  exacts [⟨hx, one_pos, fun _ => trivial⟩, ⟨rfl, one_pos, fun _ => trivial⟩, ⟨rfl, one_pos, fun _ => trivial⟩]
variable [Nonempty α] {q d h : ℕ}
theorem acts_guarded (Φ : Wider Γ) {A : Links.Cut.Cutter F Γ α} (u : Acts (onBelow (askMark c)) q d h A) :
    Acts (askMark c) q d h (Links.Cut.guarded Φ A) := by
  have ne : ∀ x : (Move F Γ ⊕ Small Γ) ⊕ Links.Cut.Sides G, Nonempty (Two (Asking F Γ) (fun _ => Unit) x) :=
    fun | .inl x => nonempty_ask x | .inr _ => inferInstance
  have zero {b : Bool} (e : ¬ b) : b.toNat ≤ 0 := by simp [e]
  have a := u.serve (g := fun _ => Links.Cut.padded Φ) (fun _ => (.init, ⊥)) (fun _ => padded_pointwise Φ) fun _ x s hx =>
    Law.calls_mono (Apart.BySession.calls_step Φ (fun _ _ _ _ _ _ => rfl) x s).law (zero hx)
  exact (a.aside _).serve (g := fun _ => Links.Cut.guard) _ (fun _ => guard_pointwise) fun _ x s hx =>
    Law.calls_mono (Apart.BySession.calls_guard _ x s).law (zero hx)
theorem acts_wired {B : Asker F Γ α} (u : Acts (askMark c) q d h B) : Acts (codeMark c) q d h (Program.Fixed.wired L (unparted B)) := by
  have ne := nonempty_ask (F := F) (Γ := Γ)
  have ne' : ∀ x : Move F Γ, Nonempty x.Reply := fun x => ne (.inl x)
  have a := u.serve (g := fun _ x (s : Unit) => (·, s) <$> asWhole x) (fun _ => ()) (fun _ => whole_pointwise) fun _ x s hx => by
    rcases x with y | _
    exacts [⟨by simpa [askMark] using hx, fun _ => trivial⟩, absurd rfl hx]
  have e : (fun i => Prod.fst <$> (B i).serve (fun x (s : Unit) => (·, s) <$> asWhole x) ()) = unparted B := funext fun i => by
    rw [serve_still, Functor.map_map]; exact id_map' _
  exact (e ▸ a).serve (g := fun i => wire L i.2.W) (fun i => Program.Fixed.desk L i.2.W) (fun i => wire_pointwise L _)
    fun i x s hx => wire_quiet L _ x s hx
omit [Nonempty α] in
theorem nonempty_out {Q : Type} {R : Q → Type} (ne : ∀ x, Nonempty (R x)) (p : Prog Q R α) : Nonempty α := by
  induction p with
  | ret a => exact ⟨a⟩
  | draw l k ih => exact ih l.support_nonempty.some
  | ask x k ih => exact ih (ne x).some

/-! ## The join -/
omit [Nonempty α] in
theorem mark_eq {H : Whole.Host α} (o : H.Q → Bool) {T N C R} {Γ : Suite (Program.setup T N C R)} :
    mark (Γ := Γ) o = askMark (Program.Quantum.onCalls o) := funext fun x => by
  rcases x with ((_ | _) | _ | _ | _ | _ | _ | _) | _ <;> rfl
omit [Nonempty α] in
theorem same_guarded (Φ : Wider Γ) {A A' : Links.Cut.Cutter F Γ α} (e : ∀ x, (A x).Same (A' x)) (x) :
    (Links.Cut.guarded Φ A x).Same (Links.Cut.guarded Φ A' x) := ((((((e x).serve _ _).map _).serve _ _).map _).serve _ _).map _
omit [Nonempty α] in
attribute [local irreducible] constants in
theorem same_chance (K : After F α) (Φ : Wider Γ) {A A' : Links.Cut.Cutter F Γ α} (e : ∀ x, (A x).Same (A' x)) :
    Links.Cut.chance Φ ρ L K A = Links.Cut.chance Φ ρ L K A' := by
  have : (Links.Cut.opened Φ ρ L K A).Same (Links.Cut.opened Φ ρ L K A') :=
    .right _ fun s => .right _ fun y => ((e _).serve _ _).left _
  exact ((((this.serve _ _).map _).serve _ _).map _).pr _
omit [Nonempty α] in
attribute [local irreducible] Links.Cut.chance Links.Cut.guarded Lifted.root Lifted.extra Acts caller Program.Fixed.wired in
theorem compiles (mid : Middle) (claim : Lifted.Claim) (ties : Lifted.Ties) (flat : ∀ (G : Setup) (Γ : Suite G), Lifted.Flat Γ.plan) :
    Compiles := fun α H o T N C R n Γ Φ L A q d h m sized answers u few le => by
  intro ρ K
  have ne : ∀ x, Nonempty (Two (Asking (Program.rest H T N C R).face Γ) (fun _ : Links.Cut.Sides (Program.setup T N C R) => Unit) x) :=
    fun | .inl x => nonempty_ask x | .inr _ => inferInstance
  have out : Nonempty α := nonempty_out ne
    (A ((nonempty_out (fun z => ⟨(H.ν z).support_nonempty.some⟩) H.init).some.1, ⟨0, 0, 0, 0, 0, 0, 0⟩))
  obtain ⟨k, hk⟩ := u.finite
  choose A' hA' using fun x => prune (few x) (hk x)
  have asks : Links.Cut.Asks A' m k := ⟨fun x => (hA' x).1.1.of_le ?_, fun x => (hA' x).1.2.of_le ?_, le⟩
  rotate_left
  · rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id
  · rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> first | exact id | nofun
  have hρ : ρ.Ok := fun t _ => Program.fits _ t
  have hB := Apart.BySession.asks_guarded Φ asks
  have calls := Program.Fixed.calls_wired L hB.bounded
  have acts := acts_caller ρ K (Program.Quantum.functionality_pointwise answers)
    (fun _ _ _ hy => Program.Quantum.answer_base _ _ _ (Program.Quantum.outer_of hy) _)
    (acts_wired L (acts_guarded Φ (mark_eq o ▸ u.same fun x => (hA' x).2.symm)))
  have steps := steps_caller ρ K (n := 4 * m) fun x => (calls isStep 0 0 1 (fun x => by simp) x).mono (by simp)
  have near := claim _ _ q d h (4 * m) (flat _ Γ) (by convert acts using 2; rename_i x; cases x <;> rfl)
    (by convert steps using 2; rename_i x; cases x <;> rfl)
  have a := cut_le ρ L K Φ hρ asks
  rw [aside, (((Program.Fixed.open_same ρ L _ _).serve _ _).map _).pr _] at a
  have b := open_le ρ ties K (n := m) fun x => (calls isTest 1 0 0 (fun x => by simp) x).mono (by simp)
  have c := ideal_le ρ L mid _ (Program.setup_ok sized) hρ (fun _ _ _ _ => rfl) hB
  rw [same_chance ρ L K Φ fun x => (hA' x).2, chance_same _ (run_same _ (same_guarded Φ fun x => (hA' x).2))]
  refine le_trans (Real.sqrt_le_sqrt ?_) (near.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left c _)) _))
  have e : (512 * m / Fintype.card Γ.Tag : ℝ) = 256 * m / Fintype.card Γ.Tag + 256 * m / Fintype.card Γ.Tag := by ring
  unfold aside at b
  linarith
end Graupel.Keygen.Quantum.Early
