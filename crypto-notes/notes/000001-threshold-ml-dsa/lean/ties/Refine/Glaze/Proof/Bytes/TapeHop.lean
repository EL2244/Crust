import Refine.Glaze.Proof.Bytes.Tapes
/-! # From one law of tapes to another -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open Common.Threshold.Witness (lazy_eq_lintegral measurable_fixed)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {α β : Type}
open scoped ENNReal
variable {law law' : PMF (Tape₇ Y)} (g : Y.Tables)

def anT (law : PMF (Tape₇ Y)) : (y : Common.Threshold.Move Y.S ⊕ Idx Y) → (Idx Y → Option (Tape₇ Y)) →
    Below Y (Two Common.Threshold.Move.Reply (fun _ => Pre Y) y × (Idx Y → Option (Tape₇ Y)))
  | .inl x, T => (·, T) <$> call x
  | .inr z, T => (T z).elim ((fun v => (v.pre, update T z (some v))) <$> sample law) fun v => pure (v.pre, T)
/-- The adversary with tapes of its own. -/
def privT (law : PMF (Tape₇ Y)) (R : Taping Y α) : Below Y α := Prod.fst <$> R.serve (anT law) fun _ => none
theorem after_eq (R : Taping Y α) (win : α → Config Y.S → OnPoints Y Prop) (c) :
    Common.lazy (fun _ : Idx Y => law) ((R.via (upT (law := law))).serve (Spools.hostAfter g Y.n Y.Qr) c >>= fun r =>
      (win r.1 r.2).via (Spools.still g (tapeOf law))) (fun _ => none) True =
    fixed g ((privT law R).serve (Spools.drawing Y.n Y.Qr) c >>= fun r => win r.1 r.2) True := by
  rw [← Streams.val_eq_lazy, Common.serve_via]
  refine (Spools.fixed_private (fun _ : Idx Y => law) g (H := Spools.drawing Y.n Y.Qr) (an := anT law) (fun y => ?_) win R _ c).symm
  rcases y with x | z
  swap
  · exact .inl ⟨z, Tape₇.pre, fun T => by rw [anT]; congr!, fun _ => rfl⟩
  refine .inr ⟨call x, fun _ => rfl, fun s => ?_⟩
  rw [Common.serve_call]
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨j, x⟩
  · rfl
  · exact Common.serve_call ..
  · simp only [upT, Spools.drawing, Common.Threshold.Model.answer, Streams.model, Common.Threshold.Model.static, false_and, if_false]; rfl
  · exact Common.serve_call ..
theorem not_add (p : PMF Prop) : p.map Not True + p True = 1 := by
  have : p.map Not True = p False := by
    rw [PMF.map_apply, tsum_eq_single False]
    · simp
    · exact fun b hb => if_neg fun e => hb (eq_false (of_eq_true (Eq.symm e)))
  rw [this, ← p.tsum_coe, tsum_fintype, add_comm]
  simp [Fintype.univ_Prop]
theorem measurable_put : Measurable fun p : (Idx Y → Tape₇ Y) × Y.Tables => put p.1 p.2 := Measurable.of_eval fun z => by
  unfold put
  split
  · split
    · rename_i s id i B h
      have m : Measurable fun p : (Idx Y → Tape₇ Y) × Y.Tables => p.1 (s, id, i) := (measurable_pi_apply _).comp measurable_fst
      exact fun E _ => m (show MeasurableSet ((fun t : Tape₇ Y => t.rows ⟨B, h⟩) ⁻¹' E) from trivial)
    · exact (measurable_pi_apply _).comp measurable_snd
  · exact (measurable_pi_apply _).comp measurable_snd
def inward (B : Below Y α) : Taping Y α := B.via fun x => call (R := Two Common.Threshold.Move.Reply fun _ => Pre Y) (.inl x)
theorem inward_ans (b) (B : Below Y α) : (inward B).via (ansT b) = B := by
  induction B with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem inward_priv (B : Below Y α) : privT law (inward B) = B := by
  induction B with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem inward_calls {o : Common.Threshold.Move Y.S → Bool} {b} {B : Below Y α} {n} (h : Common.Law.Calls o B n) :
    Common.Law.Calls (·.elim o fun _ => b) (inward B) n :=
  Common.Law.calls_mono (Common.Hop.calls_via (k := 1) h fun _ => ⟨(Nat.one_mul _).ge, fun _ => trivial⟩) (by omega)
theorem tape_back (fair : ∀ B, law.map (·.1 B) = valsLaw Y B) (B : Below Y α) (ok : Common.Law.Calls offTape B 0)
    (win : α → Config Y.S → OnPoints Y Prop) (hw : ∀ a c, (win a c).Calls atPool 0) (c) :
    fixed g (B.serve (Spools.drawing Y.n Y.Qr) c >>= fun r => win r.1 r.2) True ≤
      ∫⁻ τ, fixed (put τ g) (B.serve Y.model.answer c >>= fun r => win r.1 r.2) True ∂Common.Threshold.Witness.drawn (fun _ : Idx Y => law) := by
  have none : Common.Law.Calls Sum.isRight (inward B) 0 := Common.Hop.calls_via (k := 0) ok fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩
  have := tape_near g fair (inward B) (inward_calls ok) none (fun a c => Not <$> win a c) (fun a c => c_map (hw a c)) c
  rw [after_eq g (inward B) (fun a c => Not <$> win a c)] at this
  simp only [inward_priv, inward_ans, ← map_bind, fix_map, Nat.cast_zero, zero_mul, add_zero] at this
  have M : Measurable fun τ : Idx Y → Tape₇ Y => fixed (put τ g) (B.serve Y.model.answer c >>= fun r => win r.1 r.2) True :=
    (measurable_fixed _ True).comp (measurable_put.comp (measurable_id.prodMk measurable_const))
  have one := lintegral_add_right (μ := Common.Threshold.Witness.drawn fun _ : Idx Y => law) (fun τ => (fixed (put τ g) (B.serve Y.model.answer c >>= fun r => win r.1 r.2)).map Not True) M
  simp only [not_add, lintegral_const, measure_univ, mul_one] at one
  generalize fixed g (B.serve (Spools.drawing Y.n Y.Qr) c >>= fun r => win r.1 r.2) = p at this ⊢
  refine (ENNReal.add_le_add_iff_left (a := p.map Not True) (PMF.apply_ne_top _ _)).1 ?_
  rw [not_add, one]
  exact add_le_add this le_rfl
/-- Two fair laws of tapes give chances that differ by guesses of seeds. -/
theorem tape_hop (fair : ∀ B, law.map (·.1 B) = valsLaw Y B) (fair' : ∀ B, law'.map (·.1 B) = valsLaw Y B) (R : Taping Y α) (B : Below Y α)
    (same : (privT law R).Same B) (ok : Common.Law.Calls (·.elim offTape fun _ => false) R 0) (ok' : Common.Law.Calls offTape B 0) {q}
    (h : Common.Law.Calls Sum.isRight R q)
    (win : α → Config Y.S → OnPoints Y Prop) (hw : ∀ a c, (win a c).Calls atPool 0) (c) :
    ∫⁻ τ, fixed (put τ g) ((R.via (ansT fun z => (τ z).2)).serve Y.model.answer c >>= fun r => win r.1 r.2) True ∂Common.Threshold.Witness.drawn (fun _ : Idx Y => law) ≤
      ∫⁻ τ, fixed (put τ g) (B.serve Y.model.answer c >>= fun r => win r.1 r.2) True ∂Common.Threshold.Witness.drawn (fun _ : Idx Y => law') + q * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  refine (tape_near g fair R ok h win hw c).trans ?_
  rw [after_eq, ((same.serve _ c).left _).fixed_eq g]
  exact add_le_add (tape_back g fair' B ok' win hw c) le_rfl

end Refine.Glaze.Play
