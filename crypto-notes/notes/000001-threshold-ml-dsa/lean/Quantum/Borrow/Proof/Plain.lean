import Quantum.Borrow.Statement.Plain
import Quantum.Borrow.Proof.Core
/-! # MLWE and MSIS with no oracle: proofs -/
noncomputable section
namespace Quantum.Borrow
open Classical Common Common.Ladder Function Lifting
variable (F : Family fun _ : Bytes => Out) {I α S : Type}

theorem closed_aside (ν : Bytes → PMF Out) (p : P α) (T) : fixed (V := fun _ : Empty => Unit) (fun _ => ()) (Prod.fst <$>
    (p.via fun x => call (R := Two (fun _ : Empty => Unit) fun _ : Bytes => Out) (Sum.inr x)).serve (keeps ν) T) = lazy ν p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg (PMF.bind p) (funext fun b => ih b T)
  | ask x k ih =>
    show fixed _ (Prod.fst <$> ((keeps (V := fun _ : Empty => Unit) ν (.inr x) T).bind fun r =>
      ((k r.1).via fun x => call (R := Two (fun _ : Empty => Unit) fun _ : Bytes => Out) (Sum.inr x)).serve (keeps ν) r.2)) = _
    cases e : T x with
    | some v => simp only [keeps, lazy, e]; exact ih v T
    | none => simp only [keeps, lazy, e]; exact congrArg (PMF.bind (ν x)) (funext fun v => ih v _)
theorem fix_inward (g : Bytes → Out) (p : P α) : fixSide g (p.via fun x =>
    call (R := Two (fun _ : Empty => Unit) fun _ : Bytes => Out) (Sum.inr x)) = p.via fun x => pure (g x) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact ih _
theorem pr_keyed (p : P Prop) : World.rom.Pr p = bare.Pr (keyedBy F p) + term F p := by
  have : World.rom.Pr p = Env.closed.Pr (aside (fun _ => unif Out) (p.via fun x =>
      call (R := Two (fun _ : Empty => Unit) fun _ : Bytes => Out) (Sum.inr x))) := congrArg (fun x : PMF Prop => (x True).toReal)
    ((Ladder.law_random _ p).trans ((closed_aside _ p _).symm.trans (Ladder.law_fixed _ _).symm))
  rw [this, term, Family.gap]
  simp only [fix_inward]
  exact (add_sub_cancel _ _).symm
theorem shadow_tester (A : Attacker I Bytes (fun _ => Out) α) (μ : PMF S) (f win) : (tester A μ f win).shadow () =
    .draw (unif (Rho × Mat)) fun a => .draw μ fun s => A.shadow (f a s) >>= fun r => pure (win r a) := by
  refine (shadow_after _ _ A.start).trans (congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw μ) (funext fun s => ?_)))
  refine (shadow_serve_eq _ (every_true _ fun f => stays_of_eq fun s => ⟨f, Lifting.serve_pass f s⟩) _ _).symm.trans ?_
  rw [Lifting.serve_pass, Law.map_bind]; rfl
theorem pr_tester (A : Attacker I Bytes (fun _ => Out) α) (μ : PMF S) (f win) :
    bare.Pr (keyedBy F ((tester A μ f win).shadow ())) = bare.Pr (.draw (unif (Rho × Mat)) fun a => .draw μ fun s =>
      keyedBy F (A.shadow (f a s)) >>= fun r => pure (win r a)) := by
  rw [shadow_tester]
  refine congrArg (fun x : PMF Prop => (x True).toReal) (((Ladder.law_fixed _ _).trans ?_).trans (Ladder.law_fixed _ _).symm)
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun a => (PMF.bind_comm ..).trans (congrArg _ (funext fun s =>
    congrArg F.key.bind (funext fun k => congrArg (fixed _) (via_bind ..))))))
theorem noOracle : NoOracle := by
  refine fun F => ⟨fun χ A => ?_, fun b₁ b₂ A => ?_, fun I α S A μ f win ok q d h u => ?_,
    fun I α A j q d h u => ⟨⟨u.1, fun i k _ => ?_⟩, fun i => congrArg (Prog.draw F.key) (funext fun k =>
      (id_map (f := Prog Empty fun _ => Unit) _).symm.trans (shadow_via (fun x => pure (F.value k x)) id A i))⟩⟩
  · have a := pr_keyed F ((tester A χ (fun a s => (a, image a.2 s)) fun r _ => r).shadow ())
    have b := pr_keyed F ((tester A (unif _) Prod.mk fun r _ => r).shadow ())
    rw [pr_tester] at a b
    have e {S : Type} (μ : PMF S) (f) := congrArg World.rom.Pr (shadow_tester A μ f fun r _ => r)
    rw [e] at a b
    simp only [bind_pure] at a b
    exact (congrArg₂ (· - ·) a b).trans ((by intros; ring : ∀ x y z w : ℝ, x + y - (z + w) = x - z + y - w) _ _ _ _)
  · have a := pr_keyed F ((tester A (pure ()) (fun a _ => a) fun r a => r ≠ 0 ∧ a.2.app r.1 + r.2 = 0 ∧
      size (centred r.1) ≤ b₁ ∧ size (centred r.2) ≤ b₂).shadow ())
    rw [pr_tester] at a
    have drop {W : World} (k : Rho × Mat → W.Prog Prop) : W.Pr (.draw (unif _) fun a => .draw (pure ()) fun _ => k a) =
        W.Pr (.draw (unif _) k) := pr_eq_of_same (same_of_alike (Alike.draw _ fun a _ => .sure () _))
    rw [drop (W := bare)] at a
    refine Eq.trans ?_ a
    exact (drop (W := .rom) _).symm.trans (congrArg World.rom.Pr (shadow_tester A (pure ()) (fun a _ => a) fun r a =>
      r ≠ 0 ∧ a.2.app r.1 + r.2 = 0 ∧ size (centred r.1) ≤ b₁ ∧ size (centred r.2) ≤ b₂).symm)
  · exact (zero_add h : 0 + h + 0 = h) ▸ (around_meets A (fun _ : Unit => .draw (unif (Rho × Mat)) fun a => .draw μ fun s => .ret (f a s, a))
      (fun r a => pure (win r a)) u (n₁ := 0) (n₂ := 0) (fun _ _ _ _ _ => trivial) fun _ _ => trivial).1
  · exact (caps_via (m := 0) (a := fun _ => true) (ok' := (Law.Plain (fun _ => true) · 0)) (fun x => pure (F.value k x)) id
      (fun _ => trivial) (u.2 i) fun f v => plain_served (k := 0) (fun c s _ => ⟨pure (F.value k c), trivial, rfl⟩) v ()).mono
      (fun _ v => v) le_rfl le_rfl (by simp)
end Quantum.Borrow
