import Shared.Games.Signatures.TwoCoreMoulinUnaided
import Moulin.Proof.Signer.U.EndBase
import Moulin.Proof.Signer.U.EndKeys
open Common Common.Hop Shared.GamesMoulin Shared.Gauss Shared.Gauss.Numbers Moulin.Proof.Chain Moulin.Proof.Firm.EndKeys
noncomputable section
namespace Moulin.Proof.Firm
namespace End
open Classical Function Shared.Games Shared.GamesMoulinUnaided Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Firm.EndKeys
open Shared.Gauss.Core (support_fixed)
open scoped ENNReal
variable (C : Caps) (g : Bytes → Out)

def Short (A : Mat) (x : Vec 5 Fq × Vec 6 Fq) : Prop :=
  (x.1, x.2) ≠ 0 ∧ A.app x.1 + x.2 = 0 ∧ size (centred x.1) ≤ 1048182 ∧ size (centred x.2) ≤ 1047554
def out (o : Claim) (s : State) : Vec 5 Fq × Vec 6 Fq := o.1.elim 0 fun f => (f.2.1.z - f.2.2.z, -s.A.app (f.2.1.z - f.2.2.z))
theorem msis_eq (D : Mat → Common.P (Vec 5 Fq × Vec 6 Fq)) : Strong.msis D = (lazy (fun _ => unif Out) (sample (unif Mat) >>= fun A =>
    (fun b : Prop => decide b) <$> (D A >>= fun x => pure (Short A x))) (fun _ => none) true).toReal := by
  rw [Strong.msis, Pr, older.1, ← _root_.map_bind, lazy_map, Core.map_decide]
  rfl
theorem toShort_run (B : Inner) (A : Mat) : (toShort C).run B A = sample (unif (Vec 6 Fq)) >>= fun T =>
    (B A).serve (reply (early C)) (.start A T) >>= fun r => pure (out r.1 r.2) := by
  have e (p : Common.P (Vec 5 Fq × Vec 6 Fq)) : aside (toShort C).ν (upper p) = p := by
    rw [show (toShort C).ν = fun _ => pure () from funext fun e => e.elim]; exact Core.aside_upper p
  rw [← e (sample _ >>= _)]
  refine congrArg (aside (toShort C).ν) (congrArg (Prog.draw _) (funext fun T => ?_))
  change (B A).serve (toShort C).host (.start A T) >>= (fun r => (toShort C).last r.1 r.2) =
    upper ((B A).serve (reply (early C)) (.start A T) >>= fun r => pure (out r.1 r.2))
  unfold upper
  rw [Hop.via_bind, Hop.via_serve]; rfl
theorem short_of {s : State} {rho f y} (e : Hop.eval g (spots (Proof.Chain.read s.set) (s.pk rho) f) = some y) (two : y.2 = true) (l) :
    Short s.A (out (some f, l) s) := by
  obtain ⟨a, b⟩ := spots_some g e
  obtain ⟨ne, b⟩ := b two
  obtain ⟨z, c, p⟩ := point_some g a
  obtain ⟨z', c', p'⟩ := point_some g b
  have ct : f.2.1.ct = f.2.2.ct := c.trans c'.symm
  have w : w1At (s.pk rho) f.2.1 (Hop.eval g (Proof.Chain.read s.set f.2.1.ct)) =
      w1At (s.pk rho) f.2.2 (Hop.eval g (Proof.Chain.read s.set f.2.1.ct)) := by
    refine (w1_inj (List.append_cancel_left (p.symm.trans p'))).trans ?_
    rw [ct]; rfl
  refine Strong.Two.solution (k := s.pk rho) rfl w z z' fun hz => ne ?_
  have h := hints_eq hz w
  obtain ⟨m, ⟨a1, a2, a3⟩, b1, b2, b3⟩ := f
  dsimp only at ct hz h
  rw [ct, hz, h]
theorem coin_true : coin (131 / 500) true ≤ .ofReal (131 / 500) := by
  simp [coin, Shared.Mldsa.Rime.coin]
theorem last_le (o : Claim) (s : State × Picks) : fixed g (judged o s) true ≤
    .ofReal (131 / 500) * fixed g (pure (decide (Short s.1.A (out o s.1))) : Common.P Bool) true + fixed g (unseen o s) true +
      .ofReal (131 / 500) * if ∃ x, Finds s.1.A s.1.T x then 1 else 0 := by
  unfold judged unseen
  cases s.1.named with
  | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
  | some n =>
    have nd : NoDraw (both s.1.set (s.1.pk n.2) o) := noDraw_spots (noDraw_read _) ..
    simp only [Option.elim_some, fixed_bind, fixed_map, fixed_eval g nd, PMF.pure_bind, PMF.pure_map]
    by_cases new : ∃ y ∈ Hop.eval g (both s.1.set (s.1.pk n.2) o), New s.1.tries s.2 y.1
    · rw [if_pos new]; exact le_add_self.trans le_self_add
    rw [if_neg new]
    by_cases k : (∃ y ∈ Hop.eval g (both s.1.set (s.1.pk n.2) o), y.2) ∨ ∃ x ∈ o.2, Finds s.1.A s.1.T x
    swap; · rw [if_neg k]; exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
    rw [if_pos k]
    refine le_trans (b := .ofReal (131 / 500)) ((congrArg (· true) (PMF.bind_pure _)).trans_le coin_true) ?_
    rcases k with ⟨y, e, two⟩ | ⟨x, -, h⟩
    · refine le_trans (le_of_eq ?_) (le_self_add.trans le_self_add)
      obtain ⟨_ | f, l⟩ := o
      · cases e
      · rw [decide_eq_true (short_of g e two l), fixed_pure, PMF.pure_apply_self, mul_one]
    · rw [if_pos ⟨x, h⟩, mul_one]; exact le_add_self
theorem run_le (A : Mat) (t : Vec 6 Fq) (p : Prog Proof.Chain.Ask Proof.Chain.Ask.Reply Claim) :
    fixed g (EndKeys.run C judged p (.start A t, [])) true ≤ .ofReal (131 / 500) *
      fixed g (p.serve (reply (early C)) (.start A t) >>= fun r => pure (decide (Short A (out r.1 r.2)))) true +
      fixed g (EndKeys.run C unseen p (.start A t, [])) true + .ofReal (131 / 500) * if ∃ x, Finds A t x then 1 else 0 := by
  let S (o : Claim) (s : State) : ℝ≥0∞ := fixed g (pure (decide (Short A (out o s))) : Common.P Bool) true
  have a := val_le_rel (h := fun x s => fixed g (EndKeys.host C x s)) (h' := fun x s => fixed g (EndKeys.host C x s))
    (fin := fun o s => fixed g (judged o s) true) (fin' := fun o s => .ofReal (131 / 500) * S o s.1 + fixed g (unseen o s) true +
      .ofReal (131 / 500) * if ∃ x, Finds A t x then 1 else 0) (fun s s' => s = s' ∧ s.1.A = A ∧ s.1.T = t)
    (fun o s _ ⟨e, a, b⟩ => by subst e a b; exact last_le g o s) (fun x s _ F F' ⟨e, a, b⟩ i => by
      subst e
      simp only [EndKeys.host, listing, fixed_map, avg_map]
      refine avg_le_avg fun r hr => ?_
      have := support_fixed g (reply_keeps (early C) x s.1) r hr
      exact i _ _ _ ⟨rfl, this.1.trans a, this.2.trans b⟩) p (.start A t, []) _ ⟨rfl, rfl, rfl⟩
  have b := val_le_rel (h := fun x s => fixed g (EndKeys.host C x s)) (h' := fun x s => fixed g (reply (early C) x s))
    (fin := fun o s => S o s.1) (fin' := S) (fun s s' => s.1 = s') (fun o s _ e => e ▸ le_rfl) (fun x s _ F F' e i => by
      subst e
      simp only [EndKeys.host, listing, fixed_map, avg_map]
      exact avg_le_avg fun r _ => i _ _ _ rfl) p (.start A t, []) _ rfl
  rw [EndKeys.run, EndKeys.run, fixed_run, fixed_run, fixed_run g _ fun o s => pure (decide (Short A (out o s)))]
  refine a.trans ?_
  simp only [val, Core.avg_add, Core.avg_mul, avg_const] at b ⊢
  gcongr
end End
open Classical Shared.Games Shared.GamesMoulinUnaided Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Firm.End Moulin.Proof.Firm.EndKeys in
theorem parts : Parts := fun C B => by
  have k : 0 ≤ eKey := div_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)) (pow_nonneg (Nat.cast_nonneg _) _)
  have key := lazy_le (fun _ : Bytes => unif Out)
    (sample (unif Mat) >>= fun A => sample (unif (Vec 6 Fq)) >>= fun t => Firm.EndKeys.run C judged (B A) (.start A t, []))
    (sample (unif Mat) >>= fun A => (fun b : Prop => decide b) <$> ((toShort C).run B A >>= fun x => pure (Short A x)))
    (sample (unif Mat) >>= fun A => sample (unif (Vec 6 Fq)) >>= fun t => Firm.EndKeys.run C unseen (B A) (.start A t, []))
    (.ofReal (131 / 500)) (.ofReal (131 / 500) * .ofReal eKey) fun g => by
      simp only [Core.fixed_sample, bind_true]
      rw [← avg_const (unif Mat) (_ * .ofReal eKey), ← Core.avg_mul, ← Core.avg_add, ← Core.avg_add]
      refine avg_le_avg fun A _ => le_trans ?_ (add_le_add le_rfl (mul_le_mul_right (few_keys A) _))
      have e : (fun b : Prop => decide b) <$> ((toShort C).run B A >>= fun x => pure (Short A x)) = sample (unif (Vec 6 Fq)) >>= fun t =>
          (B A).serve (reply (early C)) (.start A t) >>= fun r => pure (decide (Short A (out r.1 r.2))) := by
        simp only [toShort_run, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, _root_.map_bind]; rfl
      rw [e, Core.fixed_sample, bind_true, ← Core.avg_mul, ← Core.avg_mul, ← Core.avg_add, ← Core.avg_add]
      exact avg_le_avg fun t _ => Firm.End.run_le C g A t (B A)
  rw [EndKeys.plain_eq, EndKeys.plain_eq, msis_eq]
  have fin (p : PMF Bool) : ENNReal.ofReal (131 / 500) * p true ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)
  have fin' (p p' : PMF Bool) := ENNReal.add_ne_top.2 ⟨fin p, PMF.apply_ne_top p' true⟩
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin' _ _, by finiteness⟩) key).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (fin' _ _) (by finiteness), ENNReal.toReal_add (fin _) (PMF.apply_ne_top _ _), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal k, ENNReal.toReal_ofReal (by norm_num), mul_add, ← add_assoc, add_comm (_ * _)]
  rfl
end Moulin.Proof.Firm
