import Cost.Proof.Range.ListPlan
import Common.Hops.Main
/-! # Outputs whose lists are not sound -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
variable {Z α β I : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem lazy_bind_le {k k' : α → Prog Z V Prop} (h : ∀ a T, lazy ν (k a) T True ≤ lazy ν (k' a) T True) (p : Prog Z V α) : ∀ T, lazy ν (p >>= k) T True ≤ lazy ν (p >>= k') T True := by
  have two {γ : Type} (l : PMF γ) {f f' : γ → PMF Prop} (e : ∀ c, f c True ≤ f' c True) : l.bind f True ≤ l.bind f' True := by
    rw [PMF.bind_apply, PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun c => mul_le_mul_right (e c) _
  induction p with
  | ret a => exact h a
  | draw l f ih => exact fun T => two l fun c => ih c T
  | ask z f ih =>
    intro T
    change lazy ν (.ask z _) T True ≤ lazy ν (.ask z _) T True
    rw [lazy, lazy]; cases T z; exacts [two _ fun c => ih c _, ih _ T]
theorem lazy_sure {c : Prop} (p : Prog Z V Prop) : Leaves (· = c) p → ∀ T, lazy ν p T = .pure c := by
  induction p with
  | ret a => exact fun u _ => congrArg PMF.pure u
  | draw l f ih => exact fun u T => (congrArg l.bind (funext fun b => ih b (u b) T)).trans (PMF.bind_const ..)
  | ask z f ih =>
    intro u T
    rw [lazy]; cases T z; exacts [(congrArg (PMF.bind _) (funext fun b => ih b (u b) _)).trans (PMF.bind_const ..), ih _ (u _) T]
theorem leaves_then {P : β → Prop} {f : α → Prog Z V β} (h : ∀ a, Leaves P (f a)) : ∀ p : Prog Z V α, Leaves P (p >>= f)
  | .ret a => h a | .draw _ k | .ask _ k => fun r => leaves_then h (k r)
/-- The rules do not depend on the output. -/
theorem bounds_map {o : Z → Bool} {A : I → Prog Z V α} {n : ℕ} {v : Rules} (f : α → β) (hA : Sends o A n) (hv : v.Bounds o A) : v.Bounds o fun i => f <$> A i := by
  let L : Layer I V α I V β := ⟨Unit, Empty, fun _ => Unit, nofun, fun i => pure (i, ()), fun x s => (·, s) <$> call (Sum.inl x), fun a _ => pure (f a)⟩
  have e (p : Prog Z V α) (T) : Prod.fst <$> (p.serve L.host () >>= fun r => L.last r.1 r.2).serve (keeps L.ν) T = f <$> p := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg _ (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  have := Hop.rulesPass _ _ _ _ _ _ _ _ L o o id (fun x s hx => ⟨call (Sum.inl x), rfl, fun k => Hop.weigh_below hx le_rfl⟩) ⟨()⟩ A v 0
    ((Hop.owns _ _ _ _ _ _ _ _ L o _ A n hA).2.1 (fun _ _ => 0) 0 ⟨fun _ => le_rfl, fun x s m hx => ⟨by simpa using hx, fun _ => Nat.zero_le _⟩, fun _ _ _ => trivial⟩) hv
  rw [show L.run A = fun i => f <$> A i from funext fun i => e _ _] at this
  simpa only [Rules.under, Gains.under, mul_zero, add_zero, id] using this
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {A : Hashed.Adversary B X}
theorem tidy_sigs (f : Hashed.Forgery B) : (tidy f).sigs = f.sigs := by unfold tidy; split_ifs <;> rfl
theorem tidied_asks {n m} (h : Hashed.Asks A n m) : Hashed.Asks (tidied A) n m := by
  have a {Q : Type} {R : Q → Type} {c : Q → Bool} (p : Prog Q R (Hashed.Forgery B)) : ∀ n, Law.Calls c p n → Law.Calls c (tidy <$> p) n := by
    induction p with
    | ret => exact fun _ _ => trivial
    | draw _ _ ih => exact fun n u b hb => ih b n (u b hb)
    | ask _ _ ih => exact fun n u => ⟨u.1, fun r => ih r _ (u.2 r)⟩
  have b {Q : Type} {R : Q → Type} (p : Prog Q R (Hashed.Forgery B)) : Leaves (·.sigs.length ≤ m) p → Leaves (·.sigs.length ≤ m) (tidy <$> p) := by
    induction p with
    | ret f => exact fun u => (congrArg List.length (tidy_sigs f)).trans_le u
    | draw _ _ ih | ask _ _ ih => exact fun u r => ih r (u r)
  exact ⟨fun i => a _ _ (h.1 i), fun i => b _ (h.2 i)⟩
theorem tidied_bounds {n m} {v : Rules} (h : Hashed.Asks A n m) (hv : v.Bounds Hashed.Move.isHash A) : v.Bounds Hashed.Move.isHash (tidied A) := bounds_map _ h.1 hv
theorem tidied_chance (A : Hashed.Adversary B X) : Hashed.chance A ≤ Hashed.chance (tidied A) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [Hashed.game, tidied, Common.serve_map, Common.via_map, bind_map_left]
  refine lazy_bind_le (fun a T => ?_) _ _
  refine lazy_bind_le (fun k T => ?_) _ _
  refine lazy_bind_le (fun y T => ?_) _ _
  by_cases u : y.1.L.Sound
  · rw [tidy, if_pos u]
  · by_cases c : y.2.clash
    · refine (PMF.coe_le_one ..).trans_eq (Eq.symm ?_)
      rw [lazy_sure (c := True), PMF.pure_apply_self]
      refine leaves_then (fun _ => ?_) _
      refine leaves_then (fun _ => ?_) _
      exact eq_true (.inr c)
    · refine le_of_eq_of_le ?_ zero_le
      rw [lazy_sure (c := False), PMF.pure_apply_of_ne _ _ (by simp)]
      refine leaves_then (fun d => ?_) _
      simp only [Hashed.onH, Hashed.passes, Common.via_bind, LawfulMonad.bind_assoc]
      refine leaves_then (fun _ => ?_) _
      refine leaves_then (fun _ => ?_) _
      exact eq_false fun w => w.elim (fun w => u w.1.1) c
theorem tidied_late (c : Cut G) (E : Fin G.f ↪ Party G) (A : Hashed.Adversary B X) : Hashed.Lazy.toLate c E (tidied A) = Hashed.Lazy.toLate c E A := funext fun i => by
  simp only [Hashed.Lazy.toLate, tidied, Common.serve_map, bind_map_left]
  refine congrArg (aside _) (congrArg _ (funext fun k => congrArg _ (funext fun y => ?_)))
  unfold tidy; split_ifs <;> rfl
end Cost.Range.Lists
