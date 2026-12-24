import Flurry.Proof.GuardStep
import Common.Prog
import Common.Oracle
import Common.Tools.Mean
import Common.MLDSA
import Common.Basic
import Common.Dist
import Common.Laws
/-! # Guards: a guard refuses only on a run that is bad -/
noncomputable section
open Common
namespace Flurry.Guard
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type} {B : Option β × Mem G × Mid G → Prop} {m : Mem G} {K : Mid G}

theorem Dom.const {Z : Type} {V : Z → Type} {B : α → Prop} {p : Prog Z V α} {a : α} (h : Leaves (· = a) p) :
    Dom B p (pure a) := fun g F _ => by
  rw [fx_pure, mean_pure]; exact mean_le _ fun r hr => (congrArg F (fx_leaves g h r hr)).le
theorem Dom.trans' {Z : Type} {V : Z → Type} {B : α → Prop} {p p' p'' : Prog Z V α} (h' : Dom B p' p'') (h : Dom B p p') :
    Dom B p p'' := fun g F hF => (h g F hF).trans (h' g F hF)
theorem dm_need {o : Option α} {f f' : α → Whole G β} {s} (h : ∀ a, o = some a → Dom B ((f a).run s) ((f' a).run s)) :
    Dom B ((need o >>= f).run s) ((need o >>= f').run s) := by
  rw [run_need, run_need]; cases o; exacts [.refl _ _, h _ rfl]
theorem dm_test {p : Prop} {f f' : Unit → Whole G β} {s} (h : p → Dom B ((f ()).run s) ((f' ()).run s)) :
    Dom B ((test p >>= f).run s) ((test p >>= f').run s) := by
  rw [run_test, run_test]; split_ifs with c; exacts [h c, .refl _ _]
theorem dm_sec {p : MidAct G α} {f f' : α → Whole G β} {T : Option α × Mid G → Prop} (hp : Leaves T (p.run K))
    (h : ∀ a K', T (some a, K') → Dom B ((f a).run (m, K')) ((f' a).run (m, K'))) :
    Dom B ((sec p >>= f).run (m, K)) ((sec p >>= f').run (m, K)) := by
  rw [run_sec, run_sec]
  refine Dom.bind hp ?_
  rintro ⟨_ | a, K'⟩ t; exacts [.refl _ _, h _ _ t]
/-- A guard that passes changes nothing. -/
theorem sec_pass {P : Prop} (c : P) (p : MidAct G α) (f : α → Whole G β) :
    (sec (test P >>= fun _ => p) >>= f).run (m, K) = (sec p >>= f).run (m, K) := by
  rw [run_sec, run_sec, run_test, if_pos c]
theorem sec_fail {P : Prop} (c : ¬ P) (p : MidAct G α) (f : α → Whole G β) :
    (sec (test P >>= fun _ => p) >>= f).run (m, K) = pure (none, m, K) := by
  rw [run_sec, run_test, if_neg c, pure_bind]; rfl
variable (rho : Rho) (A : Mat)
theorem take_eq : (guard (code (G := G) A)).take = (code A).take := by
  funext m k j x tag
  show ((_ >>= fun _ => pure _) >>= fun _ => pure _ : MidAct G Prop) = (_ >>= fun _ => pure _)
  rw [LawfulMonad.bind_assoc]
  exact bind_congr fun _ => by rw [LawfulMonad.pure_bind]; exact congrArg pure (propext (by tauto))
theorem enter_refuses {κ k r g sum v} (h : ∀ b, (k.i, k.grp, r, k.ds, b) ∉ K.kept) :
    Leaves (· = (none, K)) (((code A).enter m κ k r g sum v).run K) := by
  have idle : ALeaves (· = K) (baseOf (V := fun _ : Bytes => Out) m k g sum) fun _ s => s = K :=
    (ALeaves.each (I := (· = K)) (P := fun _ _ => True) fun _ => .ite _ (fun _ => .up _ fun _ _ h => ⟨h, fun _ _ => trivial⟩)
      fun _ => .pure _ fun _ h => ⟨h, fun _ _ => trivial⟩).bind (fun _ => .pure _ fun _ h => h.1) fun _ h => h.1
  show Leaves _ ((baseOf _ _ _ _ >>= _ : MidAct G _).run K)
  rw [act_run_bind]
  refine leaves_bind' (idle K rfl) ?_
  rintro ⟨_ | b, _⟩ (rfl : _ = K)
  · rfl
  · show Leaves _ ((get >>= _ : MidAct G _).run _)
    rw [act_run_bind, get_run, pure_bind]
    show Leaves _ ((up _ >>= _ : MidAct G _).run _)
    rw [act_run_bind, up_run, bind_map_left]
    refine leaves_bind' (leaves_true' _) fun _ _ => ?_
    show Leaves _ ((test _ >>= _ : MidAct G _).run _)
    rw [run_test, if_neg fun c => h b (c.1 trivial)]
    rfl
theorem dom_step (j : Tidy m K) (good : ¬ Bad (m, K)) (x : Call G) : Dom (fun r => Bad r.2)
    ((step (code A) rho A x).run (m, K)) ((step (guard (code A)) rho A x).run (m, K)) := by
  cases x with
  | «open» o e sum =>
    rw [step, step, run_mem, run_mem]
    refine dm_need fun a ha => dm_test fun c => dm_sec (key_logged A e) ?_
    rintro kid K' ⟨h, _, ⟨⟩, hl⟩
    by_cases u : ∀ e' ∈ m.opened, e'.2.1 = kid → e'.2.2 = e ∧ e'.1 ≠ a.i
    · exact .of_eq (sec_pass u _ _).symm
    · have bad : Bad (m, K') := .inl fun ap => u fun e' he' hk => by
        have same : e'.2.2 = e := by
          have := ap _ (h.1 (j.keys e' he')) _ hl hk
          simpa using this
        exact ⟨same, fun hi => (j.offer _ _ ha).2.1 e' he' (by rw [same, hi, c.2.2.2.1])⟩
      refine .bad ?_ _
      refine lv_sec (quiet_open A _ _ _ K') (fun _ t => bad.grew t (.refl _)) fun _ K'' t => ?_
      exact bad.grew (K' := K'') t (.refl _)
  | reveal κ τ salt S L sum msg =>
    rw [step, step, run_mem, run_mem]
    refine dm_need fun k _ => dm_need fun d _ => dm_need fun a ha => dm_test fun c =>
      dm_sec (leaves_true' _) fun mu K' _ => .of_eq (sec_pass ?_ _ _).symm
    rintro ⟨r, msg', hr⟩
    exact (j.token _ _ ha c.2.2.2.2.2.1).2.1 _ hr c.2.2.2.2.2.2.1.symm
  | enter grp i r ds sum v =>
    rw [step, step, run_mem, run_mem]
    refine dm_test fun _ => dm_sec (quiet_turns A _ K) fun g K' h => ?_
    by_cases u : (i, grp, r, ds) ∈ m.finished
    · refine (Dom.of_eq (sec_pass u _ _).symm).trans' ?_
      rw [run_sec, run_sec, act_run_bind, LawfulMonad.bind_assoc]
      refine Dom.bind (leaves_true' _) ?_
      rintro ⟨_ | nu, K''⟩ -
      · exact .refl _ _
      · by_cases w : nu ∈ m.invited
        · refine .bad ?_ _
          exact Or.inr (Or.inr fun a => (List.nodup_cons.1 a).1 w)
        · refine .of_eq ?_
          show _ = (test _ >>= _ : MidAct G _).run K'' >>= _
          rw [run_test, if_pos w]
          rfl
    · refine (Dom.of_eq (sec_fail u _ _).symm).trans' (.const ?_)
      exact lv_sec (enter_refuses A fun b hb => u ((j.same h).kept _ _ _ _ _ hb)) (fun _ t => by cases t; rfl)
        fun _ _ t => by cases t
  | take κ J γ tag => exact .of_eq (by rw [step, step, take_eq])
  | check κ tag => exact .of_eq (by rw [step, step, take_eq])
  | _ => exact .refl _ _
end Flurry.Guard
