import LargeTables.Proof.Wire.Plan
import Common.Tools.Prog

/-! # Boards read no value of Hash and no stream as a plain cell -/
noncomputable section
namespace LargeTables.Wire
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} {α β : Type}

namespace Proper
theorem bind {E : Ops R α} {f : α → Ops R β} (h : Proper E) (hf : ∀ a, Proper (f a)) : Proper (E >>= f) := by
  induction E with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map {E : Ops R α} (f : α → β) (h : Proper E) : Proper (f <$> E) := h.bind fun _ => trivial
theorem pure' (a : α) : Proper (pure a : Ops R α) := trivial
theorem op {x : Op R} (h : x.Proper) : Proper (op x) := ⟨h, fun _ => trivial⟩
theorem sample (l : PMF α) : Proper (sample l : Ops R α) := fun _ => trivial
theorem each {n : ℕ} {f : Fin n → Ops R α} (h : ∀ i, Proper (f i)) : Proper (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem ite {c : Prop} [Decidable c] {E E' : Ops R α} (h : Proper E) (h' : Proper E') : Proper (if c then E else E') := by split_ifs <;> assumption
theorem foldlM {f : β → α → Ops R β} (h : ∀ b a, Proper (f b a)) (l : List α) (b : β) : Proper (l.foldlM f b) := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => rw [List.foldlM_cons]; exact (h b a).bind ih
theorem ops (q : Plain R α) : Proper (ops q) := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => rcases x with ⟨⟨⟩⟩ | _ | _ | _ | _ <;> exact bind (op trivial) ih
theorem serve {σ : Type} {h : (x : Post R) → σ → Ops R (x.Reply × σ)} (e : ∀ x s, Proper (h x s)) (D : Env R α) (s : σ) : Proper (D.serve h s) := by
  induction D generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask x k ih => exact bind (e x s) fun r => ih r.1 r.2

variable (C C' : Finset p.Party)
theorem covers (v : View p) : Proper (coversO (R := R) v) := each fun _ => ite (op trivial) (pure' _)
theorem blinds (l : Label p) : Proper (blindsO (R := R) l) := by
  cases l with
  | number v | release v => exact each fun _ => ite (op trivial) (pure' _)
  | _ => trivial
theorem keys (S u v i) : Proper (keysO (R := R) C S u v i) := each fun _ => ite (op trivial) (pure' _)
theorem all (l : Label p) : Proper (allKeys (R := R) C l) := by
  cases l with
  | number v => exact keys ..
  | release v => exact each fun _ => (keys ..).bind fun _ => (keys ..).bind fun _ => trivial
  | _ => trivial
theorem shut (j J chals) (l : Label p) : Proper (shutO (R := R) C C' j J chals l) := by
  cases l with
  | number v =>
    refine bind (covers v) fun _ => bind (ops _) fun _ => bind ?_ fun _ => trivial
    exact op trivial
  | release v => exact each fun _ => ite (map _ (op trivial)) (pure' _)
  | _ => trivial
theorem bodies (j) (l : Label p) : Proper (bodiesO (R := R) j l) := by
  cases l with
  | release v => exact map _ (each fun _ => ite (op trivial) (pure' _))
  | _ => trivial
theorem pad (j l J chals B M) : Proper (padSend (R := R) C C' j l J chals B M) := by
  have rest (b k) : Proper (do
      let m := completed C B M j l J (J.total C b l k) (← Common.sample (l.any R))
      let z ← shutO C C' j J chals l
      pure ((m, z) + (← bodiesO j l), M.keep j l m z) : Ops R _) :=
    (sample _).bind fun _ => (shut ..).bind fun _ => (bodies ..).bind fun _ => trivial
  unfold padSend
  split_ifs
  · refine bind (blinds l) fun _ => bind (all C l) fun _ => ?_
    exact rest _ _
  · exact rest _ _
theorem named (B j J chals) (l : Label p) : Proper (namedTotal (R := R) C B j J chals l) := by
  cases l with
  | number v => exact ite (keys ..) (sample _)
  | release v => exact (sample _).bind fun _ => each fun _ => ite (ite (map _ (keys ..)) (map _ (keys ..))) (pure' _)
  | _ => trivial
theorem lock (j l J chals B M) : Proper (lockSend (R := R) C C' byCovers j l J chals B M) := by
  refine (named ..).bind fun _ => (sample _).bind fun _ => (sample _).bind fun _ => (bodies ..).bind fun _ => ?_
  cases l with
  | number v =>
    dsimp only
    split_ifs
    · refine bind (map _ (covers v)) fun _ => bind (foldlM (fun _ _ => ?_) _ _) fun _ => trivial
      refine bind ?_ fun _ => bind (ops _) fun _ => trivial
      exact op trivial
    · trivial
  | release v =>
    refine bind (foldlM (fun _ _ => ite (foldlM (fun _ _ => ?_) _ _) (pure' _)) _ _) fun _ => trivial
    refine bind ?_ fun _ => trivial
    exact op trivial
  | _ => trivial
theorem probed (strict j v π B M) : Proper (probed (R := R) C C' strict j v π B M) := by
  unfold Wire.probed
  cases B.jobs (.number (numbered v)) with
  | none => trivial
  | some y =>
    simp only [Option.elim_some]
    split_ifs
    · exact (map _ (covers v)).bind fun _ => map _ (op trivial)
    · exact map _ (op trivial)
theorem board {f : Sender R} {t} (hf : ∀ j l J chals B M, Proper (f j l J chals B M)) (ht : ∀ j v π B M, Proper (t j v π B M)) (strict x s) :
    Proper (board C f t strict x s) := by
  unfold Wire.board
  split_ifs
  · cases x with
    | hash z => dsimp only; cases s.2.set z; exacts [map _ (op trivial), trivial]
    | send j l J chals => refine bind (hf ..) fun _ => bind ?_ fun _ => trivial; exact op trivial
    | test j v π => exact map _ (ht ..)
    | «show» j v i k => exact map _ (op trivial)
  · trivial
end Proper

theorem stepProper : StepProper := fun _ _ C C' D =>
  ⟨(Proper.serve (Proper.board C (Proper.pad C C') (Proper.probed C C' _) _) D _).map _,
    (Proper.serve (Proper.board C (Proper.lock C C') (Proper.probed C C' _) _) D _).map _⟩

end LargeTables.Wire
