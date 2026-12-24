import Graupel.Witness.Misname.Spec
/-! # Graupel: the adversaries of the two controls make few calls -/
noncomputable section
namespace Graupel.Reuse
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q R α} {n m : ℕ}
/-- The program makes at most n calls of any kind. -/
def Few (p : Prog Q R α) (n : ℕ) : Prop := Law.Calls (fun _ => true) p n
theorem Few.mono (h : Few p n) (l : n ≤ m) : Few p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw q k ih => exact fun b u => ih b (h b u) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem Few.bind {f : α → Prog Q R β} (h : Few p n) (h' : ∀ a, Few (f a) m) : Few (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact (h' a).mono (Nat.le_add_left ..)
  | draw q k ih => exact fun b u => ih b (h b u)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2 r)).mono (Nat.sub_add_comm h.1).ge⟩
theorem few_pure (a : α) : Few (pure a : Prog Q R α) n := trivial
theorem few_call (x : Q) : Few (call x : Prog Q R _) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem Few.map {f : α → β} (h : Few p n) : Few (f <$> p) n := h.bind (m := 0) fun _ => few_pure _
theorem few_each {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ i, Few (f i) n) : Few (each k f) (k * n) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ((h 0).bind fun _ => (ih fun i => h i.succ).bind (m := 0) fun _ => few_pure _).mono (by rw [Nat.succ_mul]; omega)
theorem few_ite {c : Prop} {_ : Decidable c} {p' : Prog Q R α} (h : Few p n) (h' : Few p' n) : Few (if c then p else p') n := by
  split <;> assumption
theorem few_elim {o : Option β} {f : β → Prog Q R α} (h : Few p n) (h' : ∀ b, Few (f b) n) : Few (o.elim p f) n := by
  cases o; exacts [h, h' _]
theorem Few.via {r : (x : Q) → Prog Q' R' (R x)} (hr : ∀ x, Few (r x) 1) (h : Few p n) : Few (p.via r) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b u => ih b (h b u)
  | ask x k ih => exact (Few.bind (p := r x) (hr x) fun y => ih y (h.2 y)).mono (Nat.add_sub_of_le h.1).le
theorem Few.calls {c : Q → Bool} (h : Few p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b u => ih b (h b u)
  | ask x k ih => exact ⟨(Bool.toNat_le _).trans h.1, fun r => ih r (Few.mono (h.2 r) (Nat.sub_le_sub_left (Bool.toNat_le _) _))⟩
end
variable {E : Evaluator} {F : Primitives E} {T N n : ℕ} {st : State E → ℕ → Input → Code E (Output × State E)} {α : Type}
theorem few_asks {p : Prog Oracle Oracle.Ans α} (h : Few p n) : Few (asksOf F T N st p) n := h.via fun _ => few_call _
theorem few_code {p : Code E α} (h : Few p n) : Few (asksOf F T N st (p.via (primitives F fun _ => 0))) n :=
  few_asks (h.via fun x => by cases x; exacts [few_call _, few_pure _, few_pure _])
theorem few_round {run x} (S : Finset Party) : Few (roundOf F T N st run x S.toList) 128 := by
  have each (l : List Party) : Few (roundOf F T N st run x l) l.length := by
    induction l with
    | nil => trivial
    | cons j l ih => exact ((few_call _).bind fun _ => ih.bind (m := 0) fun _ => few_pure _).mono (by simp only [List.length_cons]; omega)
  exact (each _).mono (by simpa using card_le_univ S)
theorem few_prepare {t} : Few (prepareOf F T N st t) 512 :=
  (few_round _).bind fun _ => (few_round _).bind fun _ => (few_round _).bind fun _ => (few_round _).bind (m := 0) fun _ => few_pure _
theorem few_open {run pk t named rid x I msg} : Few (openRun F T N st run pk t named rid x I msg) 16386 := by
  unfold openRun
  refine ((few_round _).bind fun r => (few_code (few_each fun _ => few_each (n := 1) fun _ => ?_)).bind fun _ =>
    (few_code (n := 2) ?_).bind fun _ => (few_code (few_each (n := 160) fun _ => few_ite ?_ (few_pure _))).bind fun _ =>
    (few_round _).bind (m := 0) fun _ => few_pure _).mono (by decide)
  · exact few_elim (few_pure _) fun _ => (few_call _).map
  · exact ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · refine (Few.bind (n := 128 * 1) (m := 32) (few_each fun _ => few_ite (few_call _).map (few_pure _)).map fun y => ?_).mono (by decide)
    cases y
    · exact few_pure _
    · refine Few.map (Few.mono (n := 16 * 1 + (16 * 1 + 0)) ?_ (by decide))
      delta pickOffset
      with_reducible refine Few.bind (few_each fun _ => ?_) fun _ => Few.bind (few_each fun _ => Few.map ?_) fun _ => few_pure _
      exacts [few_call _, few_call _]
theorem few_close {run pk t r} : Few (closeRun F T N st run pk t r) 7296 := by
  unfold closeRun
  refine ((few_round _).bind fun _ => few_asks (few_each (n := 128) fun _ => few_elim (few_pure _) fun _ =>
    Few.map (n := 128 * 1 + 0) ?_)).mono (by decide)
  delta combine
  with_reducible exact Few.bind (few_each fun _ => few_ite (few_call _) (few_pure _)) fun _ => few_pure _
theorem few_sign (pk msg s) : Few (signZero pk msg s) 4 :=
  ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
theorem few_accepts (pk msg σ) : Few (accepts (fun x => call (Oracle.H x)) 55 pk msg σ : Prog Oracle Oracle.Ans Prop) 4 :=
  ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
theorem short : Short := fun _ F T N t a m1 m2 m3 y =>
  have few : Few (reuse F T N step y.1.pk t a m1 m2 m3) (2 ^ 16) := (Few.bind (m := 4) (few_prepare.bind fun _ =>
    few_open.bind fun _ => few_close.bind fun _ => few_open.bind fun _ => few_close.bind (m := 0) fun _ => few_pure _)
    fun _ => (few_asks (few_elim (few_pure _) (few_sign _ _))).map).mono (by decide)
  ⟨few.calls, few.calls⟩
theorem _root_.Graupel.Misname.short : Misname.Short := fun _ F T N t j I msg y =>
  have few : Few (Misname.misname F T N step y.1.pk t j I msg) (2 ^ 15) := (few_prepare.bind fun _ => few_open.bind fun _ =>
    few_close.bind (m := 56 * 4) fun _ => (few_asks (few_ite (few_each fun _ => few_elim (few_pure _) (few_accepts _ _)).map
      (few_pure _))).map).mono (by decide)
  ⟨few.calls, few.calls⟩
end Graupel.Reuse
