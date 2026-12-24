import Stateless.Held.Proof.Code
import Common.Tools.Law
/-! # From the rounds to a request -/
noncomputable section
namespace Stateless.Held
open Classical Function Common Stateless.Steps
open Nunatak.Engine (B32 B64)
variable {P : Setup} {Q Memo : Type} {R : Q → Type} {α β : Type}

/-- Each answer that is no refusal has the property. -/
def Ok (φ : α → Prop) (p : OptionT (Prog Q R) α) : Prop := Leaves (fun r => ∀ a ∈ r, φ a) p.run
theorem bind_congr_leaves {φ : α → Prop} (p : Prog Q R α) (hp : Leaves φ p) {k k' : α → Prog Q R β} (e : ∀ a, φ a → k a = k' a) :
    p >>= k = p >>= k' := by
  induction p with
  | ret a => exact e a hp
  | draw p _ ih => exact congrArg (Prog.draw p) (funext fun b => ih b (hp b))
  | ask x _ ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))
theorem bind_congr_ok {φ : α → Prop} (p : OptionT (Prog Q R) α) (hp : Ok φ p) {k k' : α → OptionT (Prog Q R) β}
    (e : ∀ a, φ a → k a = k' a) : p >>= k = p >>= k' :=
  bind_congr_leaves p.run hp fun r hr => by
    cases r with
    | none => rfl
    | some a => exact e a (hr a rfl)
theorem leaves_bind {φ : α → Prop} {ψ : β → Prop} (p : Prog Q R α) (k : α → Prog Q R β) (hp : Leaves φ p)
    (h : ∀ a, φ a → Leaves ψ (k a)) : Leaves ψ (p >>= k) := by
  induction p with
  | ret a => exact h a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun b => ih b (hp b)
theorem leaves_any (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem ok_bind {ψ : α → Prop} {φ : β → Prop} (p : OptionT (Prog Q R) α) (k : α → OptionT (Prog Q R) β) (hp : Ok ψ p)
    (h : ∀ a, ψ a → Ok φ (k a)) : Ok φ (p >>= k) :=
  leaves_bind _ _ hp fun r hr => by
    cases r with
    | none => intro a ha; cases ha
    | some a => exact h a (hr a rfl)
theorem ok_any (p : OptionT (Prog Q R) α) : Ok (fun _ => True) p := by
  have := leaves_bind (ψ := fun r : Option α => ∀ a ∈ r, True) p.run pure (leaves_any _) fun a _ _ _ => trivial
  rwa [bind_pure] at this
theorem ok_pure {φ : α → Prop} {a : α} (h : φ a) : Ok φ (pure a : OptionT (Prog Q R) α) := fun b hb => by cases hb; exact h
theorem ok_need (p : Prop) : Ok (fun _ => p) (need p : OptionT (Prog Q R) Unit) := by
  unfold need
  split
  · exact ok_pure ‹_›
  · intro b hb; cases hb
theorem ok_some (x : Option α) : Ok (fun a => x = some a) (some' x : OptionT (Prog Q R) α) := fun _ hb => hb
theorem ok_each : ∀ {n : ℕ} (f : Fin n → OptionT (Prog Q R) α) (I : Fin n → α → Prop), (∀ i, Ok (I i) (f i)) →
    Ok (fun v => ∀ i, I i (v i)) (each n f)
  | 0, _, _, _ => ok_pure fun i => i.elim0
  | n + 1, f, I, h => ok_bind _ _ (h 0) fun a ha =>
      ok_bind _ _ (ok_each (fun i => f i.succ) (fun i => I i.succ) fun i => h i.succ) fun v hv => ok_pure (Fin.cases ha hv)

variable {h h' : Hook P Q R Memo} {A : Mat} {s : Sess} {l : Dig} {y : Place}

theorem encrypt_eq (a : Agree h h' A s l y) (n V x) : encrypt h s n V y x = encrypt h' s n V y x := by
  funext m
  have d1 := a.draw (.pad (s.party y) (s.party x) V) (Sym2.mem_mk_left _ _)
  have d2 (c) := a.draw (.link (s.party y) (s.party x) V c) (Sym2.mem_mk_left _ _)
  cases m <;> simp only [encrypt, d1, d2]
theorem decrypt_eq (a : Agree h h' A s l y) (n V x) : decrypt h s n V x y = decrypt h' s n V x y := by
  funext w
  have d1 := a.draw (.pad (s.party x) (s.party y) V) (Sym2.mem_mk_right _ _)
  have d2 (c) := a.draw (.link (s.party x) (s.party y) V c) (Sym2.mem_mk_right _ _)
  simp only [decrypt, d1, d2]
theorem open_eq (a : Agree h h' A s l y) (n d) (z : Run P Memo) : openDelivery h s y n d z = openDelivery h' s y n d z := by
  simp only [openDelivery, slotOf_eq a.ro, decrypt_eq a, a.ro]
/-- A delivery that opens holds due messages alone. -/
theorem open_due (n d) (z : Run P Memo) : Ok (fun r => ∀ x, (r.1 x).isSome → s.Due n x y) (openDelivery h s y n d z) := by
  unfold openDelivery
  refine ok_bind _ _ (ok_need _) fun _ hd => ?_
  refine ok_bind _ _ (ok_each _ (fun x r => r.isSome → s.Due n x y) fun x => ?_) fun v hv =>
    ok_bind _ _ (ok_any _) fun _ _ => ok_pure hv
  split
  · exact ok_pure (by simp)
  · refine ok_bind _ _ (ok_any _) fun _ _ => ok_bind _ _ (ok_any _) fun _ _ => ok_bind _ _ (ok_any _) fun _ _ =>
      ok_bind _ _ (ok_any _) fun _ _ => ?_
    have := (hd x).2
    split
    · rename_i w e
      rw [map_eq_pure_bind]
      exact ok_bind _ _ (ok_any _) fun _ _ => ok_pure fun _ => this.1 (by simp [e])
    · exact ok_pure (by simp)

theorem round_eq (a : Agree h h' A s l y) (hd : s.S.Distinct) (g n V inbox z)
    (hin : ∀ x, (inbox x).isSome → s.Due (n - 1) x y) : round h A s l g y n V inbox z = round h' A s l g y n V inbox z := by
  have n01 : ((0 : Place) = 1) = False := by decide
  have n02 : ((0 : Place) = 2) = False := by decide
  have n10 : ((1 : Place) = 0) = False := by decide
  have n12 : ((1 : Place) = 2) = False := by decide
  have n20 : ((2 : Place) = 0) = False := by decide
  have n21 : ((2 : Place) = 1) = False := by decide
  unfold Steps.round
  obtain rfl | rfl | rfl := (by decide : ∀ y : Place, y = 0 ∨ y = 1 ∨ y = 2) y
  · simp only [a.draw (.adder s.S.E₂ V) hd.2.1.symm, a.draw (.adder s.S.E₁ V) hd.1.symm, dealer_eq a hd, encrypt_eq a, if_true]
  · have ev (z) := first_eq a hd g n inbox z fun hi e => by
      have := (hin 2 hi).2
      subst e
      simp only [n12, n21, n20, n10] at this
      split_ifs at this <;> first | omega | simp at this
    simp only [a.draw (.adder s.S.E₂ V) hd.2.2.symm, ev, encrypt_eq a, n10, ne_eq, not_true, and_false, if_false]
  · have ev (z) := second_eq a hd g n inbox z fun hi => by
      have := (hin 1 hi).2
      simp only [n12, n21, n20, n10] at this
      constructor <;> intro e <;> subst e <;> split_ifs at this <;> first | omega | simp at this
    simp only [a.draw (.adder s.S.E₁ V) hd.2.2, ev, encrypt_eq a, n20, ne_eq, not_true, and_false, if_false]

theorem rounds_eq (rq : Request P) (a : Agree h h' A rq.sess l y) (hd : rq.sess.S.Distinct) (hy : rq.sess.party y = rq.party) (g) :
    rounds h A l rq y g = rounds h' A l rq y g := by
  have step (x : Said P × Run P Memo) (d : Delivery P × ℕ) :
      (openDelivery h rq.sess y d.2 d.1 x.2 >>= fun r => round h A rq.sess l g y (d.2 + 1) r.2 r.1 x.2) =
      (openDelivery h' rq.sess y d.2 d.1 x.2 >>= fun r => round h' A rq.sess l g y (d.2 + 1) r.2 r.1 x.2) := by
    rw [← open_eq a]
    exact bind_congr_ok _ (open_due _ _ _) fun r hr => round_eq a hd g _ _ _ _ hr
  have c (f) := a.draw (.cookie rq.party l f) hy.symm
  have m (j f) := a.draw (.directed rq.party j l f) (hy ▸ Sym2.mem_mk_left _ _)
  have z (V z) := round_eq a hd g 0 V (fun _ => none) z (by simp)
  unfold rounds
  simp only [step, c, m, z, a.ro]

theorem holds_eq (a : Agree h h' A s l y) : holds h s l y = holds h' s l y := by
  funext f
  have c := a.draw (.cookie (s.party y) l f.1) rfl
  have m (j) := a.draw (.directed j (s.party y) l f.1) (Sym2.mem_mk_right _ _)
  unfold holds
  simp only [c, m]

theorem reply_eq (rq : Request P) (a : ∀ y, rq.sess.S.Distinct → rq.sess.party y = rq.party → Agree h h' A rq.sess l y) :
    reply h A l rq = reply h' A l rq := by
  unfold reply start
  simp only [bind_assoc]
  refine bind_congr_ok _ (ok_need _) fun _ hv => bind_congr_ok _ (ok_some _) fun y hy => ?_
  have hy : rq.sess.party y = rq.party := by simpa using List.find?_some hy
  have a := a y hv.1 hy
  split
  · simp only [pure_bind, rounds_eq rq a hv.1 hy]
  · simp only [bind_assoc, pure_bind, rounds_eq rq a hv.1 hy, holds_eq a]
end Stateless.Held
