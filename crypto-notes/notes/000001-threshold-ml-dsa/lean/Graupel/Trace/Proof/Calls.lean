import Graupel.Trace.Proof.Sums
import Graupel.Trace.Statement.Block
open Graupel.Proof
/-! # The copied operations agree with those of the program

Same says that a piece of the program and its copy give one result and the same steps. -/
namespace Graupel.Trace
open Graupel.Proof.Rows hiding Name
open Graupel.Proof.Noise (Name dropped specials)
open Graupel.Proof.Noise.Slots (Build Ct U Env)

namespace Copy
theorem pin_eq {β : Type} (u : U) (f : U → β) : pin u f = f u := by
  simp only [pin, force_eq, unitOfPair, ZMod.natCast_zmod_val, u.val_inv, dite_true]
theorem first_eq {β : Type} {n : ℕ} (b : β) (f : Fin n → β) : first b f = Fin.cons b f :=
  funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨_ + 1, _⟩ => rfl
theorem unitOf_eq : unitOf = Noise.Slots.unitOf := funext fun n => by
  simp only [unitOf, unitOfPair, Noise.Slots.unitOf, ZMod.natCast_zmod_val]
  by_cases h : IsUnit (n : ZMod P4)
  · rw [dif_pos h, dif_pos (ZMod.mul_inv_of_unit _ h)]; exact Units.ext rfl
  · rw [dif_neg h, dif_neg fun k => h (IsUnit.of_mul_eq_one _ k)]
theorem gone_eq : gone = Noise.Slots.gone := by funext l d; rw [gone, unitOf_eq]; rfl
theorem lowered_eq (a : Ct) (d w : ℕ) :
    lowered a d w = pure ⟨w, a.level - d, a.factor / Noise.Slots.gone a.level d, a.e⟩ := by
  simp only [lowered, force_eq, pin_eq, gone_eq]
end Copy

/-! ## Agreement -/
open Graupel.Trace.Copy (Draw force_eq pin_eq gone_eq lowered_eq)
structure Same {β : Type} (m : Build β) (d : Draw β) : Prop where
  out : ∀ n, ∃ l : List Line, (∀ E, (m n).2.map (·.step E) = l.flatMap (·.steps (·.element E))) ∧
    ∀ acc, d n acc = ((m n).1, n + (m n).2.length, l.reverse ++ acc)
theorem steps_length : Sized := fun E c => by
  obtain ⟨n, c, l, s, e⟩ := c
  cases c with
  | mulsum t rest k d =>
    have h : (t.flatMap fun x => [Noise.Step.fold x.1, .fold x.2]).length = 2 * t.length := by
      induction t with
      | nil => rfl
      | cons x t ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
    cases rest <;> simp only [Line.steps, Call.last, List.length_append, h] <;> rfl
  | _ => rfl
namespace Same
variable {β γ : Type}
theorem pure (b : β) : Same (Pure.pure b) (Pure.pure b) := ⟨fun _ => ⟨[], fun _ => rfl, fun _ => rfl⟩⟩
theorem bind {m : Build β} {d : Draw β} {f : β → Build γ} {g : β → Draw γ} (h : Same m d) (k : ∀ b, Same (f b) (g b)) :
    Same (m >>= f) (d >>= g) := .mk fun n => by
  obtain ⟨l, a, b⟩ := h.out n
  obtain ⟨l', a', b'⟩ := (k (m n).1).out (n + (m n).2.length)
  refine ⟨l ++ l', fun E => (List.map_append ..).trans (by rw [a, List.flatMap_append]; exact congrArg _ (a' E)), fun acc => ?_⟩
  show (match d n acc with | (b, n, l) => g b n l) = (_, n + List.length (_ ++ _), _)
  rw [b, List.length_append, ← add_assoc, List.reverse_append, List.append_assoc]
  exact b' _
theorem ite {c : Prop} {i j : Decidable c} {a b : Build β} {a' b' : Draw β} (h : Same a a') (k : Same b b') :
    Same (@_root_.ite _ c i a b) (@_root_.ite _ c j a' b') := by
  by_cases x : c <;> simpa [x]
instance : Nonempty Env := ⟨⟨⟨0, 0, 0, 0⟩, Classical.arbitrary _⟩⟩
/-- One line stands for the steps of m, and the result reads the wire of the last step. -/
theorem call {m : Build β} {c : Call} {l s e : ℕ} {g : ℕ → Draw β} (r : ℕ → β) (hg : ∀ w, g w = Pure.pure (r w))
    (h : ∀ n E, (m n).2.map (·.step E) = Line.steps (·.element E) ⟨n, c, l, s, e⟩) (k : ∀ n, (m n).1 = r (n + c.last)) :
    Same m (Copy.put c l s e >>= g) := .mk fun n => by
  have len : (m n).2.length = c.last + 1 := by
    have E : Env := Classical.arbitrary _
    rw [← List.length_map (·.step E), h, steps_length]
  refine ⟨[⟨n, c, l, s, e⟩], fun E => by rw [h, List.flatMap_singleton], fun acc => ?_⟩
  show (match Copy.put c l s e n acc with | (b, n, l) => g b n l) = _
  simp only [Copy.put, force_eq, hg, len, k]
  rfl
theorem write {x : Noise.Slots.Line} {c : Call} {l s e} (z : c.last = 0) (h : ∀ n E, [x.step E] = Line.steps (·.element E) ⟨n, c, l, s, e⟩) :
    Same (Noise.Slots.write x) (Copy.put c l s e) := .mk fun n =>
  ⟨[⟨n, c, l, s, e⟩], fun E => (h n E).trans (List.flatMap_singleton ..).symm, fun _ => by
    simp only [Copy.put, force_eq, z]; rfl⟩
theorem each : ∀ {n : ℕ} {f : Fin n → Build β} {g : Fin n → Draw β}, (∀ i, Same (f i) (g i)) → Same (Noise.Slots.each f) (Copy.each g)
  | 0, _, _, _ => pure _
  | _ + 1, _, _, h => (h 0).bind fun _ => (each fun i => h i.succ).bind fun _ => Copy.first_eq .. ▸ pure _
theorem loop {f : ℕ → β → Build β} {g : ℕ → β → Draw β} {b : β} (h : ∀ i b, Same (f i b) (g i b)) :
    ∀ n, Same (Noise.Slots.loop f b n) (Copy.loop g b n)
  | 0 => pure _
  | n + 1 => (loop h n).bind (h n)
theorem rescale (a d) : Same (Noise.Slots.rescale a d) (Copy.rescale a d) :=
  call _ (lowered_eq a d) (fun _ _ => rfl) fun _ => rfl
theorem apply (a n) : Same (Noise.Slots.apply a n) (Copy.apply a n) :=
  call _ (lowered_eq a 0) (fun _ _ => rfl) fun _ => rfl
theorem zero : (Constant.int 0).element = 0 := funext fun _ => Int.cast_zero
theorem one : (Constant.int 1).element = 1 := funext fun _ => Int.cast_one
theorem minus : (Constant.int (-1)).element = -1 := funext fun _ => by simp [Constant.element]
theorem ptdot {a t k0 t' k0'} (h : t = t'.map fun x => (x.1, x.2.element)) (h0 : k0 = Constant.element k0') :
    Same (Noise.Slots.ptdot a t k0) (Copy.ptdot a t' k0') := by
  subst h h0
  simp only [Copy.ptdot, force_eq]
  refine call (fun w => { a with wire := w }) (fun _ => rfl) (fun n E => ?_) fun _ => rfl
  show [Noise.Step.sum _ _, .cover n] = [Noise.Step.sum _ _, .cover n]
  simp only [List.map_map, Function.comp_def]
theorem truncate (a l) : Same (Noise.Slots.truncate a l) (Copy.truncate a l) := ptdot (by simp [one]) zero.symm
theorem add (a b) : Same (Noise.Slots.add a b) (Copy.add a b) := ptdot (by simp [one]) zero.symm
theorem sub (a b) : Same (Noise.Slots.sub a b) (Copy.sub a b) := ptdot (by simp [one, minus]) zero.symm
theorem lincomb (t k0 l f e n) : Same (Noise.Slots.lincomb t k0 l f e n) (Copy.lincomb t k0 l f e n) := by
  simp only [Copy.lincomb, pin_eq]
  exact ptdot (by rw [List.map_map]; rfl) rfl
theorem folds (E : Env) : ∀ t n, (Noise.Slots.folds t n).1 = pairsFrom n t.length ∧ (Noise.Slots.folds t n).2.length = 2 * t.length ∧
    (Noise.Slots.folds t n).2.map (·.step E) = t.flatMap fun x => [.fold x.1.wire, .fold x.2.wire]
  | [], _ => ⟨rfl, rfl, rfl⟩
  | x :: t, n => by
    obtain ⟨a, b, c⟩ := folds E t (n + 2)
    refine ⟨congrArg ((n, n + 1) :: ·) a, ?_, ?_⟩
    · show ((Noise.Slots.folds t (n + 2)).2 ++ []).length + 2 = _
      rw [List.append_nil, b, List.length_cons]; omega
    · show _ :: _ :: List.map _ ((Noise.Slots.folds t (n + 2)).2 ++ []) = _
      rw [List.append_nil, c]; rfl
theorem mulSum (t rest l f e n d) : Same (Noise.Slots.mulSum t rest l f e n d) (Copy.mulSum t rest l f e n d) := by
  simp only [Copy.mulSum, force_eq]
  refine call _ (lowered_eq ⟨0, l, f, e⟩ d) (fun w E => ?_) fun w => ?_
  · obtain ⟨a, b, c⟩ := folds E t w
    cases rest
    · show List.map _ ((Noise.Slots.folds t w).2 ++ _) = _
      simp only [Line.steps, List.map_append, c, List.flatMap_map, List.length_map, a, b]
      rfl
    · show List.map _ ((Noise.Slots.folds t w).2 ++ _) = _
      simp only [Line.steps, List.map_append, c, List.flatMap_map, List.length_map, a, b]
      rfl
  · obtain ⟨-, b, -⟩ := folds (Classical.arbitrary _) t w
    cases rest
    · show (⟨w + (Noise.Slots.folds t w).2.length + 2, _, _, _⟩ : Ct) = _
      simp only [b, Call.last, List.length_map, add_assoc]; rfl
    · show (⟨w + (Noise.Slots.folds t w).2.length + 5, _, _, _⟩ : Ct) = _
      simp only [b, Call.last, List.length_map, add_assoc]; rfl
theorem mul (a b d n) : Same (Noise.Slots.mul a b d n) (Copy.mul a b d n) := mulSum ..
theorem widen (a) : Same (Noise.Slots.widen a) (Copy.widen a) :=
  call (fun w => ⟨w, a.level, 1, 4⟩) (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl
theorem raise (a) : Same (Noise.Slots.raise a) (Copy.raise a) :=
  call (fun w => { a with wire := w, e := 4 }) (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl
theorem absorb (a : Ct) (i) : Same (Noise.Slots.absorb a.wire (Noise.Slots.seedFactor i) >>= fun w =>
    Noise.Slots.cover { a with wire := w }) (Copy.absorb a i) :=
  call (fun w => { a with wire := w }) (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl
theorem mixsum {a : Ct} {t t' s} {f : Ct → Build β} {g : Ct → Draw β} (h : t = t'.map fun x => (x.1, Constant.element x.2))
    (k : ∀ c, Same (f c) (g c)) : Same (Noise.Slots.combine t 0 >>= fun w => Noise.Slots.down { a with wire := w } 0 >>= f)
      (Copy.mixsum a t' s >>= g) := by
  have : Same (Noise.Slots.combine t 0 >>= fun w => Noise.Slots.down { a with wire := w } 0) (Copy.mixsum a t' s) := by
    subst h
    refine call _ (lowered_eq a 0) (fun n E => ?_) fun _ => rfl
    show [Noise.Step.sum _ _, .down n _ _ 0, .cover (n + 1)] = [Noise.Step.sum _ _, .down n _ _ 0, .cover (n + 1)]
    simp only [List.map_map, Function.comp_def]
    rfl
  exact ⟨fun n => (this.bind k).out n⟩
end Same
end Graupel.Trace
