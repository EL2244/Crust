import Graupel.Trace.Statement.Line
/-! # The numbers of a line fix the line -/
namespace Graupel.Trace
open Graupel.Proof.Noise (Name)
open Graupel.Proof.Noise.Slots (Slot)

/-- The numbers f a can be read off the front of a longer list. -/
def Front {β : Type} (f : β → List ℕ) : Prop := ∀ a b r s, f a ++ r = f b ++ s → a = b ∧ r = s
namespace Front
variable {β γ : Type} {f : β → List ℕ} {g : γ → List ℕ}
theorem one {v : β → ℕ} (h : v.Injective) : Front fun x => [v x] := fun _ _ _ _ e =>
  ⟨h (List.cons.inj e).1, (List.cons.inj e).2⟩
theorem pair (hf : Front f) (hg : Front g) : Front fun x : β × γ => f x.1 ++ g x.2 := fun a b r s e => by
  rw [List.append_assoc, List.append_assoc] at e
  have k := hf _ _ _ _ e
  exact ⟨Prod.ext k.1 (hg _ _ _ _ k.2).1, (hg _ _ _ _ k.2).2⟩
theorem flat (hf : Front f) : ∀ (a b : List β) r s, a.length = b.length → a.flatMap f ++ r = b.flatMap f ++ s → a = b ∧ r = s
  | [], [], _, _, _, e => ⟨rfl, e⟩
  | x :: a, y :: b, r, s, n, e => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at e
    have k := hf _ _ _ _ e
    have m := flat hf a b r s (Nat.succ.inj n) k.2
    exact ⟨by rw [k.1, m.1], m.2⟩
theorem many (hf : Front f) : Front (counted f) := fun a b r s e => hf.flat a b r s (List.cons.inj e).1 (List.cons.inj e).2
theorem number : Front fun x : ℕ => [x] := one fun _ _ => id
theorem value : Front fun x : ZMod P4 => [x.val] := one (ZMod.val_injective P4)
theorem slot : Front fun s : Slot => [slotCode s] := one fun a b e => by
  rw [slotCode, slotCode] at e
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
theorem row : Front fun r : Fin 3 × Fin 20 => [20 * r.1.val + r.2.val] := one fun a b e =>
  Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem keys : keyCode.Injective := fun a b e => by
  cases a <;> cases b <;> simp only [keyCode] at e <;> first | omega | exact congrArg _ (Fin.ext (by omega))
theorem option : Front maybe := fun a b r s e => by
  cases a <;> cases b <;> simp_all [maybe]
theorem pattern : Front Pattern.code := fun a b r s e => by
  cases a <;> cases b <;> simp only [Pattern.code, List.cons_append, List.cons.injEq, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat,
    OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, zero_ne_one, one_ne_zero, false_and, true_and] at e
  · simpa using slot.many _ _ _ _ e
  · simpa [and_assoc] using (row.many.pair value.many).pair value ((_, _), _) ((_, _), _) _ _ e
  · simpa [and_assoc] using (slot.pair value).many.pair value (_, _) (_, _) _ _ e
theorem constant : Front Constant.code := fun a b r s e => by
  cases a <;> cases b <;> simp only [Constant.code, List.cons_append, List.nil_append, List.cons.injEq, Nat.reduceEqDiff,
    OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, zero_ne_one, one_ne_zero, false_and,
    true_and] at e
  · refine ⟨congrArg _ ?_, e.2.2⟩
    have := e.2.1
    split_ifs at this <;> omega
  · exact ⟨by rw [e.1, ZMod.val_injective P4 e.2.1], e.2.2⟩
  · exact ⟨by rw [e.1, (pattern _ _ _ _ e.2).1], (pattern _ _ _ _ e.2).2⟩
  · exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · exact ⟨by rw [Fin.ext e.1, Fin.ext e.2.1, Fin.ext e.2.2.1], e.2.2.2⟩
  · exact ⟨rfl, e⟩
theorem terms : Front (counted fun x : ℕ × Constant => x.1 :: x.2.code) := (number.pair constant).many
theorem whole (hf : Front f) {a b} (e : f a = f b) : a = b := (hf a b [] [] (by rw [e])).1
theorem call : Call.code.Injective := fun a b e => by
  cases a <;> cases b <;> simp only [Call.code, List.cons_append, List.cons.injEq, Nat.reduceEqDiff,
    OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, zero_ne_one, one_ne_zero, false_and,
    true_and, and_true] at e
  · rw [Fin.ext e]
  · rw [Fin.ext e]
  · simpa using (terms.pair constant).whole (a := (_, _)) (b := (_, _)) e
  · rw [e.1, keys e.2]
  · have := ((number.pair number).many.pair option).whole (a := (_, _)) (b := (_, _)) e.2.2
    rw [keys e.1, e.2.1, (Prod.mk.inj this).1, (Prod.mk.inj this).2]
  · rw [e.1, e.2]
  · rw [e]
  · rw [e]
  · rw [e.1, Option.map_injective keys (option.whole e.2)]
  · rw [terms.whole e]
  · rw [e.1, Fin.ext e.2]
end Front
theorem line_of_code {c c' : Line} (h : c'.call.drop < c'.level) (e : c.code = c'.code) : c = c' := by
  obtain ⟨n, c, l, s, p⟩ := c
  obtain ⟨n', c', l', s', p'⟩ := c'
  simp only [Line.code, Line.out, List.cons.injEq] at e h
  obtain ⟨a, b, rfl, rfl, k⟩ := e
  cases Front.call k
  rw [Nat.add_right_cancel a, show l = l' by omega]
theorem list_of_code : ∀ (l l' : List Line), (∀ c ∈ l', c.call.drop < c.level) → l.map Line.code = l'.map Line.code → l = l'
  | [], [], _, _ => rfl
  | c :: l, c' :: l', h, e => by
    rw [line_of_code (h c' List.mem_cons_self) (List.cons.inj e).1,
      list_of_code l l' (fun x hx => h x (List.mem_cons_of_mem _ hx)) (List.cons.inj e).2]
end Graupel.Trace
