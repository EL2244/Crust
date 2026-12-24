import Small.LowE
/-! Events of expressions, and tests. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {C : Cfg} {x : Ctx} {d : Dyn} {live : Nat → Prop} {v : Lang.St} {E : Env} {enter : Fn → Nat → Ir.St → Out} {frame : Nat}

theorem Words.run_turns {f : Words} {l : List Nat} {u : List (List Nat)} (h : ∀ rest, f d (l ++ rest) = (u, rest)) (κ : Unit → Tr) :
    Turns (f.run d κ) [.leak l] (u.map .leak) (κ ()) := by
  have e := h []
  rw [List.append_nil] at e
  have := Turns.puts u fun _ => κ ()
  rw [show u = (f d l).1 by rw [e]] at this ⊢
  exact Turns.get_leak (k := fun ws => (forIn (f d ws).1 PUnit.unit (fun l _ => do K.put l; pure (.yield PUnit.unit)) : K PUnit) fun _ => κ ()) l this
theorem Words.shown_turns {f : Words} {l : List Nat} {u : List (List Nat)} (h : ∀ rest, f d (l ++ rest) = (u, rest)) (a : Nat)
    (κ : Nat → Tr) : Turns (f.shown d κ) [.leak l, .leak [a]] (u.map .leak) (κ a) := by
  exact ((Words.run_turns h _).trans (Turns.get_leak [a] (.refl _))).cast rfl (List.append_nil _)
/-- The test holds if and only if the value is not 0. -/
theorem lowT_sound (hb : d.base = E.base) {c : Expr} {n0 n p k a b f s val} (h : lowT C x c n = some (p, k, a, b, f)) (hn : n0 ≤ n)
    (hv : View x n0 d live v s) (ho : c.only live) (ht : ∀ T ∈ c.tables, TabAt C d.base s T) (he : c.eval v = some val) :
    ∃ u s', exec E enter d.fp frame p s = some (List.map .leak u, false, s') ∧ Same n s s' ∧ a.val s' < 2 ^ 64 ∧ b.val s' < 2 ^ 64 ∧
      k.holds (a.val s') (b.val s') = decide (val ≠ 0) ∧ ∀ rest, f d (c.leak v ++ rest) = (u, rest) := by
  have gen : ∀ {p o n' f}, lowE C x false c n = some (p, o, n', f) → ∃ u s', exec E enter d.fp frame p s = some (List.map .leak u, false, s') ∧
      Same n s s' ∧ o.val s' < 2 ^ 64 ∧ (Opd.lit 0).val s' < 2 ^ 64 ∧ Cond.ne.holds (o.val s') ((Opd.lit 0).val s') = decide (val ≠ 0) ∧
      ∀ rest, f d (c.leak v ++ rest) = (u, rest) := fun h1 => by
    obtain ⟨-, -, x1, u, s1, e1, k1, y1, w1⟩ := lowE_sound (enter := enter) (frame := frame) hb c h1 hn hv ho ht he
    simp only [Bool.false_eq_true, if_false, Nat.add_zero] at y1
    exact ⟨u, s1, e1, k1, y1 ▸ Nat.lt_of_lt_of_le x1 (lim_64 _), show 0 < _ by decide, by rw [y1]; rfl, w1⟩
  unfold lowT at h
  split at h
  · rename_i op w a' b'
    split at h
    · rename_i k' hk
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨p1, o1, n1, f1, h1, p2, o2, n2, f2, h2, rfl, rfl, rfl, rfl, rfl⟩ := h
      simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨va, ea, vb, eb, he⟩ := he
      obtain ⟨l1, b1, x1, u1, s1, e1, k1, y1, w1⟩ := lowE_sound (enter := enter) (frame := frame) hb a' h1 hn hv ho.1
        (fun T hT => ht T (List.mem_append_left _ hT)) ea
      obtain ⟨l2, b2, x2, u2, s2, e2, k2, y2, w2⟩ := lowE_sound (enter := enter) (frame := frame) hb b' h2 (Nat.le_trans hn l1) (hv.same k1 hn) ho.2
        (fun T hT => (ht T (List.mem_append_right _ hT)).same k1) eb
      simp only [Bool.false_eq_true, if_false, Nat.add_zero] at y1 y2
      rw [← k2.opd b1] at y1
      refine ⟨u1 ++ u2, s2, by rw [List.map_append]; exact exec_seq e1 e2, k1.trans k2 l1, y1 ▸ Nat.lt_of_lt_of_le x1 (lim_64 _),
        y2 ▸ Nat.lt_of_lt_of_le x2 (lim_64 _), ?_, fun rest => ?_⟩
      · rw [y1, y2]
        cases op <;> cases hk <;> cases he <;> simp [Cond.holds]
      · have : op.leak w va vb = [] := by cases op <;> cases hk <;> rfl
        simp only [Expr.leak, ea, eb, Option.getD_some, this, List.append_assoc, List.append_nil, Words.seq, w1, w2]
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨p1, o1, n1, f1, h1, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact gen h1
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨p1, o1, n1, f1, h1, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact gen h1

end Small
