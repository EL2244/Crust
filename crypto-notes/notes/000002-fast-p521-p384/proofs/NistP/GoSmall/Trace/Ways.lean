import NistP.GoSmall.Trace.Sound
import NistP.GoSmall.Check.TraceWays
/-! # The shortcuts of the two curves are right -/
namespace NistP.GoSmall.Trace

theorem opOf_spec {F : Forms} {n o} (e : F.opOf n = o) (h : 0 < o) : ∃ m, n = "element" ++ F.name ++ m ∧ (o = 1 ∧ m = ".mul" ∨ o = 2 ∧ m = ".add" ∨ o = 3 ∧ m = ".sub" ∨ o = 4 ∧ m = ".sqr") := by
  unfold Forms.opOf at e
  split_ifs at e <;> subst e <;> simp_all

theorem fits_apart {F : Forms} {z x} (h : F.apart z x) : F.fits z x = true := by simpa [Forms.apart, Forms.fits, or_assoc] using h

theorem ways_right {D : Ideal} {F : Forms} (h : ∃ V, F = forms384 V ∨ F = forms521 V) (f : ∀ f, free f → ∀ a, D.pre f a) : F.ways.Right D := by
  have P : ∀ c ∈ ["element384", "element521"], ∀ m ∈ ["mul", "add", "sub", "sqr"], parts (c ++ "." ++ m) = [c, m] := by decide +kernel
  have Q : parts "lent" = ["lent"] := by decide +kernel
  simp only [List.forall_mem_cons, String.reduceAppend] at P
  obtain ⟨V, h⟩ := h
  refine ⟨fun _ _ _ _ _ => rfl, fun k n a q i e => ?_, fun n a d w k i c x e g => ?_, f⟩
  · replace e : F.quick k n a = some q := e
    show _ ∧ _ ∧ Forms.lost n a = none ∧ F.act _ _ = _
    unfold Forms.quick at e
    split at e
    · simp only [Bool.cond_eq_ite, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Option.ite_none_right_eq_some] at e
      obtain ⟨⟨a1, a2⟩, e⟩ := e
      obtain ⟨m, rfl, hm⟩ := opOf_spec (n := n) (F := F) rfl (by by_contra z; simp [Nat.eq_zero_of_not_pos z] at e)
      refine ⟨by unfold kindOf; split <;> simp_all; rcases h with rfl | rfl <;> rcases hm with ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ | ⟨-, _, _, rfl⟩ <;> contradiction, by simp, rfl, ?_⟩
      replace a1 := fits_apart a1; replace a2 := fits_apart a2
      rcases h with rfl | rfl <;> rcases hm with ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, rfl⟩ <;> rw [o] at e <;>
        simp only [Forms.act, show ∀ V, (forms384 V).name = "384" from fun _ => rfl, show ∀ V, (forms521 V).name = "521" from fun _ => rfl, String.reduceAppend, P, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, if_true, a1, a2] <;>
        simp [show ∀ V, (forms384 V).heaviest = 1 from fun _ => rfl, show ∀ V, (forms521 V).heaviest = 7 from fun _ => rfl, Forms.weight] at e ⊢ <;> first | (subst e; rfl) | (obtain ⟨c, rfl⟩ := e; exact ⟨c, rfl⟩)
    · simp only [Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, Option.ite_none_right_eq_some, Option.some.injEq] at e
      obtain ⟨⟨o, a1⟩, rfl⟩ := e
      obtain ⟨m, rfl, hm⟩ := opOf_spec o (by decide)
      obtain rfl : m = ".sqr" := by simpa using hm
      replace a1 := fits_apart a1
      rcases h with rfl | rfl <;> refine ⟨rfl, by simp, rfl, ?_⟩ <;>
        simp only [Forms.act, show ∀ V, (forms384 V).name = "384" from fun _ => rfl, show ∀ V, (forms521 V).name = "521" from fun _ => rfl, String.reduceAppend, P, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, if_true, a1] <;> rfl
    · cases e
  · replace e : Forms.lost n a = some (d, w) := e
    replace g : F.act k _ = some x := g
    unfold Forms.lost at e
    split at e; swap; · cases e
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rcases h with rfl | rfl <;>
      simp only [Forms.act, Q, forms384, forms521, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, String.reduceAppend, String.reduceEq, if_false, or_self, if_true] at g <;>
      split at g <;> cases g <;> rename_i z <;> cases z <;> intro j hj <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj <;> have := List.mem_range.1 (List.mem_filter.1 hy).1 <;> omega

end NistP.GoSmall.Trace
