import Moulin.JBorneA
import SpongeJoin.JRelDef
/-! What depends on ML-KEM or on the pad in Moulin/JBorneA, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]

variable {W : Num → Com} {U : Setup} {Ω : Pt → Big} {b : BK} {σ : Type} {Q : Proc σ} {P : SP}
theorem facts (hW : ∀ d, (W d).Fit) (hh : Honest W Q.who) (h : Started U W Ω b Q P) : Facts W Q P := by
  obtain ⟨file, _, ht, -, hf⟩ := h.task
  have n1 := (hW Q.who.1).2.2.2.1; have n2 := (hW Q.task.other).2.2.2.1
  have wv : P.p.2.val = Q.who.2 := by rw [h.who.1]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hh.1 n1)
  have hi := h.who.2
  have sv : ∀ {c : Com}, c.N ≤ 128 → SetOk c Q.task.inp → (toFin (setOf Q.task.inp)).map (·.val) = setOf Q.task.inp :=
    fun hc s => toFin_val fun i x => Nat.lt_of_lt_of_le (s.2.1 i x) hc
  have sl : (toFin (setOf Q.task.inp)).length = (setOf Q.task.inp).length := List.length_map ..
  cases he : Q.task.e <;> simp only [taskOf, he, reduceCtorEq, if_false, if_true] at ht hi
  case keygen =>
    split at ht
    · next e =>
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj ht)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Proc.run, he, ← e1, ← e2, inpOf, e, hi, idOf_old, wv]
      · simp
      · simp
      · exact fun _ => toFin_val fun i x => Nat.lt_of_lt_of_le (List.mem_range.1 x) n1
      · simp
    · cases ht
  case batch =>
    obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨e, ht⟩ := Option.ite_none_right_eq_some.1 ht
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj ht)
      obtain ⟨s, -, r, -, k1, -, k2, k3⟩ := e
      have sp := split_inp (s.long (hW _))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Proc.run, he, ← e1, ← e2, inpOf, hi, idOf_old, wv]
      · refine ⟨by simp, trivial, trivial, ?_, trivial⟩
        simp only [reduceCtorEq, if_false, if_true, getD_map_some, (hf x hx).1, sl, sv n1 s, s.2.2.2]
        rw [r] at sp; exact sp
      · exact fun _ => (sv n1 s).symm
      · simp
      · refine fun _ => ⟨?_, ⟨(s.1.sublist (List.take_sublist ..)).imp fun a => Nat.ne_of_lt a, fun i x => s.2.1 i (List.mem_of_mem_take x),
          by rw [holders, List.length_take]; omega⟩, fun k e => by cases e; exact (hf x hx).2.2⟩
        simp only [holders, E2E.Head.W, true_and]
        rw [if_pos (by omega), List.map_take, sv n1 s]
  case leave =>
    obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.1 ht
    split at ht
    · next e =>
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj ht)
      obtain ⟨s, -, a1, a2, a3, -, r⟩ := e
      have sp := split_inp (s.long (hW _))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Proc.run, he, ← e1, ← e2, inpOf, hi, idOf_old, wv]
      · refine ⟨by simp, trivial, trivial, ?_, trivial⟩
        simp only [reduceCtorEq, if_false, if_true, getD_map_some, (hf x hx).1, sl, sv n1 s, s.2.2.2]
        rw [r, a1, a2, a3] at sp; exact sp
      · exact fun _ => (sv n1 s).symm
      · simp
      · simp
    · cases ht
  case join =>
    obtain ⟨k, hk, ht⟩ := Option.bind_eq_some_iff.1 ht
    split at ht
    · next e =>
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj ht)
      obtain ⟨s, a1, a2, a3, -⟩ := e
      have lg := s.long (hW _)
      have sp := split_inp lg
      have r : Q.task.inp.drop (68 + (setOf Q.task.inp).length) = k.pk ++ encQ k.t := by
        unfold Spec.keyIn at hk
        split at hk
        · next c => cases hk; exact (choose_spec c).2.symm
        · cases hk
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Proc.run, he, ← e1, ← e2, inpOf, hi, idOf_new, wv]
      · refine ⟨by simp, trivial, trivial, ?_, trivial⟩
        simp only [reduceCtorEq, if_false, if_true, getD_map_some, bytes_yAt h.bytes.1 (by omega), sl, sv n2 s, s.2.2.2]
        rw [r, a1, a2, a3] at sp; exact sp
      · exact fun _ => (sv n2 s).symm
      · simp
      · simp
    · cases ht
  all_goals cases ht
end Threshold.Moulin.Ora
