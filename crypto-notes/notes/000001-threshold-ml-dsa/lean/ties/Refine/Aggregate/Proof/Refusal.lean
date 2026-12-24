import Refine.Aggregate.Statement.Lists

/-! # A list meets at most one refusal -/

namespace Refine.Aggregate
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.KeyLists
open _root_.Aggregate
open aggregate_verify.key_list (ListError)

theorem Repeats.unique {α : Type} {f : ℕ → α} {n i j i' j' : ℕ} (a : Repeats f n i j) (b : Repeats f n i' j') :
    i = i' ∧ j = j' := by
  obtain ⟨a1, -, a3, a4⟩ := a
  obtain ⟨b1, -, b3, b4⟩ := b
  obtain rfl : j = j' := by
    rcases lt_trichotomy j j' with q | q | q
    · exact absurd a3 (b4 i j a1 q)
    · exact q
    · exact absurd b3 (a4 i' j' b1 q)
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy i i' with q | q | q
  · exact absurd (a3.trans b3.symm) (a4 i i' q b1)
  · exact q
  · exact absurd (b3.trans a3.symm) (a4 i' i q a1)

theorem Repeats.not_distinct {α : Type} {f : ℕ → α} {n i j : ℕ} (a : Repeats f n i j) : ¬ Distinct f n :=
  fun d => d i j a.1 a.2.1 a.2.2.1

theorem refuses_of_address {l : Lst} {i j : ℕ} (h1 : i < j) (h2 : j < l.length)
    (e : addr (Built.key l i) = addr (Built.key l j)) : Mod.Scheme.Refuses l := by
  refine .inl (.inr (.inr (.inr (.inr (.inl fun nd => ?_)))))
  have key (k : ℕ) (hk : k < l.length) : ((l.map Prod.fst).map addr)[k]'(by simpa using hk) = addr (Built.key l k) := by
    simp [Built.key, Built.keys, List.getD_eq_getElem?_getD, hk]
  have := (nd.getElem_inj_iff (i := i) (j := j) (hi := by simp; omega) (hj := by simpa using h2)).1
    (by rw [key i (by omega), key j h2, e])
  omega

theorem refusal_unique {h l e e'} (a : Refusal h l e) (b : Refusal h l e') : e = e' := by
  have early {x : ListError} (hx : Refusal h l x) (short : ∀ i, x ≠ .Short i) : Mod.Scheme.Refuses l := by
    cases x with
    | Empty => exact .inl (.inl hx)
    | TooMany => exact .inr hx
    | Duplicate i j => exact refuses_of_address hx.2.1 hx.2.2.1 (by unfold addr; rw [show tr _ = tr _ from hx.2.2.2.1])
    | Weights => exact .inl (.inr (.inr (.inr (.inl (.inr hx.2.2)))))
    | SameAddress i j => exact refuses_of_address hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2.1
    | Short i => exact absurd rfl (short i)
    | OtherHeader => exact hx.elim
    | SaltKind => exact hx.elim
  have pair {i j i' j' : Usize} (q : i.val = i'.val ∧ j.val = j'.val) : i = i' ∧ j = j' :=
    ⟨UScalar.eq_of_val_eq q.1, UScalar.eq_of_val_eq q.2⟩
  cases e <;> cases e'
  case Short.Short i j =>
    obtain ⟨-, -, a3, a4⟩ := a
    obtain ⟨-, -, b3, b4⟩ := b
    rcases lt_trichotomy i.val j.val with q | q | q
    · exact absurd (b3 _ q) a4
    · rw [UScalar.eq_of_val_eq q]
    · exact absurd (a3 _ q) b4
  case Duplicate.Duplicate => rw [(pair (a.2.unique b.2)).1, (pair (a.2.unique b.2)).2]
  case SameAddress.SameAddress =>
    rw [(pair (a.2.2.2.unique b.2.2.2)).1, (pair (a.2.2.2.unique b.2.2.2)).2]
  case Duplicate.Weights => exact absurd b.2.1 a.2.not_distinct
  case Duplicate.SameAddress => exact absurd b.2.1 a.2.not_distinct
  case Weights.Duplicate => exact absurd a.2.1 b.2.not_distinct
  case SameAddress.Duplicate => exact absurd a.2.1 b.2.not_distinct
  all_goals first
    | rfl
    | exact absurd (early b fun _ => nofun) a.1
    | exact absurd (early a fun _ => nofun) b.1
    | exact False.elim a
    | exact False.elim b
    | (simp only [Refusal, Repeats] at a b; first | omega | (subst a; simp at b) | (subst b; simp at a))

end Refine.Aggregate
