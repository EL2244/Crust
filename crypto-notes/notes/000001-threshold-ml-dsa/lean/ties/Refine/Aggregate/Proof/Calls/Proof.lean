import Aggregate.Outer.Proof.Reader.RefPure
import Refine.Aggregate.Proof.Check.MathOpen
import Refine.Aggregate.Proof.Table.MathPoints
import Refine.Aggregate.Proof.Words
import Refine.Aggregate.Statement.Game

namespace Refine.Aggregate
open Aeneas Aeneas.Std Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify

theorem step_some {α β : Type} {x : OptionT Result α} {a : α} (h : x = Result.ok (some a)) (k : α → OptionT Result β) :
    (x >>= k) = k a := by
  subst h
  exact bind_tc_ok _ _
theorem step_none {α β : Type} {x : OptionT Result α} (h : x = Result.ok none) (k : α → OptionT Result β) :
    (x >>= k) = Result.ok none := by
  subst h
  exact bind_tc_ok _ _
theorem map_some {α β : Type} {x : OptionT Result α} {a : α} (h : x = Result.ok (some a)) (f : α → β) :
    (f <$> x) = Result.ok (some (f a)) := by
  rw [← bind_pure_comp, step_some h]; rfl
theorem map_none {α β : Type} {x : OptionT Result α} (h : x = Result.ok none) (f : α → β) :
    (f <$> x) = Result.ok none := by
  rw [← bind_pure_comp, step_none h]

theorem kept_cases {α ε : Type} {m : Result (core.result.Result α ε)} {p : Prop} {R : α → Prop}
    (h : m ⦃ r => Exactly r p R ⦄) :
    (p ∧ ∃ x, kept m = Result.ok (some x) ∧ R x) ∨ (¬ p ∧ kept m = Result.ok none) := by
  obtain ⟨r, rfl, hr⟩ := WP.spec_imp_exists h
  cases r with
  | Ok x => exact .inl ⟨hr.1, x, bind_ok _ _, hr.2⟩
  | Err e => exact .inr ⟨hr, bind_ok _ _⟩

theorem yields_items : ∀ (n : ℕ) (l : List (U32 × api.message.Message)), Hands itself (items _) n l (l.take n)
  | 0, _ => .stop _
  | _ + 1, [] => .ended (p' := []) rfl
  | n + 1, (_, _) :: l => .item (p' := l) rfl rfl (yields_items n l)

theorem rising_length {l : List ℕ} {n : ℕ} (h : l.Pairwise (· < ·)) (hn : ∀ x ∈ l, x < n) : l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup (h.imp ne_of_lt), ← Finset.card_range n]
  exact Finset.card_le_card fun x hx => Finset.mem_range.2 (hn x (List.mem_toFinset.1 hx))

def textOf (l : List (U32 × Said)) : List (ℕ × Bytes) := l.map fun p => (p.1.val, p.2.text)

theorem made_all (hm : Made) : ∀ l : List (U32 × Said),
    (∃ ms, (l.mapM fun p => (p.1, ·) <$> kept p.2.make) = (Result.ok (some ms) : OptionT Result _) ∧
      (∀ x ∈ ms, MessageOk x.2) ∧ ms.map (fun x => (x.1.val, msgOf x.2)) = textOf l) ∨
    ((l.mapM fun p => (p.1, ·) <$> kept p.2.make) = (Result.ok none : OptionT Result _) ∧
      ¬ ∀ p ∈ textOf l, p.2.length ≤ 207)
  | [] => .inl ⟨[], by rw [List.mapM_nil]; rfl, by simp, rfl⟩
  | p :: l => by
    rw [List.mapM_cons]
    rcases kept_cases (hm p.2) with ⟨_, m, e, ok, txt⟩ | ⟨n, e⟩
    · rw [step_some (map_some e _)]
      rcases made_all hm l with ⟨ms, e', f, t⟩ | ⟨e', n⟩
      · exact .inl ⟨(p.1, m) :: ms, step_some e' _, List.forall_mem_cons.2 ⟨ok, f⟩, by
          rw [List.map_cons, t, txt]; rfl⟩
      · exact .inr ⟨step_none e' _, fun h => n fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    · exact .inr ⟨step_none (map_none e _) _, fun h => n (h _ List.mem_cons_self)⟩

def PairListFits (l : List (ℕ × Bytes)) : Prop :=
  (∀ p ∈ l, p.2.length ≤ 207) ∧ l ≠ [] ∧ (l.map Prod.fst).Pairwise (· < ·) ∧ ∀ p ∈ l, p.1 < 16320

theorem pairList_cases (hm : Made) (hf : Filled) (l : List (U32 × Said)) :
    (∃ s, pairListFrom l = Result.ok (some s) ∧ PairListOk s ∧ pairsOf s = textOf l) ∨
    (pairListFrom l = Result.ok none ∧ ¬ PairListFits (textOf l)) := by
  rcases made_all hm l with ⟨ms, e, f, t⟩ | ⟨e, n⟩
  · rw [pairListFrom, step_some e]
    have key := hf _ _ itself (items _) ms _ (yields_items 16321 ms) fun x hx => f x (List.mem_of_mem_take hx)
    simp only [List.map_take, t] at key
    rcases kept_cases key with ⟨⟨_, up, lt⟩, s, e', ok, h⟩ | ⟨n, e'⟩
    · have len := rising_length (n := 16320) up fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.map_take ▸ hx)
        exact lt p hp
      rw [List.length_take, List.length_map] at len
      exact .inl ⟨s, e', ok, h.trans (List.take_of_length_le (by omega))⟩
    · refine .inr ⟨e', fun h => n ⟨?_, h.2.2.1.sublist (List.take_sublist ..), fun p hp => h.2.2.2 p (List.mem_of_mem_take hp)⟩⟩
      simpa using h.2.1
  · exact .inr ⟨step_none e _, fun h => n h.1⟩

theorem pairLists_cases (hm : Made) (hf : Filled) : ∀ ls : List (List (U32 × Said)),
    (∃ ss, List.mapM_with_length pairListFrom ls = (Result.ok (some ss) : OptionT Result _) ∧ (∀ s ∈ ss.1, PairListOk s) ∧
      ss.1.map pairsOf = ls.map textOf) ∨
    (List.mapM_with_length pairListFrom ls = (Result.ok none : OptionT Result _) ∧ ¬ ∀ l ∈ ls, PairListFits (textOf l))
  | [] => .inl ⟨⟨[], rfl⟩, rfl, by simp, rfl⟩
  | l :: ls => by
    rw [List.mapM_with_length]
    rcases pairLists_cases hm hf ls with ⟨⟨ss, len⟩, e, ok, txt⟩ | ⟨e, n⟩
    · rw [step_some e]
      rcases pairList_cases hm hf l with ⟨s, e', ok', txt'⟩ | ⟨e', n⟩
      · refine .inl ⟨⟨s :: ss, by simp [len]⟩, step_some e' _, ?_, ?_⟩
        · exact List.forall_mem_cons.2 ⟨ok', ok⟩
        · rw [List.map_cons, List.map_cons, txt', ← txt]
      · exact .inr ⟨step_none e' _, fun h => n (h _ List.mem_cons_self)⟩
    · exact .inr ⟨step_none e _, fun h => n fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

end Refine.Aggregate
