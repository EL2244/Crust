import Rime.Counted.Proof.Library.Absorb.Base
noncomputable section
set_option linter.unusedVariables false
namespace Cost.Circuit
open Shared.Games Shared.GamesRime Common Cost.Val

namespace Need
variable {d e D E x y x' y' : Need} {n m w w' : ℕ}
theorem none_le (d : Need) : none.Le d := by cases d <;> trivial
theorem Le.none_eq : ∀ {d : Need}, d.Le none → d = none | none, _ => rfl | all, h | part .., h => h.elim
theorem Le.fst : ∀ {d D : Need}, d.Le D → d.fst.Le D.fst
  | none, _, _ => none_le _ | _, all, _ => le_all _ | part .., part .., h => h.2.1
  | all, none, h | all, part .., h | part .., none, h => h.elim
theorem Le.snd : ∀ {d D : Need}, d.Le D → d.snd.Le D.snd
  | none, _, _ => none_le _ | _, all, _ => le_all _ | part .., part .., h => h.2.2
  | all, none, h | all, part .., h | part .., none, h => h.elim
theorem cut_le : ∀ (d : Need) (w : ℕ), d.cut w ≤ w | none, _ => Nat.zero_le _ | all, _ => le_rfl | part .., _ => min_le_right ..
theorem Le.cut : ∀ {d D : Need}, d.Le D → w ≤ w' → d.cut w ≤ D.cut w'
  | none, _, _, _ => Nat.zero_le _ | d, all, _, e => (cut_le d w).trans e | part .., part .., h, e => min_le_min h.1 e
  | all, none, h, _ | all, part .., h, _ | part .., none, h, _ => h.elim
end Need

namespace Ab
variable {A a b a' b' : Ab} {t x y : Shape} {v : Val} {w w' s s' n : ℕ} {d D : Need}
theorem Has.width : ∀ {A : Ab} {t : Shape}, A.Has t → t.width ≤ A.wid
  | kn _, _, h => h ▸ le_rfl | tb .., _, ⟨_, h, _⟩ => h ▸ le_rfl | reg _, _, ⟨_, _, h, e⟩ | span .., _, ⟨_, _, h, e⟩ => e ▸ h
  | node .., .node .., _ | node .., .known (.pair ..), _ => Nat.zero_le _
  | node .., .known (.num _), h | node .., .cell .., h | node .., .table .., h => h.1.elim
  | cell .., .known (.num _), h => h.2 | cell .., .table .., h => h.elim
  | cell .., .known (.pair ..), h | cell .., .node .., h | cell .., .cell .., h => h.1
theorem Has.lit : ∀ {A : Ab} {t : Shape}, A.Has t → t.value = some v → v.nat.size ≤ A.lit
  | kn _, _, h, e => by subst h; cases e; rfl | tb .., _, ⟨_, h, _⟩, e => by subst h; cases e; rfl
  | reg _, _, ⟨_, _, _, h⟩, e | span .., _, ⟨_, _, _, h⟩, e => by subst h; cases e
  | node .., .known (.pair ..), _, e | cell .., .known (.pair ..), _, e => by cases e; exact Nat.zero_le _
  | node .., .node .., _, e | cell .., .node .., _, e | cell .., .cell .., _, e => nomatch e
  | node .., .known (.num _), h, _ | node .., .cell .., h, _ | node .., .table .., h, _ => h.1.elim
  | cell .., .known (.num _), h, e => by cases e; exact h.1 | cell .., .table .., h, _ => h.elim
theorem Has.text : ∀ {A : Ab} {t : Shape}, A.Has t → t.text ≤ A.txt
  | kn _, _, h => h ▸ le_rfl | tb .., _, ⟨_, h, h'⟩ => h ▸ Nat.add_le_add_left h'.text _
  | reg _, _, ⟨_, _, h, e⟩ | span .., _, ⟨_, _, h, e⟩ => e ▸ Nat.add_le_add_left (Nat.div_le_div_right h) 3
  | node .., .node .., h | node .., .known (.pair ..), h => Nat.succ_le_succ (add_le_add h.2.1.text h.2.2.text)
  | node .., .known (.num _), h | node .., .cell .., h | node .., .table .., h => h.1.elim
  | cell .., .known (.num _), h => le_max_of_le_left (Nat.succ_le_succ h.1) | cell .., .table .., h => h.elim
  | cell .., .known (.pair ..), h | cell .., .node .., h =>
    le_max_of_le_right ((Nat.succ_le_succ (add_le_add h.2.1.text h.2.2.text)).trans (Nat.le_add_right ..))
  | cell .., .cell .., h => le_max_of_le_right (add_le_add (Nat.succ_le_succ (add_le_add h.2.1.text h.2.2.text)) (Nat.div_le_div_right h.1))
theorem reads_none (t : Shape) : t.reads .none = 0 := by cases t <;> rfl
theorem reads_known (d : Need) : (Shape.known v).reads d = 0 := by cases d <;> rfl
theorem Has.reads : ∀ {A : Ab} {t : Shape} {d D : Need}, A.Has t → d.Le D → t.reads d ≤ A.rd D
  | A, t, d, D, h, e => by
    by_cases c : d = .none
    · rw [c, reads_none]; exact Nat.zero_le _
    have c' : D ≠ .none := fun q => c (q ▸ e).none_eq
    match A, t, h with
    | _, .known _, _ => rw [reads_known]; exact Nat.zero_le _
    | _, .table .., _ => cases d <;> exact Nat.zero_le _
    | reg _, .cell .., ⟨_, _, h, q⟩ | span .., .cell .., ⟨_, _, h, q⟩ =>
      cases q; have := e.cut (Nat.succ_le_succ h)
      cases d <;> cases D <;> simp only [Shape.reads, rd, reads_known, ne_eq, not_true_eq_false, Nat.succ_eq_add_one] at * <;> omega
    | node a b, .node x y, h =>
      have := Has.reads (A := a) h.2.1 e.fst; have := Has.reads (A := b) h.2.2 e.snd
      cases d <;> cases D <;> simp only [Shape.reads, rd, Shape.left, Shape.right, ne_eq, not_true_eq_false] at * <;> omega
    | cell _ _ a b, .node x y, h =>
      have := Has.reads (A := a) h.2.1 e.fst; have := Has.reads (A := b) h.2.2 e.snd
      cases d <;> cases D <;> simp only [Shape.reads, rd, Shape.left, Shape.right, ne_eq, not_true_eq_false] at * <;> omega
    | cell _ _ a b, .cell _ x y, h =>
      have := Has.reads (A := a) h.2.1 e.fst; have := Has.reads (A := b) h.2.2 e.snd; have := e.cut (Nat.succ_le_succ h.1)
      cases d <;> cases D <;> simp only [Shape.reads, rd, Shape.left, Shape.right, Shape.width, ne_eq, not_true_eq_false, Nat.succ_eq_add_one] at * <;> omega
    | kn _, .node .., h | kn _, .cell .., h => exact nomatch h
    | tb .., .node .., ⟨_, h, _⟩ | tb .., .cell .., ⟨_, h, _⟩ | reg _, .node .., ⟨_, _, _, h⟩
    | span .., .node .., ⟨_, _, _, h⟩ => exact nomatch h
    | node .., .cell .., h => exact h.1.elim
theorem Has.whole (h : A.Has t) : t.whole ≤ A.rd .all + A.txt := add_le_add (h.reads trivial) h.text
theorem Has.known_size (h : A.Has t) (e : t.value = some v) : v.size ≤ A.txt := by
  refine le_trans ?_ h.text
  cases t <;> cases e
  exacts [le_rfl, Nat.le_add_right ..]
theorem nat_bits (h : w' ≤ w) : (nat w s).Has (Shape.bits w') := by
  cases w'; exacts [⟨Nat.zero_le _, Nat.zero_le _⟩, ⟨h, rfl, rfl⟩]
theorem node_parts (h : (node a b).Has t) : a.Has t.left ∧ b.Has t.right ∧ ∀ w x y, t ≠ .cell w x y :=
  ⟨h.2.1, h.2.2, fun _ _ _ e => by subst e; exact h.1⟩

end Ab
end Cost.Circuit
