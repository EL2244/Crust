import Aeneas
import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Proof.Reader.RefPure
open Aggregate.Reader

namespace Refine.Aggregate.Rounds
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter

def Kept (t t' : Tx) (r : List Word) : Prop :=
  t'.link = t.link ∧ t'.block = t.block ∧ t'.taken = t.taken ∧ t'.rest = r

def Moves {A : Type} (t : Tx) (o : Option (A × Tx)) (p : Option (A × List Word)) : Prop :=
  match o, p with
  | some x, some y => x.1 = y.1 ∧ Kept t x.2 y.2
  | none, none => True
  | _, _ => False

variable (g : Cell Srt → Val) (tree : Compile.Tree)

def leafOf (x : ℕ × List Word) : ℕ × Dig := (x.1, dig (g (.leaf tree (leaf x.1) (cut x.2))))
def nodeOf (h : ℕ) (x : ℕ × Dig × Dig) : ℕ × Dig :=
  (x.1, dig (g (.node ⟨tree, Fin.ofNat _ h, leaf x.1⟩ x.2.1 x.2.2)))

theorem on_loop {A B : Type} (f : A → Act B) (v : A → B)
    (hf : ∀ a t, ∃ t', (f a).on g t = some (v a, t') ∧ Kept t t' t.rest) :
    ∀ (l : List A) (acc : List B) (t : Tx), ∃ t', (List.mapM.loop f l acc).on g t =
      some (acc.reverse ++ l.map v, t') ∧ Kept t t' t.rest
  | [], acc, t => ⟨t, by simp [List.mapM.loop], rfl, rfl, rfl, rfl⟩
  | a :: l, acc, t => by
    obtain ⟨s, h1, k1⟩ := hf a t
    obtain ⟨t', h2, k2⟩ := on_loop f v hf l (v a :: acc) s
    refine ⟨t', ?_, k2.1.trans k1.1, k2.2.1.trans k1.2.1, k2.2.2.1.trans k1.2.2.1, k2.2.2.2.trans k1.2.2.2⟩
    rw [List.mapM.loop, Act.on_bind, h1, Option.bind_some, h2]
    simp

theorem on_leaves (rows : List (ℕ × List Word)) (t : Tx) :
    ∃ t', (rows.mapM (hashLeaf tree)).on g t = some (rows.map (leafOf g tree), t') ∧ Kept t t' t.rest :=
  on_loop g _ (leafOf g tree) (fun _ _ => by refine ⟨_, rfl, ?_⟩; exact ⟨rfl, rfl, rfl, rfl⟩) rows [] t

theorem on_nodes (h : ℕ) (l : List (ℕ × Dig × Dig)) (t : Tx) :
    ∃ t', (l.mapM (hashNode tree h)).on g t = some (l.map (nodeOf g tree h), t') ∧ Kept t t' t.rest :=
  on_loop g _ (nodeOf g tree h) (fun _ _ => by refine ⟨_, rfl, ?_⟩; exact ⟨rfl, rfl, rfl, rfl⟩) l [] t

def sib (a : ℕ × Dig) (r : List Word) : ℕ × Dig × Dig :=
  let s : Dig := fun i => r.getD i 0
  (a.1 / 2, if a.1 % 2 = 0 then (a.2, s) else (s, a.2))

def pairs : List (ℕ × Dig) → List Word → Option (List (ℕ × Dig × Dig) × List Word)
  | [], r => some ([], r)
  | [a], r => if 4 ≤ r.length then some ([sib a r], r.drop 4) else none
  | a :: b :: l, r =>
    if a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then (pairs l r).map fun x => ((a.1 / 2, a.2, b.2) :: x.1, x.2)
    else if 4 ≤ r.length then (pairs (b :: l) (r.drop 4)).map fun x => (sib a r :: x.1, x.2) else none

theorem on_hint (n : ℕ) (t : Tx) : (hint n).on g t =
    if n ≤ t.rest.length then some (t.rest.take n, { t with rest := t.rest.drop n }) else none := rfl

theorem on_beside (a : ℕ × Dig) (t : Tx) : (beside a).on g t =
    if 4 ≤ t.rest.length then some (sib a t.rest, { t with rest := t.rest.drop 4 }) else none := by
  have e : (fun i : Fin 4 => (t.rest.take 4).getD i 0) = fun i : Fin 4 => t.rest.getD i 0 := funext fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos i.2]
  rw [beside, Act.on_bind, on_hint]
  split
  · simp only [Option.bind_some, Act.on_pure, e, sib]
  · rfl

theorem on_paired : ∀ (l : List (ℕ × Dig)) (t : Tx),
    (paired l).on g t = (pairs l t.rest).map fun x => (x.1, { t with rest := x.2 })
  | [], _ => rfl
  | [a], t => by
    rw [paired, Act.on_bind, on_beside, pairs]
    split <;> rfl
  | a :: b :: l, t => by
    rw [paired, pairs]
    split
    · rw [Act.on_bind, on_paired l t]
      cases pairs l t.rest <;> rfl
    · rw [Act.on_bind, on_beside]
      split
      · rw [Option.bind_some, Act.on_bind, on_paired (b :: l)]
        cases pairs (b :: l) (t.rest.drop 4) <;> rfl
      · rfl

def Both (l : List (ℕ × Dig)) (i : ℕ) (hi : i < l.length) : Prop :=
  l[i].1 % 2 = 0 ∧ ∃ h : i + 1 < l.length, l[i + 1].1 = l[i].1 + 1

theorem pairs_both (l : List (ℕ × Dig)) (r : List Word) (i : ℕ) (hi : i + 1 < l.length) (h0 : l[i].1 % 2 = 0)
    (h1 : l[i + 1].1 = l[i].1 + 1) : pairs (l.drop i) r =
      (pairs (l.drop (i + 2)) r).map fun x => ((l[i].1 / 2, l[i].2, l[i + 1].2) :: x.1, x.2) := by
  rw [List.drop_eq_getElem_cons (by omega : i < l.length), List.drop_eq_getElem_cons hi, pairs, if_pos ⟨h0, h1⟩]

theorem pairs_one (l : List (ℕ × Dig)) (r : List Word) (i : ℕ) (hi : i < l.length) (h : ¬ Both l i hi) :
    pairs (l.drop i) r = if 4 ≤ r.length then
      (pairs (l.drop (i + 1)) (r.drop 4)).map fun x => (sib l[i] r :: x.1, x.2) else none := by
  by_cases c : i + 1 < l.length
  · rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons c, pairs, if_neg fun e => h ⟨e.1, c, e.2⟩]
  · rw [List.drop_eq_getElem_cons hi, List.drop_of_length_le (by omega : l.length ≤ i + 1), pairs, pairs]
    rfl

theorem pairs_end (l : List (ℕ × Dig)) (r : List Word) (i : ℕ) (hi : l.length ≤ i) :
    pairs (l.drop i) r = some ([], r) := by rw [List.drop_of_length_le hi, pairs]

theorem pairs_le : ∀ (l : List (ℕ × Dig)) (r : List Word) {x}, pairs l r = some x →
    x.1.length ≤ l.length ∧ x.2 <:+ r
  | [], r, x, h => by cases h; exact ⟨le_rfl, List.suffix_rfl⟩
  | [a], r, x, h => by
    rw [pairs] at h
    split at h
    · cases h; exact ⟨le_rfl, List.drop_suffix _ _⟩
    · cases h
  | a :: b :: l, r, x, h => by
    rw [pairs] at h
    split at h
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      have := pairs_le l r hy
      exact ⟨by simp only [List.length_cons]; omega, this.2⟩
    · split at h
      · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
        have := pairs_le (b :: l) _ hy
        exact ⟨by simp only [List.length_cons] at this ⊢; omega, this.2.trans (List.drop_suffix _ _)⟩
      · cases h

def up : ℕ → ℕ → List (ℕ × Dig) → List Word → Option (List (ℕ × Dig) × List Word)
  | _, 0, known, r => some (known, r)
  | h, n + 1, known, r => (pairs known r).bind fun x => up (h + 1) n (x.1.map (nodeOf g tree h)) x.2

theorem up_suffix : ∀ (n h : ℕ) (known : List (ℕ × Dig)) (r : List Word) {x}, up g tree h n known r = some x →
    x.2 <:+ r
  | 0, _, _, _, _, e => by cases e; exact List.suffix_rfl
  | n + 1, h, known, r, x, e => by
    obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    exact (up_suffix n _ _ _ h2).trans (pairs_le _ _ h1).2

theorem Moves.of_kept {A : Type} {t s : Tx} {r : List Word} {o : Option (A × Tx)} {p : Option (A × List Word)}
    (k : Kept t s r) (h : Moves s o p) : Moves t o p := by
  cases o <;> cases p <;> simp only [Moves] at h ⊢
  exact ⟨h.1, h.2.1.trans k.1, h.2.2.1.trans k.2.1, h.2.2.2.1.trans k.2.2.1, h.2.2.2.2⟩

theorem on_up : ∀ (n h : ℕ) (known : List (ℕ × Dig)) (t : Tx), Moves t
    (((List.range' h n).foldlM (fun known h => do (← paired known).mapM (hashNode tree h)) known).on g t)
    (up g tree h n known t.rest)
  | 0, _, _, _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | n + 1, h, known, t => by
    rw [List.range'_succ, List.foldlM_cons, Act.on_bind, Act.on_bind, on_paired, up]
    cases pairs known t.rest with
    | none => trivial
    | some x =>
      obtain ⟨s, h1, k1⟩ := on_nodes g tree h x.1 { t with rest := x.2 }
      simp only [Option.map_some, Option.bind_some, h1]
      have := on_up n (h + 1) (x.1.map (nodeOf g tree h)) s
      rw [k1.2.2.2] at this
      exact Moves.of_kept (r := x.2) k1 this

noncomputable def climbed (depth : ℕ) (rows : List (ℕ × List Word)) (root : Dig) (r : List Word) : Option (List Word) :=
  (up g tree 1 depth (rows.map (leafOf g tree)) r).bind fun x => if x.1.map Prod.snd = [root] then some x.2 else none

theorem on_climb (depth : ℕ) (rows : List (ℕ × List Word)) (root : Dig) (t : Tx) :
    Moves t ((climb tree depth rows root).on g t) ((climbed g tree depth rows root t.rest).map fun r => ((), r)) := by
  obtain ⟨s, h1, k1⟩ := on_leaves g tree rows t
  have h2 := on_up g tree depth 1 (rows.map (leafOf g tree)) s
  rw [k1.2.2.2] at h2
  replace h2 := Moves.of_kept k1 h2
  rw [climb, Act.on_bind, h1, Option.bind_some, Act.on_bind, climbed]
  revert h2
  generalize Act.on _ g s = o
  generalize up g tree 1 depth _ t.rest = p
  intro h2
  cases o <;> cases p <;> simp only [Moves] at h2
  · trivial
  · simp only [Option.bind_some, on_need, h2.1]
    split
    · exact ⟨rfl, h2.2⟩
    · trivial

theorem climb_kept {depth : ℕ} {rows : List (ℕ × List Word)} {root : Dig} {t t' : Tx} {u : Unit}
    (h : (climb tree depth rows root).on g t = some (u, t')) : Kept t t' t'.rest ∧ t'.rest <:+ t.rest := by
  have m := on_climb g tree depth rows root t
  rw [h] at m
  cases e : climbed g tree depth rows root t.rest with
  | none => rw [e] at m; exact m.elim
  | some r =>
    rw [e] at m
    obtain ⟨-, k⟩ := m
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    have hr : x.2 = r := by split at h2 <;> simp_all
    exact ⟨⟨k.1, k.2.1, k.2.2.1, rfl⟩, by rw [show t'.rest = r from k.2.2.2, ← hr]; exact up_suffix g tree _ _ _ _ h1⟩

end Refine.Aggregate.Rounds
