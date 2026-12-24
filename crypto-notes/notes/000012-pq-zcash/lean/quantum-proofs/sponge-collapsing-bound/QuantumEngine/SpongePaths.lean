import QuantumEngine.RecordGram
/-! Paths. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine.IdealPermModel

open Classical
variable {X I Dg : Type} [Fintype X] [DecidableEq X]
/-- Inner part, cut, start, and the most blocks of an input. -/
structure Spg (X I Dg : Type) where
  inn : X → I
  cut : X → Dg
  v0 : X
  ℓ : ℕ
theorem thin_set {J : Type} (f : X → J) {p : ℝ} (p0 : 0 ≤ p) (h : ∀ d, ((univ.filter fun y => f y = d).card : ℝ) ≤ p * Fintype.card X)
    (A : Finset J) {m : ℝ} (a : A.card ≤ m) : ((univ.filter fun y => f y ∈ A).card : ℝ) ≤ m * p * Fintype.card X := by
  refine le_trans (Nat.cast_le.2 ((card_le_card (t := A.biUnion fun d => univ.filter fun y => f y = d) fun y hy =>
    mem_biUnion.2 ⟨_, (mem_filter.1 hy).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum, mul_assoc]
  exact (sum_le_card_nsmul _ _ _ fun d _ => h d).trans (by
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right a (by positivity))
namespace Spg
variable (S : Spg X I Dg)
/-- Lists of edges, newest first: the end, and chains of D from v0. -/
def en : List (X × X) → X
  | [] => S.v0
  | e :: _ => e.2
def Ch (D : Rc X) : List (X × X) → Prop
  | [] => True
  | e :: l => e ∈ D ∧ S.inn e.1 = S.inn (S.en l) ∧ Ch D l
def Path (D : Rc X) (l : List (X × X)) : Prop := S.Ch D l ∧ l ≠ [] ∧ l.length ≤ S.ℓ
def Bad (D : Rc X) : Prop := ∃ l l', l ≠ l' ∧ (S.Path D l ∧ S.Path D l' ∧ S.cut (S.en l) = S.cut (S.en l') ∨
  (S.Ch D l ∧ l.length < S.ℓ) ∧ (S.Ch D l' ∧ l'.length < S.ℓ) ∧ S.inn (S.en l) = S.inn (S.en l'))
/-- The type of D for the digests d. -/
def Ty {k : ℕ} (d : Fin k → Dg) (D : Rc X) : Set (List (X × X)) := {l | S.Path D l ∧ ∃ i, S.cut (S.en l) = d i}
structure Flat (p pc : ℝ) : Prop where
  p0 : 0 ≤ p
  c0 : 0 ≤ pc
  cut : ∀ d, ((univ.filter fun y => S.cut y = d).card : ℝ) ≤ p * Fintype.card X
  inn : ∀ d, ((univ.filter fun y => S.inn y = d).card : ℝ) ≤ pc * Fintype.card X
variable {S} {C D : Rc X} {e e' : X × X} {k j : ℕ} {d : Fin k → Dg} {p pc : ℝ}
theorem Ch.mono (s : C ⊆ D) : ∀ {l}, S.Ch C l → S.Ch D l
  | [], _ => trivial
  | _ :: _, h => ⟨s h.1, h.2.1, h.2.2.mono s⟩
theorem Bad.mono (s : C ⊆ D) : S.Bad C → S.Bad D := fun ⟨l, l', n, h⟩ => ⟨l, l', n, h.imp
  (fun h => ⟨⟨h.1.1.mono s, h.1.2⟩, ⟨h.2.1.1.mono s, h.2.1.2⟩, h.2.2⟩) fun h => ⟨⟨h.1.1.mono s, h.1.2⟩, ⟨h.2.1.1.mono s, h.2.1.2⟩, h.2.2⟩⟩
theorem Ty_mono (s : C ⊆ D) : S.Ty d C ⊆ S.Ty d D := fun _ h => ⟨⟨h.1.1.mono s, h.1.2⟩, h.2⟩
theorem first_use : ∀ {l}, S.Ch (insert e C) l → ¬ S.Ch C l → ∃ q, S.Ch C q ∧ q.length < l.length ∧ S.inn e.1 = S.inn (S.en q)
  | [], _, n => absurd trivial n
  | a :: l, h, n => by
    by_cases c : S.Ch C l
    · exact ⟨l, c, by simp, (mem_insert.1 h.1).resolve_right (fun b => n ⟨b, h.2.1, c⟩) ▸ h.2.1⟩
    · obtain ⟨q, x, y, z⟩ := first_use h.2.2 c
      exact ⟨q, x, by simp; omega, z⟩
theorem last_use : ∀ {l}, S.Ch (insert e C) l → ¬ S.Ch C l → (∃ q, l = e :: q) ∨ 1 < l.length ∧ ∃ f ∈ C, S.inn f.1 = S.inn e.2
  | [], _, n => absurd trivial n
  | a :: l, h, n => (mem_insert.1 h.1).imp (fun b => ⟨l, by rw [b]⟩) fun b => by
    obtain ⟨q, rfl⟩ | ⟨x, y⟩ := last_use h.2.2 fun c => n ⟨b, h.2.1, c⟩
    exacts [⟨by simp, a, b, h.2.1⟩, ⟨by simp; omega, y⟩]
variable (f : S.Flat p pc) (hj : C.card < j)
include f hj
/-- Inverse blocks: off a thin set of rows no chain is new. -/
theorem inv_thin (y : X) {q : X → Prop} [DecidablePred q] (h : ∀ x, q x → ∃ l, l.length ≤ S.ℓ ∧ S.Ch (insert (x, y) C) l ∧ ¬ S.Ch C l) :
    ((univ.filter q).card : ℝ) ≤ (if S.ℓ ≤ 1 then 1 else j) * pc * Fintype.card X := by
  refine le_trans (Nat.cast_le.2 (card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩)) (thin_set S.inn f.c0 f.inn
    (insert (S.inn S.v0) (if S.ℓ ≤ 1 then ∅ else C.image fun a => S.inn a.2)) (by
      split_ifs
      · simp
      · exact_mod_cast (card_insert_le _ _).trans (Nat.succ_le_of_lt (card_image_le.trans_lt hj))))
  obtain ⟨l, a, b, c⟩ := h x (mem_filter.1 hx).2
  obtain ⟨_ | ⟨g, q⟩, u, v, w⟩ := first_use b c
  · exact mem_insert.2 (Or.inl w)
  · rw [if_neg (by simp at v; omega)]; exact mem_insert_of_mem (mem_image.2 ⟨g, u.1, w.symm⟩)
theorem bad_inv (n : ¬ S.Bad C) (y : X) :
    ((univ.filter fun x => S.Bad (insert (x, y) C)).card : ℝ) ≤ (if S.ℓ ≤ 1 then 1 else j) * pc * Fintype.card X :=
  inv_thin f hj y fun x ⟨l, l', a, h⟩ => by
    by_contra c; push Not at c
    exact n ⟨l, l', a, h.imp (fun h => ⟨⟨c _ h.1.2.2 h.1.1, h.1.2⟩, ⟨c _ h.2.1.2.2 h.2.1.1, h.2.1.2⟩, h.2.2⟩)
      fun h => ⟨⟨c _ h.1.2.le h.1.1, h.1.2⟩, ⟨c _ h.2.1.2.le h.2.1.1, h.2.1.2⟩, h.2.2⟩⟩
theorem ty_inv (y : X) :
    ((univ.filter fun x => S.Ty d (insert (x, y) C) ≠ S.Ty d C).card : ℝ) ≤ (if S.ℓ ≤ 1 then 1 else j) * pc * Fintype.card X :=
  inv_thin f hj y fun x n => by
    by_contra c; push Not at c
    exact n ((Ty_mono (subset_insert _ _)).antisymm' fun l a => ⟨⟨c _ a.1.2.2 a.1.1, a.1.2⟩, a.2⟩)
omit hj in
theorem fwd_thin {q : X → Prop} [DecidablePred q] (A : Finset Dg) (B : Finset I) {m : ℝ} (a : A.card ≤ m) (b : B.card ≤ j)
    (h : ∀ y, q y → S.cut y ∉ A → 1 < S.ℓ ∧ S.inn y ∈ B) :
    ((univ.filter q).card : ℝ) ≤ (m * p + (if S.ℓ ≤ 1 then 0 else j) * pc) * Fintype.card X := by
  rw [add_mul]
  refine le_trans ?_ (add_le_add (thin_set S.cut f.p0 f.cut A a) (thin_set S.inn f.c0 f.inn (if S.ℓ ≤ 1 then ∅ else B) (by
    split_ifs; exacts [by simp, Nat.cast_le.2 b])))
  exact_mod_cast (card_le_card fun y hy => by
    by_cases c : S.cut y ∈ A
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, c⟩)
    · have := h y (mem_filter.1 hy).2 c
      exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, by rw [if_neg (by omega)]; exact this.2⟩)).trans (card_union_le _ _)
theorem ty_fwd (x : X) : ((univ.filter fun y => S.Ty d (insert (x, y) C) ≠ S.Ty d C).card : ℝ)
    ≤ (k * p + (if S.ℓ ≤ 1 then 0 else j) * pc) * Fintype.card X :=
  fwd_thin f (univ.image d) (C.image fun a => S.inn a.1) (by exact_mod_cast card_image_le.trans (by simp))
    (card_image_le.trans hj.le) fun y n c => by
      by_contra z
      refine n ((Ty_mono (subset_insert _ _)).antisymm' fun l a => ⟨⟨by_contra fun b => ?_, a.1.2⟩, a.2⟩)
      obtain ⟨q, rfl⟩ | ⟨u, v⟩ := last_use a.1.1 b
      exacts [c (mem_image.2 (a.2.imp fun i h => ⟨mem_univ _, h.symm⟩)), z ⟨u.trans_le a.1.2.2, mem_image.2 v⟩]
theorem bad_fwd (n : ¬ S.Bad C) (x : X) : ((univ.filter fun y => S.Bad (insert (x, y) C)).card : ℝ)
    ≤ ((j - 1) * p + (if S.ℓ ≤ 1 then 0 else j) * pc) * Fintype.card X := by
  let B := insert (S.inn S.v0) (C.image fun a => if ∃ l, S.Ch C (a :: l) then S.inn a.2 else S.inn a.1)
  have en : ∀ l, S.Ch C l → S.inn (S.en l) ∈ B := by
    rintro (_ | ⟨a, l⟩) h
    exacts [mem_insert_self _ _, mem_insert_of_mem (mem_image.2 ⟨a, h.1, if_pos ⟨l, h⟩⟩)]
  have st : ∀ a ∈ C, S.inn a.1 ∈ B := fun a h => by
    by_cases c : ∃ l, S.Ch C (a :: l)
    exacts [c.choose_spec.2.1 ▸ en _ c.choose_spec.2.2, mem_insert_of_mem (mem_image.2 ⟨a, h, if_neg c⟩)]
  refine fwd_thin f (C.image fun a => S.cut a.2) B (le_sub_iff_add_le.2 (by exact_mod_cast card_image_le.trans_lt hj))
    ((card_insert_le _ _).trans (Nat.succ_le_of_lt (card_image_le.trans_lt hj))) fun y b c => by_contra fun z => ?_
  have nw : ∀ l, l.length ≤ S.ℓ → S.Ch (insert (x, y) C) l → S.Ch C l ∨ ∃ q, l = (x, y) :: q ∧ S.Ch C q := fun l u v =>
    or_iff_not_imp_left.2 fun w => by
      obtain ⟨q, rfl⟩ | ⟨s, a, t, r⟩ := last_use v w
      · refine ⟨q, rfl, by_contra fun w' => ?_⟩
        obtain ⟨q', rfl⟩ | ⟨s, a, t, r⟩ := last_use v.2.2 w'
        · obtain ⟨g, g1, -, g2⟩ := first_use v w
          exact z ⟨by simp at u; omega, (v.2.1.symm.trans g2 : S.inn y = _) ▸ en _ g1⟩
        · exact z ⟨by simp at u; omega, r ▸ st a t⟩
      · exact absurd ⟨s.trans_le u, r ▸ st a t⟩ z
  have old : ∀ l, S.Ch C l → l ≠ [] → S.cut (S.en l) ≠ S.cut y := by
    rintro (_ | ⟨a, l⟩) h m e
    exacts [m rfl, c (mem_image.2 ⟨a, h.1, e⟩)]
  obtain ⟨l, l', ne, h⟩ := b
  have ch : (l.length ≤ S.ℓ ∧ S.Ch (insert (x, y) C) l) ∧ l'.length ≤ S.ℓ ∧ S.Ch (insert (x, y) C) l' :=
    h.elim (fun h => ⟨⟨h.1.2.2, h.1.1⟩, h.2.1.2.2, h.2.1.1⟩) fun h => ⟨⟨h.1.2.le, h.1.1⟩, h.2.1.2.le, h.2.1.1⟩
  obtain a | ⟨q, rfl, a⟩ := nw l ch.1.1 ch.1.2 <;> obtain a' | ⟨q', rfl, a'⟩ := nw l' ch.2.1 ch.2.2
  · exact n ⟨l, l', ne, h.imp (fun h => ⟨⟨a, h.1.2⟩, ⟨a', h.2.1.2⟩, h.2.2⟩) fun h => ⟨⟨a, h.1.2⟩, ⟨a', h.2.1.2⟩, h.2.2⟩⟩
  · exact h.elim (fun h => old _ a h.1.2.1 h.2.2) fun h => z ⟨by have := h.2.1.2; simp at this; omega,
      (h.2.2 : _ = S.inn y) ▸ en _ a⟩
  · exact h.elim (fun h => old _ a' h.2.1.2.1 h.2.2.symm) fun h => z ⟨by have := h.1.2; simp at this; omega,
      (h.2.2 : S.inn y = _) ▸ en _ a'⟩
  · exact n ⟨q, q', fun e => ne (by rw [e]), Or.inr ⟨⟨a, ch.1.1⟩, ⟨a', ch.2.1⟩, ch.1.2.2.1.symm.trans ch.2.2.2.1⟩⟩
end Spg

end QueryEngine.IdealPermModel
