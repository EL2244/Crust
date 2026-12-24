import Graupel.IA.Count.Statement
import Graupel.IA.Count.Proof.Pairs
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-! # Proof of the count of verdicts

Write `f` for the number of corrupt parties, `m` for the most that a session leaves out, and `a` for a number with
`a + f ≤ m`. The listed marks are disjoint pairs, each with a corrupt party. The named and the unreachable parties are
corrupt. So they, the first `a` listed marks and the corrupt parties fit within `m` parties, and each pick leaves out
the first `a` listed marks.

Each session with a verdict gets one chosen verdict: a name or strike when it has one, and its first mark otherwise.
A chosen mark joins the list whenever the list is no longer than `a`.

If fewer than `a` marks ever join the list, then every chosen verdict is left out of each later session, so the
chosen verdicts are disjoint sets that each hold a corrupt party, and there are at most `f` of them.

Otherwise let `P` be the parties of the first `a` listed marks. At most `a` sessions add some of them. Every other
session with a chosen verdict `A` gets a set `B` of at most `f - a` parties that it leaves out: the parties left out
beyond `P` once the first `a` marks are listed, and the named parties before. Each `A` is disjoint from its own `B`
and meets every later `B`, and every `A` meets the corrupt parties outside `P`. The skew pairs lemma bounds these
sessions by `(f - a + 2).choose 2 - 1`. -/
namespace Graupel.IA
open Finset

/-- The skew pairs lemma for sets indexed by a finite set of sessions, with one more pair after them: a set `Bs` of at
most `b` points that every first set meets, and a point outside it. -/
theorem skew_pairs_sessions {V : Type*} [DecidableEq V] (b : ℕ) (O : Finset ℕ) (A B : ℕ → Finset V)
    (Bs : Finset V) (z : V)
    (hA : ∀ s ∈ O, 1 ≤ (A s).card ∧ (A s).card ≤ 2) (hB : ∀ s ∈ O, (B s).card ≤ b)
    (hAB : ∀ s ∈ O, Disjoint (A s) (B s))
    (hcross : ∀ s ∈ O, ∀ t ∈ O, s < t → (A s ∩ B t).Nonempty)
    (hBs : Bs.card ≤ b) (hz : z ∉ Bs) (hlast : ∀ s ∈ O, (A s ∩ Bs).Nonempty) :
    O.card + 1 ≤ (b + 2).choose 2 := by
  let σ := O.orderEmbOfFin rfl
  have hσ : ∀ i, σ i ∈ O := fun i => O.orderEmbOfFin_mem rfl i
  let A' : Fin (O.card + 1) → Finset V := fun i => if h : (i : ℕ) < O.card then A (σ ⟨i, h⟩) else {z}
  let B' : Fin (O.card + 1) → Finset V := fun i => if h : (i : ℕ) < O.card then B (σ ⟨i, h⟩) else Bs
  refine skew_pairs_bound b (O.card + 1) A' B' ?_ ?_ ?_ ?_
  · intro i
    by_cases h : (i : ℕ) < O.card
    · simp only [A', dif_pos h]; exact hA _ (hσ _)
    · simp [A', dif_neg h]
  · intro i
    by_cases h : (i : ℕ) < O.card
    · simp only [B', dif_pos h]; exact hB _ (hσ _)
    · simp only [B', dif_neg h]; exact hBs
  · intro i
    by_cases h : (i : ℕ) < O.card
    · simp only [A', B', dif_pos h]; exact hAB _ (hσ _)
    · simp only [A', B', dif_neg h]; exact Finset.disjoint_singleton_left.2 hz
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    have hi : (i : ℕ) < O.card := by have := j.isLt; omega
    by_cases hj : (j : ℕ) < O.card
    · simp only [A', B', dif_pos hi, dif_pos hj]
      exact hcross _ (hσ _) _ (hσ _) (σ.strictMono (Fin.mk_lt_mk.2 hij'))
    · simp only [A', B', dif_pos hi, dif_neg hj]; exact hlast _ (hσ _)

/-- The parties of a list of marks. -/
def parties {N : ℕ} (l : List (Finset (Fin N))) : Finset (Fin N) := l.foldr (· ∪ ·) ∅

lemma parties_cons {N : ℕ} (E : Finset (Fin N)) (l : List (Finset (Fin N))) :
    parties (E :: l) = E ∪ parties l := rfl

lemma mem_parties {N : ℕ} {l : List (Finset (Fin N))} {x : Fin N} : x ∈ parties l ↔ ∃ E ∈ l, x ∈ E := by
  induction l with
  | nil => simp [parties]
  | cons E l ih => rw [parties_cons, mem_union, ih]; simp

/-- Marks of two parties that each hold a corrupt party add at most one party each beyond the corrupt ones. -/
lemma card_union_parties_le {N : ℕ} (C : Finset (Fin N)) :
    ∀ l : List (Finset (Fin N)), (∀ E ∈ l, E.card = 2 ∧ (E ∩ C).Nonempty) →
      (C ∪ parties l).card ≤ C.card + l.length
  | [], _ => by simp [parties]
  | E :: l, h => by
    have ih := card_union_parties_le C l (fun F hF => h F (List.mem_cons_of_mem _ hF))
    obtain ⟨h2, hC⟩ := h E List.mem_cons_self
    have e1 : C ∪ parties (E :: l) = (E \ (C ∪ parties l)) ∪ (C ∪ parties l) := by
      rw [parties_cons]; ext x; simp only [mem_union, mem_sdiff]; tauto
    have e2 := card_union_le (E \ (C ∪ parties l)) (C ∪ parties l)
    have e3 : (E \ (C ∪ parties l)).card ≤ (E \ C).card :=
      card_le_card (sdiff_subset_sdiff (le_refl E) subset_union_left)
    have e4 := card_sdiff_add_card_inter E C
    have e5 := hC.card_pos
    rw [e1, List.length_cons]
    omega

/-- Disjoint marks of two parties, each with a corrupt party: their parties number twice the marks, and the corrupt
ones among them at least the marks. -/
lemma parties_card {N : ℕ} (C : Finset (Fin N)) :
    ∀ l : List (Finset (Fin N)), l.Pairwise Disjoint → (∀ E ∈ l, E.card = 2 ∧ (E ∩ C).Nonempty) →
      (parties l).card = 2 * l.length ∧ l.length ≤ (C ∩ parties l).card
  | [], _, _ => by simp [parties]
  | E :: l, hp, h => by
    rw [List.pairwise_cons] at hp
    obtain ⟨ih1, ih2⟩ := parties_card C l hp.2 (fun F hF => h F (List.mem_cons_of_mem _ hF))
    obtain ⟨h2, hC⟩ := h E List.mem_cons_self
    have hd : Disjoint E (parties l) := by
      rw [Finset.disjoint_left]
      intro x hxE hxl
      obtain ⟨F, hF, hxF⟩ := mem_parties.1 hxl
      exact Finset.disjoint_left.1 (hp.1 F hF) hxE hxF
    have hd' : Disjoint (C ∩ E) (C ∩ parties l) := Disjoint.mono inter_subset_right inter_subset_right hd
    have e5 := hC.card_pos
    rw [inter_comm] at e5
    rw [parties_cons, card_union_of_disjoint hd, inter_union_distrib_left, card_union_of_disjoint hd',
      List.length_cons]
    constructor <;> omega

lemma two_le_choose (b : ℕ) : b + 1 ≤ (b + 2).choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  omega

lemma mem_struck {N : ℕ} {l : List (Finset (Fin N))} {c : Fin N} :
    c ∈ struck l ↔ ∃ A ∈ l, A.card = 1 ∧ c ∈ A := by
  show c ∈ parties (l.filter fun A => A.card = 1) ↔ _
  rw [mem_parties]
  simp [List.mem_filter, and_assoc]

/-- Offering verdicts one after another appends marks that meet no named party, and keeps the list disjoint. -/
lemma offer_spec {N : ℕ} (X : Finset (Fin N)) : ∀ l L : List (Finset (Fin N)), ∃ D,
    l.foldl (offer X) L = L ++ D ∧ (∀ E ∈ D, E ∈ l ∧ E.card = 2 ∧ Disjoint E X) ∧
      (L.Pairwise Disjoint → (L ++ D).Pairwise Disjoint)
  | [], L => ⟨[], by simp, by simp, by simp⟩
  | M :: l, L => by
    by_cases hc : M.card = 2 ∧ (∀ E ∈ L, Disjoint M E) ∧ Disjoint M X
    · obtain ⟨D, e, h1, h2⟩ := offer_spec X l (L ++ [M])
      refine ⟨M :: D, ?_, ?_, ?_⟩
      · rw [List.foldl_cons, offer, if_pos hc, e, List.append_assoc]; rfl
      · intro E hE
        rcases List.mem_cons.1 hE with rfl | hE
        · exact ⟨List.mem_cons_self, hc.1, hc.2.2⟩
        · exact ⟨List.mem_cons_of_mem _ (h1 E hE).1, (h1 E hE).2⟩
      · intro hp
        have := h2 (List.pairwise_append.2 ⟨hp, List.pairwise_singleton _ _, fun E hE F hF => by
          rw [List.mem_singleton] at hF
          subst hF
          exact (hc.2.1 E hE).symm⟩)
        rw [List.append_assoc] at this
        exact this
    · obtain ⟨D, e, h1, h2⟩ := offer_spec X l L
      exact ⟨D, by rw [List.foldl_cons, offer, if_neg hc, e],
        fun E hE => ⟨List.mem_cons_of_mem _ (h1 E hE).1, (h1 E hE).2⟩, h2⟩

namespace Run
variable {N : ℕ} (r : Run N)

lemma mem_named {s : ℕ} {c : Fin N} : c ∈ r.named s ↔ ∃ t < s, c ∈ struck (r.verdict t) := by
  simp [named]

lemma named_mono {s t : ℕ} (h : s ≤ t) : r.named s ⊆ r.named t := by
  intro c hc
  obtain ⟨u, hu, hc⟩ := r.mem_named.1 hc
  exact r.mem_named.2 ⟨u, by omega, hc⟩

lemma single_sub_named {s t : ℕ} {A : Finset (Fin N)} (h : s < t) (hA : A ∈ r.verdict s) (h1 : A.card = 1) :
    A ⊆ r.named t :=
  fun _ hc => r.mem_named.2 ⟨s, h, mem_struck.2 ⟨A, hA, h1, hc⟩⟩

lemma named_succ (s : ℕ) : r.named (s + 1) = r.named s ∪ struck (r.verdict s) := by
  simp [named, range_add_one, biUnion_insert, union_comm]

lemma Picks.named_out {r : Run N} {m s : ℕ} (h : r.Picks m s) : r.named s ⊆ r.out s :=
  subset_union_left.trans h.named_sub

lemma marks_succ (s : ℕ) : ∃ D, r.marks (s + 1) = r.marks s ++ D ∧
    (∀ E ∈ D, E ∈ r.verdict s ∧ E.card = 2 ∧ Disjoint E (r.named (s + 1))) ∧
    ((r.marks s).Pairwise Disjoint → (r.marks s ++ D).Pairwise Disjoint) := by
  by_cases hh : ∀ E ∈ r.marks s, E ⊆ r.out s
  · obtain ⟨D, e, h⟩ := offer_spec (r.named (s + 1)) (r.verdict s) (r.marks s)
    exact ⟨D, by rw [marks, if_pos hh, e], h⟩
  · exact ⟨[], by rw [marks, if_neg hh, List.append_nil], by simp, by simp⟩

lemma marks_prefix {s t : ℕ} (h : s ≤ t) : r.marks s <+: r.marks t := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ t _ ih =>
    obtain ⟨D, e, -⟩ := r.marks_succ t
    rw [e]
    exact ih.trans (List.prefix_append _ _)

/-- Sessions that add marks to the list while it is shorter than `a` number at most `a`. -/
lemma adding_card (a : ℕ) : ∀ n, ((range n).filter fun s => (r.marks s).length < a ∧
    (r.marks (s + 1)).length ≠ (r.marks s).length).card ≤ a ∧
    ((range n).filter fun s => (r.marks s).length < a ∧
    (r.marks (s + 1)).length ≠ (r.marks s).length).card ≤ (r.marks n).length := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, filter_insert]
    have hl := (r.marks_prefix (Nat.le_succ n)).length_le
    rw [Nat.succ_eq_add_one] at hl
    split_ifs with hp
    · have := card_insert_le n ((range n).filter fun s => (r.marks s).length < a ∧
        (r.marks (s + 1)).length ≠ (r.marks s).length)
      omega
    · omega

variable {m n a : ℕ} {C : Finset (Fin N)}

lemma marks_shape (hS : ∀ s < n, ∀ A ∈ r.verdict s, Sound C (r.out s) A) :
    ∀ s ≤ n, (r.marks s).Pairwise Disjoint ∧ ∀ E ∈ r.marks s, E.card = 2 ∧ (E ∩ C).Nonempty := by
  intro s hs
  induction s with
  | zero => simp [marks]
  | succ s ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨D, e, hD, hp⟩ := r.marks_succ s
    rw [e]
    refine ⟨hp ih1, fun E hE => ?_⟩
    rcases List.mem_append.1 hE with hE | hE
    · exact ih2 E hE
    · exact ⟨(hD E hE).2.1, (hS s (by omega) E (hD E hE).1).2.2.2⟩

lemma named_sub_corrupt (hS : ∀ s < n, ∀ A ∈ r.verdict s, Sound C (r.out s) A) :
    ∀ s ≤ n, r.named s ⊆ C := by
  intro s hs c hc
  obtain ⟨t, ht, hc⟩ := r.mem_named.1 hc
  obtain ⟨A, hA, h1, hc⟩ := mem_struck.1 hc
  obtain ⟨d, hd⟩ := (hS t (by omega) A hA).2.2.2
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 h1
  simp only [mem_inter, mem_singleton] at hd hc
  rw [hc, ← hd.1]
  exact hd.2

/-- Each pick leaves out the first `a` listed marks. -/
lemma held (ha : a + C.card ≤ m) (hP : ∀ s < n, r.Picks m s) (hW : ∀ s < n, r.away s ⊆ C)
    (hS : ∀ s < n, ∀ A ∈ r.verdict s, Sound C (r.out s) A) {s : ℕ} (hs : s < n) :
    ∀ E ∈ (r.marks s).take a, E ⊆ r.out s := by
  have hsh := r.marks_shape hS s hs.le
  apply (hP s hs).holds a
  refine ⟨C ∪ parties ((r.marks s).take a), ?_, ?_, ?_, ?_⟩
  · have h1 := card_union_parties_le C ((r.marks s).take a)
      (fun E hE => hsh.2 E (List.mem_of_mem_take hE))
    have h2 : ((r.marks s).take a).length ≤ a := by simp
    omega
  · exact (union_subset (r.named_sub_corrupt hS s hs.le) (hW s hs)).trans subset_union_left
  · intro E hE x hx
    exact mem_union_right _ (mem_parties.2 ⟨E, hE, hx⟩)
  · intro t ht M hv _
    obtain ⟨x, hx⟩ := (hS t (by omega) M hv).2.2.2
    exact ⟨x, mem_inter.2 ⟨(mem_inter.1 hx).1, mem_union_left _ (mem_inter.1 hx).2⟩⟩

/-- A session with a verdict has a name or strike, or else its first mark joins the list when the session left out
the whole list. -/
lemma exists_chosen {s : ℕ} (hP : r.Picks m s) (hS : ∀ A ∈ r.verdict s, Sound C (r.out s) A)
    (hne : r.verdict s ≠ []) : ∃ A ∈ r.verdict s, A.card = 1 ∨
      (A.card = 2 ∧ ((∀ E ∈ r.marks s, E ⊆ r.out s) → r.marks s ++ [A] <+: r.marks (s + 1))) := by
  by_cases h : ∃ A ∈ r.verdict s, A.card = 1
  · obtain ⟨A, hA, h1⟩ := h
    exact ⟨A, hA, Or.inl h1⟩
  obtain ⟨M, l, hv⟩ := List.exists_cons_of_ne_nil hne
  have hM : M ∈ r.verdict s := by rw [hv]; exact List.mem_cons_self
  have hs := hS M hM
  have h2 : M.card = 2 := by
    have : M.card ≠ 1 := fun h1 => h ⟨M, hM, h1⟩
    have := hs.1
    have := hs.2.1
    omega
  refine ⟨M, hM, Or.inr ⟨h2, fun hh => ?_⟩⟩
  have hn : Disjoint M (r.named (s + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hxn
    rw [r.named_succ, mem_union] at hxn
    rcases hxn with hxn | hxn
    · exact Finset.disjoint_left.1 hs.2.2.1 hx (hP.named_out hxn)
    · obtain ⟨A, hA, h1, -⟩ := mem_struck.1 hxn
      exact h ⟨A, hA, h1⟩
  obtain ⟨D, e, -⟩ := offer_spec (r.named (s + 1)) l (r.marks s ++ [M])
  refine ⟨D, ?_⟩
  rw [marks, if_pos hh, hv, List.foldl_cons, offer,
    if_pos ⟨h2, fun E hE => hs.2.2.1.mono_right (hh E hE), hn⟩, e]

/-- One chosen verdict for each session with a verdict: a name or strike, or a mark that joins the list while the list
is no longer than `a`. -/
lemma chosen (ha : a + C.card ≤ m) (hP : ∀ s < n, r.Picks m s) (hW : ∀ s < n, r.away s ⊆ C)
    (hS : ∀ s < n, ∀ A ∈ r.verdict s, Sound C (r.out s) A) :
    ∃ A : ℕ → Finset (Fin N), ∀ s < n, r.verdict s ≠ [] → A s ∈ r.verdict s ∧ ((A s).card = 1 ∨
      ((A s).card = 2 ∧ ((r.marks s).length ≤ a → r.marks s ++ [A s] <+: r.marks (s + 1)))) := by
  have h : ∀ s, ∃ A : Finset (Fin N), s < n → r.verdict s ≠ [] → A ∈ r.verdict s ∧ (A.card = 1 ∨
      (A.card = 2 ∧ ((r.marks s).length ≤ a → r.marks s ++ [A] <+: r.marks (s + 1)))) := by
    intro s
    by_cases hs : s < n ∧ r.verdict s ≠ []
    · obtain ⟨A, hA, h⟩ := r.exists_chosen (hP s hs.1) (hS s hs.1) hs.2
      refine ⟨A, fun _ _ => ⟨hA, h.imp id fun h => ⟨h.1, fun hl => h.2 ?_⟩⟩⟩
      have hh := r.held ha hP hW hS hs.1
      rwa [List.take_of_length_le hl] at hh
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
  choose A hA using h
  exact ⟨A, hA⟩

/-- The first `a` listed marks meet no named party. -/
lemma held_disjoint_named (ha : a + C.card ≤ m) (hP : ∀ s < n, r.Picks m s) (hW : ∀ s < n, r.away s ⊆ C)
    (hS : ∀ s < n, ∀ A ∈ r.verdict s, Sound C (r.out s) A) :
    ∀ s ≤ n, ∀ E ∈ (r.marks s).take a, Disjoint E (r.named s) := by
  intro s hs
  induction s with
  | zero => simp [marks]
  | succ s ih =>
    have hsn : s < n := by omega
    obtain ⟨D, e, hD, -⟩ := r.marks_succ s
    intro E hE
    rw [e, List.take_append] at hE
    rcases List.mem_append.1 hE with hE | hE
    · rw [r.named_succ]
      refine disjoint_union_right.2 ⟨ih hsn.le E hE, ?_⟩
      rw [Finset.disjoint_left]
      intro x hxE hx
      obtain ⟨A, hA, -, hxA⟩ := mem_struck.1 hx
      exact Finset.disjoint_left.1 (hS s hsn A hA).2.2.1 hxA (r.held ha hP hW hS hsn E hE hxE)
    · exact (hD E (List.mem_of_mem_take hE)).2.2

end Run

namespace Run
variable {N : ℕ} (r : Run N) {m n a : ℕ} {C : Finset (Fin N)}

/-- If fewer than `a` marks ever join the list, every chosen verdict is left out of each later session, so the chosen
verdicts are disjoint sets that each hold a corrupt party. -/
lemma count_short (ha : a + C.card ≤ m) (hP : ∀ s < n, r.Picks m s) (hW : ∀ s < n, r.away s ⊆ C)
    (hS : ∀ s < n, ∀ A ∈ r.verdict s, Sound C (r.out s) A) (hshort : (r.marks n).length < a) :
    ((range n).filter fun s => r.verdict s ≠ []).card ≤ C.card := by
  set V := (range n).filter fun s => r.verdict s ≠ [] with hV
  obtain ⟨A, hA⟩ := r.chosen ha hP hW hS
  have hVmem : ∀ s ∈ V, s < n ∧ r.verdict s ≠ [] := by
    intro s hs
    simpa only [V, mem_filter, mem_range] using hs
  have hsound : ∀ s ∈ V, Sound C (r.out s) (A s) :=
    fun s hs => hS s (hVmem s hs).1 _ (hA s (hVmem s hs).1 (hVmem s hs).2).1
  let D : ℕ → Finset (Fin N) := fun s => A s ∩ C
  have hearly : ∀ t ∈ V, ∀ s, t < s → s < n → A t ⊆ r.out s := by
    intro t ht s hts hsn
    obtain ⟨hv, h1 | ⟨-, hj⟩⟩ := hA t (hVmem t ht).1 (hVmem t ht).2
    · exact (r.single_sub_named hts hv h1).trans (hP s hsn).named_out
    · have hlt : (r.marks t).length ≤ a :=
        ((r.marks_prefix (show t ≤ n by omega)).length_le).trans hshort.le
      have hmem : A t ∈ r.marks s :=
        ((hj hlt).trans (r.marks_prefix (show t + 1 ≤ s by omega))).subset
          (List.mem_append_right _ (List.mem_singleton_self _))
      have hls : (r.marks s).length ≤ a := ((r.marks_prefix hsn.le).length_le).trans hshort.le
      have hh := r.held ha hP hW hS hsn
      rw [List.take_of_length_le hls] at hh
      exact hh _ hmem
  have key : ∀ t ∈ V, ∀ s ∈ V, t < s → Disjoint (D t) (D s) := fun t ht s hs hts =>
    Disjoint.mono inter_subset_left inter_subset_left
      ((hsound s hs).2.2.1.mono_right (hearly t ht s hts (hVmem s hs).1)).symm
  have hdisj : (V : Set ℕ).PairwiseDisjoint D := by
    intro s hs t ht hst
    show Disjoint (D s) (D t)
    rcases lt_or_gt_of_ne hst with h | h
    · exact key s hs t ht h
    · exact (key t ht s hs h).symm
  have hpos : ∀ s ∈ V, 1 ≤ (D s).card := fun s hs => (hsound s hs).2.2.2.card_pos
  calc V.card = ∑ s ∈ V, 1 := by simp
    _ ≤ ∑ s ∈ V, (D s).card := sum_le_sum hpos
    _ = (V.biUnion D).card := (card_biUnion hdisj).symm
    _ ≤ C.card := card_le_card (biUnion_subset.2 fun s _ => inter_subset_right)

/-- Once `a` marks have joined the list, at most `a` sessions added them, and the skew pairs lemma bounds the others. -/
lemma count_long (ha : a + C.card ≤ m) (hmin : a < C.card → m ≤ a + C.card) (hmN : 0 < N → m < N)
    (hP : ∀ s < n, r.Picks m s) (hW : ∀ s < n, r.away s ⊆ C)
    (hS : ∀ s < n, ∀ A ∈ r.verdict s, Sound C (r.out s) A) (hlong : a ≤ (r.marks n).length) :
    ((range n).filter fun s => r.verdict s ≠ []).card ≤ a + (C.card - a + 2).choose 2 - 1 := by
  set P := parties ((r.marks n).take a) with hPdef
  have hshape := r.marks_shape hS n le_rfl
  have hPcard : P.card = 2 * a ∧ a ≤ (C ∩ P).card := by
    have := parties_card C ((r.marks n).take a) (hshape.1.sublist (List.take_sublist _ _))
      (fun E hE => hshape.2 E (List.mem_of_mem_take hE))
    rw [List.length_take, min_eq_left hlong] at this
    exact this
  have htake : ∀ s ≤ n, a ≤ (r.marks s).length → (r.marks s).take a = (r.marks n).take a := by
    intro s hs hl
    obtain ⟨l, hl'⟩ := r.marks_prefix hs
    rw [← hl', List.take_append_of_le_length hl]
  have hPout : ∀ s < n, a ≤ (r.marks s).length → P ⊆ r.out s := by
    intro s hs hl x hx
    obtain ⟨E, hE, hxE⟩ := mem_parties.1 hx
    rw [← htake s hs.le hl] at hE
    exact r.held ha hP hW hS hs E hE hxE
  have hnP : ∀ s ≤ n, Disjoint (r.named s) P := by
    intro s hs
    rw [Finset.disjoint_left]
    intro x hxn hx
    obtain ⟨E, hE, hxE⟩ := mem_parties.1 hx
    exact Finset.disjoint_left.1 (r.held_disjoint_named ha hP hW hS n le_rfl E hE) hxE (r.named_mono hs hxn)
  set V := (range n).filter fun s => r.verdict s ≠ [] with hV
  set O := V.filter fun s => ¬ ((r.marks s).length < a ∧ (r.marks (s + 1)).length ≠ (r.marks s).length)
    with hO
  have hsplit : V.card ≤ a + O.card := by
    have h1 : (V.filter fun s => (r.marks s).length < a ∧
        (r.marks (s + 1)).length ≠ (r.marks s).length).card + O.card = V.card :=
      card_filter_add_card_filter_not _
    have h2 : (V.filter fun s => (r.marks s).length < a ∧
        (r.marks (s + 1)).length ≠ (r.marks s).length).card ≤ a := by
      refine (card_le_card ?_).trans (r.adding_card a n).1
      intro s hs
      simp only [V, mem_filter] at hs ⊢
      exact ⟨hs.1.1, hs.2⟩
    omega
  obtain ⟨A, hA⟩ := r.chosen ha hP hW hS
  have hOmem : ∀ s ∈ O, s < n ∧ A s ∈ r.verdict s ∧
      ((A s).card = 1 ∨ ((A s).card = 2 ∧ a ≤ (r.marks s).length)) := by
    intro s hs
    simp only [O, V, mem_filter, mem_range] at hs
    obtain ⟨⟨hsn, hne⟩, hna⟩ := hs
    obtain ⟨hv, h⟩ := hA s hsn hne
    refine ⟨hsn, hv, h.imp id fun h => ⟨h.1, ?_⟩⟩
    by_contra hl
    rw [not_le] at hl
    have := (h.2 hl.le).length_le
    rw [List.length_append, List.length_singleton] at this
    exact hna ⟨hl, by omega⟩
  have hsound : ∀ s ∈ O, Sound C (r.out s) (A s) := fun s hs => hS s (hOmem s hs).1 _ (hOmem s hs).2.1
  have F2 : ∀ s ∈ O, (A s).card = 1 ∨ a ≤ (r.marks s).length := fun s hs => (hOmem s hs).2.2.imp id And.right
  have F1 : ∀ s ∈ O, Disjoint (A s) P := by
    intro s hs
    obtain ⟨hsn, hv, -⟩ := hOmem s hs
    rcases F2 s hs with h1 | hl
    · exact (hnP n le_rfl).mono_left (r.single_sub_named hsn hv h1)
    · exact (hsound s hs).2.2.1.mono_right (hPout s hsn hl)
  let B : ℕ → Finset (Fin N) := fun s => if a ≤ (r.marks s).length then r.out s \ P else r.named s
  have hBout : ∀ s < n, B s ⊆ r.out s := by
    intro s hs
    by_cases hl : a ≤ (r.marks s).length
    · simp only [B, if_pos hl]; exact sdiff_subset
    · simp only [B, if_neg hl]; exact (hP s hs).named_out
  rcases O.eq_empty_or_nonempty with hOe | ⟨s0, hs0⟩
  · rw [hOe, card_empty] at hsplit
    have := two_le_choose (C.card - a)
    omega
  obtain ⟨c0, hc0⟩ := (hsound s0 hs0).2.2.2
  have hc0P : c0 ∉ P := fun h => Finset.disjoint_left.1 (F1 s0 hs0) (mem_inter.1 hc0).1 h
  have hCP : 0 < (C \ P).card := card_pos.2 ⟨c0, mem_sdiff.2 ⟨(mem_inter.1 hc0).2, hc0P⟩⟩
  have hsplitC := card_sdiff_add_card_inter C P
  have hCPa : a ≤ (C ∩ P).card := hPcard.2
  have hlt : a < C.card := by omega
  have hm := hmin hlt
  have hmN' := hmN c0.pos
  have hCsub := card_le_card (sdiff_subset : C \ P ⊆ C)
  obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card (s := C \ P) (t := univ)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have hBcard : ∀ s ∈ O, (B s).card ≤ C.card - a := by
    intro s hs
    obtain ⟨hsn, -, -⟩ := hOmem s hs
    by_cases hl : a ≤ (r.marks s).length
    · simp only [B, if_pos hl]
      rw [card_sdiff_of_subset (hPout s hsn hl)]
      have := (hP s hsn).card_le
      omega
    · simp only [B, if_neg hl]
      have hsub : r.named s ⊆ C \ P := fun x hx =>
        mem_sdiff.2 ⟨r.named_sub_corrupt hS s hsn.le hx, Finset.disjoint_left.1 (hnP s hsn.le) hx⟩
      have := card_le_card hsub
      omega
  have hcross : ∀ s ∈ O, ∀ t ∈ O, s < t → (A s ∩ B t).Nonempty := by
    intro s hs t ht hst
    obtain ⟨hsn, hv, -⟩ := hOmem s hs
    obtain ⟨htn, -, -⟩ := hOmem t ht
    by_cases h1 : (A s).card = 1
    · have hsub : A s ⊆ r.named t := r.single_sub_named hst hv h1
      obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < (A s).card)
      refine ⟨c, mem_inter.2 ⟨hc, ?_⟩⟩
      by_cases hlt : a ≤ (r.marks t).length
      · simp only [B, if_pos hlt]
        exact mem_sdiff.2 ⟨(hP t htn).named_out (hsub hc), Finset.disjoint_left.1 (F1 s hs) hc⟩
      · simp only [B, if_neg hlt]
        exact hsub hc
    · have hl : a ≤ (r.marks s).length := (F2 s hs).resolve_left h1
      have h2 : (A s).card = 2 := by have := (hsound s hs).1; have := (hsound s hs).2.1; omega
      have hlt : a ≤ (r.marks t).length := hl.trans (r.marks_prefix hst.le).length_le
      obtain ⟨x, hx⟩ := (hP t htn).covers s hst (A s) hv h2
      refine ⟨x, mem_inter.2 ⟨(mem_inter.1 hx).1, ?_⟩⟩
      simp only [B, if_pos hlt]
      exact mem_sdiff.2 ⟨(mem_inter.1 hx).2, Finset.disjoint_left.1 (F1 s hs) (mem_inter.1 hx).1⟩
  have hlast : ∀ s ∈ O, (A s ∩ (C \ P)).Nonempty := by
    intro s hs
    obtain ⟨c, hc⟩ := (hsound s hs).2.2.2
    exact ⟨c, mem_inter.2 ⟨(mem_inter.1 hc).1,
      mem_sdiff.2 ⟨(mem_inter.1 hc).2, Finset.disjoint_left.1 (F1 s hs) (mem_inter.1 hc).1⟩⟩⟩
  have key := skew_pairs_sessions (C.card - a) O A B (C \ P) z
    (fun s hs => ⟨(hsound s hs).1, (hsound s hs).2.1⟩) hBcard
    (fun s hs => (hsound s hs).2.2.1.mono_right (hBout s (hOmem s hs).1)) hcross (by omega) hz hlast
  omega

end Run

/-- The count, for any `a` with `a + f ≤ m` that reaches `m - f` when it is below `f`. -/
theorem count_le {N T n a : ℕ} {C : Finset (Fin N)} (r : Run N) (hT : 1 ≤ T)
    (ha : a + C.card ≤ N - T) (hmin : a < C.card → N - T ≤ a + C.card)
    (hP : ∀ s < n, r.Picks (N - T) s) (hW : ∀ s < n, r.away s ⊆ C)
    (hS : ∀ s < n, ∀ A ∈ r.verdict s, Sound C (r.out s) A) :
    ((range n).filter fun s => r.verdict s ≠ []).card ≤ a + (C.card - a + 2).choose 2 - 1 := by
  by_cases hshort : (r.marks n).length < a
  · have h1 := r.count_short ha hP hW hS hshort
    have := two_le_choose (C.card - a)
    omega
  · exact r.count_long ha hmin (fun h => by omega) hP hW hS (not_lt.1 hshort)

theorem count_bound : Count := by
  intro N T n C r hT hf hP hW hS
  have h1 := min_le_left (N - T - C.card) C.card
  have hmin : min (N - T - C.card) C.card < C.card → N - T ≤ min (N - T - C.card) C.card + C.card := by
    rcases min_cases (N - T - C.card) C.card with h | h <;> omega
  exact count_le r hT (by omega) hmin hP hW hS

end Graupel.IA
