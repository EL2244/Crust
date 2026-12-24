import LazySampling
/-!
Lemma 14 and the classical half of Lemma 15, for reading rules in which calls with different
tweaks may share a child tweak, as the transcripts of several shapes share one description chain.
-/
open Finset Classical
set_option linter.unusedSectionVars false
namespace WideProof
open LeafProofGame (Ent Col run lazy_bound)

variable {Tw Cell Dg Ext : Type*} [Fintype Tw] [Fintype Cell] [Fintype Dg] [Fintype Ext]

/-- A rule gives a cell of a call at most one child tweak. Different cells of one call have
different child tweaks, and a child has a lower rank than its parent. -/
structure Rule (Tw Cell : Type*) where
  child : Tw → Cell → Option Tw
  rank : Tw → ℕ
  rank_lt : ∀ t c u, child t c = some u → rank u < rank t
  cell_unique : ∀ t c c' u, child t c = some u → child t c' = some u → c = c'

variable (R : Rule Tw Cell)

/-- Cell `c` of the input `z` points to the entry `e`. -/
def Points (z : Tw × (Cell → Dg)) (c : Cell) (e : Ent Tw Cell Dg Ext) : Prop :=
  R.child z.1 c = some e.1.1 ∧ z.2 c = e.2.1

/-- The reading of `z`: the entries of `D` that pointers reach from it. -/
inductive Reads (D : Finset (Ent Tw Cell Dg Ext)) (z : Tw × (Cell → Dg)) :
    Ent Tw Cell Dg Ext → Prop
  | base {e c} : e ∈ D → Points R z c e → Reads D z e
  | step {e' e c} : Reads D z e' → e ∈ D → Points R e'.1 c e → Reads D z e

variable (Bad : (Tw × (Cell → Dg)) → (Ent Tw Cell Dg Ext → Prop) → Dg × Ext → Prop)

/-- The set P: a collision, or an entry whose answer is bad for its reading. -/
def P (D : Finset (Ent Tw Cell Dg Ext)) : Prop :=
  Col D ∨ ∃ e ∈ D, Bad e.1 (Reads R D e.1) e.2

theorem Reads.mem {D : Finset (Ent Tw Cell Dg Ext)} {z e} (h : Reads R D z e) : e ∈ D := by
  cases h <;> assumption

theorem Reads.mono {D D' : Finset (Ent Tw Cell Dg Ext)} (hs : D ⊆ D') {z e} (h : Reads R D z e) :
    Reads R D' z e := by
  induction h with
  | base h c => exact .base (hs h) c
  | step _ h c ih => exact .step ih (hs h) c

/-- The one digest that an old entry forbids to a new call with tweak `t`. -/
noncomputable def forbidden (t : Tw) (e : Ent Tw Cell Dg Ext) : Dg :=
  if h : ∃ c, R.child e.1.1 c = some t then e.1.2 h.choose else e.2.1

theorem reads_insert (D : Finset (Ent Tw Cell Dg Ext)) (n : Ent Tw Cell Dg Ext)
    (hy : n.2.1 ∉ D.image (forbidden R n.1.1)) (e0) (h0 : e0 ∈ insert n D) :
    Reads R (insert n D) e0.1 = Reads R D e0.1 := by
  have no : ∀ u ∈ insert n D, ∀ c, ¬ Points R u.1 c n := by
    rintro u hu c ⟨p, v⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact absurd (R.rank_lt _ _ _ p) (lt_irrefl _)
    · refine hy (mem_image.mpr ⟨u, hu, ?_⟩)
      have ex : ∃ c, R.child u.1.1 c = some n.1.1 := ⟨c, p⟩
      rw [forbidden, dif_pos ex, R.cell_unique _ _ _ _ ex.choose_spec p, v]
  funext e
  refine propext ⟨fun h => ?_, fun h => h.mono R (subset_insert _ _)⟩
  induction h with
  | base m c =>
    rcases mem_insert.mp m with rfl | m
    exacts [absurd c (no _ h0 _), .base m c]
  | step r m c ih =>
    rcases mem_insert.mp m with rfl | m
    exacts [absurd c (no _ (r.mem R) _), .step ih m c]

theorem forbidden_card (D : Finset (Ent Tw Cell Dg Ext)) (t : Tw) :
    #{y : Dg × Ext | y.1 ∈ D.image (forbidden R t)} ≤ #D * Fintype.card Ext := by
  have : ({y | y.1 ∈ D.image (forbidden R t)} : Finset (Dg × Ext))
      = D.image (forbidden R t) ×ˢ univ := by ext y; simp
  rw [this, card_product, card_univ]
  exact Nat.mul_le_mul_right _ card_image_le

/-- Lemma 14, first part: the answers that move `D` into P. -/
theorem into_P (nb : ℕ) (hB : ∀ z t, #{y | Bad z t y} ≤ nb) (D : Finset (Ent Tw Cell Dg Ext)) (x)
    (hD : ¬ P R Bad D) :
    #{y | P R Bad (insert (x, y) D)} ≤ nb + #D * Fintype.card Ext := by
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (add_le_add (hB x (Reads R D x)) (forbidden_card R D x.1)))
  intro y hy
  simp only [mem_filter, mem_univ, true_and, mem_union] at hy ⊢
  by_cases hf : y.1 ∈ D.image (forbidden R x.1)
  · exact Or.inr hf
  left
  have nc : ∀ u ∈ D, u.1.1 = x.1 → u.2.1 ≠ y.1 := fun u hu t v => by
    refine hf (mem_image.mpr ⟨u, hu, ?_⟩)
    have : ¬ ∃ c, R.child u.1.1 c = some x.1 := by
      rintro ⟨c, p⟩
      have := R.rank_lt _ _ _ p
      rw [t] at this
      exact lt_irrefl _ this
    rw [forbidden, dif_neg this, v]
  rcases hy with ⟨e, he, e', he', ne, t, v⟩ | ⟨e, he, hb⟩
  · rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp he' with rfl | he'
    · exact absurd rfl ne
    · exact absurd v.symm (nc _ he' t.symm)
    · exact absurd v (nc _ he t)
    · exact absurd (Or.inl ⟨e, he, e', he', ne, t, v⟩) hD
  · rw [reads_insert R D (x, y) hf e he] at hb
    rcases mem_insert.mp he with rfl | he
    · exact hb
    · exact absurd (Or.inr ⟨e, he, hb⟩) hD

/-- Lemma 14, second part: the answers that move `D` out of P. -/
theorem out_of_P (D : Finset (Ent Tw Cell Dg Ext)) (x) (hD : P R Bad D) :
    #{y | ¬ P R Bad (insert (x, y) D)} ≤ #D * Fintype.card Ext := by
  refine le_trans (card_le_card ?_) (forbidden_card R D x.1)
  intro y hy
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  by_contra hf
  apply hy
  rcases hD with ⟨e, he, e', he', r⟩ | ⟨e, he, hb⟩
  · exact Or.inl ⟨e, mem_insert_of_mem he, e', mem_insert_of_mem he', r⟩
  · refine Or.inr ⟨e, mem_insert_of_mem he, ?_⟩
    rwa [reads_insert R D (x, y) hf e (mem_insert_of_mem he)]

/-- Lemma 15, classical half: over a uniform oracle, `Q` adaptive queries end in P with
probability at most `Q ε + Q ^ 2 / (2 |Dg|)`. -/
theorem database_bound [Nonempty Dg] [Nonempty Ext] (ε : ℝ)
    (hB : ∀ z t, (#{y | Bad z t y} : ℝ) ≤ ε * Fintype.card (Dg × Ext))
    (nx : List (Ent Tw Cell Dg Ext) → Tw × (Cell → Dg)) (Q : ℕ) :
    (#{H : Tw × (Cell → Dg) → Dg × Ext | P R Bad (run nx H Q).toFinset} : ℝ)
        / Fintype.card (Tw × (Cell → Dg) → Dg × Ext)
      ≤ Q * ε + Q ^ 2 / (2 * Fintype.card Dg) := by
  have hD : (0 : ℝ) < Fintype.card Dg := by exact_mod_cast Fintype.card_pos
  have hE : (0 : ℝ) < Fintype.card Ext := by exact_mod_cast Fintype.card_pos
  have hH : (0 : ℝ) < Fintype.card (Tw × (Cell → Dg) → Dg × Ext) := by
    exact_mod_cast Fintype.card_pos
  set nb := ⌊ε * Fintype.card (Dg × Ext)⌋₊
  have hnb : (nb : ℝ) ≤ ε * Fintype.card (Dg × Ext) :=
    Nat.floor_le (le_trans (by positivity) (hB (nx []) (fun _ => True)))
  have h := lazy_bound (P R Bad) (by simp [P, Col]) (fun i => nb + i * Fintype.card Ext)
    (fun i D x hi hR _ => by
      have := (into_P R Bad nb (fun z t => Nat.le_floor (hB z t)) D x hR).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
      convert this) nx Q
  have hs : ∀ n : ℕ, (∑ i ∈ range n, ((nb : ℝ) + i * Fintype.card Ext))
      ≤ n * nb + n ^ 2 / 2 * Fintype.card Ext := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; push_cast; nlinarith
  have h' : (#{H : Tw × (Cell → Dg) → Dg × Ext | P R Bad (run nx H Q).toFinset} : ℝ)
      * (Fintype.card Dg * Fintype.card Ext) ≤ Fintype.card (Tw × (Cell → Dg) → Dg × Ext)
        * ∑ i ∈ range Q, ((nb : ℝ) + i * Fintype.card Ext) := by
    rw [Fintype.card_prod] at h
    have := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at this
    convert this
  rw [Fintype.card_prod, Nat.cast_mul] at hnb
  rw [div_le_iff₀ hH]
  refine le_of_mul_le_mul_right (h'.trans ?_) (mul_pos hD hE)
  rw [mul_right_comm, mul_comm]
  refine mul_le_mul_of_nonneg_right ((hs Q).trans ?_) hH.le
  have := mul_le_mul_of_nonneg_left hnb (Nat.cast_nonneg (α := ℝ) Q)
  have e : ((Q : ℝ) * ε + Q ^ 2 / (2 * Fintype.card Dg)) * (Fintype.card Dg * Fintype.card Ext)
      = Q * (ε * (Fintype.card Dg * Fintype.card Ext)) + Q ^ 2 / 2 * Fintype.card Ext := by
    field_simp
  rw [e]; linarith

/-- Outside P, no call of the verifier has a bad answer, and a cell that points to one of the
verifier's calls points to no other entry. -/
theorem outside_P {D V : Finset (Ent Tw Cell Dg Ext)} (hs : V ⊆ D) (hD : ¬ P R Bad D) :
    (∀ e ∈ V, ¬ Bad e.1 (Reads R D e.1) e.2) ∧
      ∀ z c, ∀ e ∈ V, ∀ e' ∈ D, Points R z c e → Points R z c e' → e' = e := by
  refine ⟨fun e he h => hD (Or.inr ⟨e, hs he, h⟩), ?_⟩
  rintro z c e he e' he' ⟨p, v⟩ ⟨p', v'⟩
  by_contra ne
  refine hD (Or.inl ⟨e', he', e, hs he, ne, ?_, by rw [← v, ← v']⟩)
  rw [p] at p'
  exact (Option.some.inj p').symm

/-- The pointers in the cells `cs`, followed one after another from `z` through entries of `D`, lead to `e`. The
last cell comes first in the list. -/
inductive Along (D : Finset (Ent Tw Cell Dg Ext)) (z : Tw × (Cell → Dg)) :
    List Cell → Ent Tw Cell Dg Ext → Prop
  | base {e c} : e ∈ D → Points R z c e → Along D z [c] e
  | step {e' e c cs} : Along D z cs e' → e ∈ D → Points R e'.1 c e → Along D z (c :: cs) e

/-- The reading holds exactly the entries at the ends of paths. -/
theorem reads_iff {D : Finset (Ent Tw Cell Dg Ext)} {z e} : Reads R D z e ↔ ∃ cs, Along R D z cs e := by
  refine ⟨fun h => ?_, fun h => h.elim fun _ h => ?_⟩
  · induction h with
    | base m c => exact ⟨_, .base m c⟩
    | step _ m c ih => exact ⟨_, .step ih.choose_spec m c⟩
  · clear ‹∃ _, _›
    induction h with
    | base m c => exact .base m c
    | step _ m c ih => exact .step ih m c

/-- Outside P, a path that the verifier's calls follow from an input leads in the database to the verifier's own call,
and to no other entry. -/
theorem path_calls {D V : Finset (Ent Tw Cell Dg Ext)} (hs : V ⊆ D) (hD : ¬ P R Bad D) {z cs e}
    (h : Along R V z cs e) : Along R D z cs e ∧ ∀ e', Along R D z cs e' → e' = e := by
  induction h with
  | base m c =>
    refine ⟨.base (hs m) c, fun e' h' => ?_⟩
    cases h' with
    | base m' c' => exact (outside_P R Bad hs hD).2 _ _ _ m _ m' c c'
    | step r => cases r
  | step r m c ih =>
    refine ⟨.step ih.1 (hs m) c, fun e' h' => ?_⟩
    cases h' with
    | base => cases r
    | step r' m' c' => exact (outside_P R Bad hs hD).2 _ _ _ m _ m' c (ih.2 _ r' ▸ c')

/-- A rule with a shared child: cell 0 of tweaks 2 and 3, the first calls of two shapes, names tweak 1, the
start of the description chain, and cell 0 of tweak 1 names tweak 0. -/
def twoShapes : Rule (Fin 4) (Fin 2) where
  child t c := if c = 0 then ![none, some 0, some 1, some 1] t else none
  rank t := t
  rank_lt := by decide
  cell_unique := by decide

/-- the answer true is bad for a call whose reading reaches tweak 0 -/
def deep (_ : Fin 4 × (Fin 2 → Bool)) (t : Ent (Fin 4) (Fin 2) Bool Unit → Prop) (y : Bool × Unit) : Prop :=
  y.1 = true ∧ ∃ e, t e ∧ e.1.1 = 0
def call (t : Fin 4) (c y : Bool) : Ent (Fin 4) (Fin 2) Bool Unit := ((t, fun _ => c), (y, ()))

/-- The three ways into P all occur. From two calls outside P, an answer at tweak 0 that hits the digest in a cell
makes an old answer bad, two pointers up. A second call with the tweak and digest of an old one is a collision.
A new call can get an answer that is bad for what it reads. -/
theorem P_proper : ¬ P twoShapes deep {call 2 true true, call 1 false true} ∧
    P twoShapes deep {call 0 false false, call 2 true true, call 1 false true} ∧
    ¬ P twoShapes deep {call 0 false false, call 1 false false} ∧
    P twoShapes deep {call 0 true false, call 0 false false, call 1 false false} ∧
    P twoShapes deep {call 3 false true, call 0 false false, call 1 false false} := by
  refine ⟨?_, .inr ⟨call 2 true true, by simp, rfl, call 0 false false,
      .step (e' := call 1 false true) (c := 0) (.base (c := 0) (by simp) ⟨rfl, rfl⟩) (by simp) ⟨rfl, rfl⟩, rfl⟩, ?_,
    .inl ⟨call 0 true false, by simp, call 0 false false, by simp, by decide, rfl, rfl⟩,
    .inr ⟨call 3 false true, by simp, rfl, call 0 false false,
      .step (e' := call 1 false false) (c := 0) (.base (c := 0) (by simp) ⟨rfl, rfl⟩) (by simp) ⟨rfl, rfl⟩, rfl⟩⟩
  · rintro (⟨e, he, e', he', ne, t, -⟩ | ⟨e, -, -, e', r, t⟩)
    · simp only [mem_insert, mem_singleton] at he he'
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> first | exact ne rfl | exact absurd t (by decide)
    · have := r.mem
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> exact absurd t (by decide)
  · rintro (⟨e, he, e', he', ne, t, -⟩ | ⟨e, he, y, -⟩)
    · simp only [mem_insert, mem_singleton] at he he'
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> first | exact ne rfl | exact absurd t (by decide)
    · simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> exact absurd y (by decide)

/-- A tree node with two leaves: cells 0 and 1 of tweak 2 name tweaks 0 and 1. -/
def twoLeaves : Rule (Fin 4) (Fin 2) where
  child t c := if t = 2 then some ⟨c, by omega⟩ else none
  rank t := t
  rank_lt := by decide
  cell_unique := by decide

/-- A verifier that opens one leaf of a tree. The prover's log holds both leaves and lies outside P, and the verifier's
calls follow the path to leaf 0. The root reads leaf 1 in the log and not among the verifier's calls, so the two readings
differ. With a second entry under the digest of leaf 0, a collision, the path leads to two entries. -/
theorem one_leaf_opened :
    let D := {call 2 true true, call 0 false true, call 1 false true}
    let V := {call 2 true true, call 0 false true}
    let z := (call 2 true true).1
    V ⊆ D ∧ ¬ P twoLeaves (fun _ _ _ => False) D ∧ Along twoLeaves V z [0] (call 0 false true) ∧
      Reads twoLeaves D z (call 1 false true) ∧ ¬ Reads twoLeaves V z (call 1 false true) ∧
      Along twoLeaves (insert (call 0 true true) D) z [0] (call 0 true true) := by
  refine ⟨by decide, ?_, .base (by simp) ⟨rfl, rfl⟩, .base (c := 1) (by simp) ⟨rfl, rfl⟩,
    fun r => absurd r.mem (by decide), .base (by simp) ⟨rfl, rfl⟩⟩
  rintro (⟨e, he, e', he', ne, t, -⟩ | ⟨e, -, h⟩)
  · simp only [mem_insert, mem_singleton] at he he'
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
      first | exact ne rfl | exact absurd t (by decide)
  · exact h

/-- The bound at the page's sizes: digests of 256 bits and a round error of 2^-128. -/
theorem bound_128 [Nonempty Dg] [Nonempty Ext] (hN : Fintype.card Dg = 2 ^ 256)
    (hB : ∀ z t, (#{y | Bad z t y} : ℝ) ≤ 1 / 2 ^ 128 * Fintype.card (Dg × Ext))
    (nx : List (Ent Tw Cell Dg Ext) → Tw × (Cell → Dg)) (Q : ℕ) :
    (#{H : Tw × (Cell → Dg) → Dg × Ext | P R Bad (run nx H Q).toFinset} : ℝ)
        / Fintype.card (Tw × (Cell → Dg) → Dg × Ext) ≤ Q / 2 ^ 128 + Q ^ 2 / 2 ^ 257 := by
  refine (database_bound R Bad _ hB nx Q).trans (le_of_eq ?_)
  rw [hN, pow_succ 2 256]; push_cast; ring

#print axioms into_P
#print axioms out_of_P
#print axioms database_bound
#print axioms outside_P
#print axioms path_calls
#print axioms one_leaf_opened
#print axioms P_proper
end WideProof
