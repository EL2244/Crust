import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Counting and linear-algebra barriers. -/
open Finset Module
namespace Barrier

section queryfree
variable {Ω α β : Type*} [DecidableEq α]

/-- D^H is a canonical digest whose insertion U makes no oracle query (U does not depend on H),
for sets up to size n. Only adding a new singleton to a nonempty set is used. -/
def QueryFree (n : ℕ) (D : Ω → Finset α → β) (U : β → β → β) : Prop :=
  ∀ H S x, S.Nonempty → S.card < n → x ∉ S → D H (insert x S) = U (D H S) (D H {x})

/-- Singleton digests determine all nonempty subset digests up to size n. -/
theorem determined {n : ℕ} {D : Ω → Finset α → β} {U : β → β → β} (h : QueryFree n D U) (H H' : Ω)
    (S : Finset α) (hS : S.Nonempty) (hn : S.card ≤ n) (hs : ∀ x ∈ S, D H {x} = D H' {x}) :
    D H S = D H' S := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => exact hs a (mem_singleton_self a)
  | cons a s ha hne ih =>
    rw [card_cons] at hn
    rw [cons_eq_insert, h H s a hne (by omega) ha, h H' s a hne (by omega) ha,
      hs a (mem_cons_self _ _), ih (by omega) fun x hx => hs x (mem_cons_of_mem hx)]

omit [DecidableEq α] in
/-- pigeonhole -/
theorem pigeon [Fintype β] (d : Finset α → β) (Q : Finset α) (n : ℕ)
    (h : Fintype.card β < Q.card.choose n) :
    ∃ S S', S ⊆ Q ∧ S' ⊆ Q ∧ S.card = n ∧ S'.card = n ∧ S ≠ S' ∧ d S = d S' := by
  obtain ⟨S, hS, S', hS', hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := powersetCard n Q) (t := (univ : Finset β)) (by simpa using h) (f := d)
    (fun _ _ => by simp)
  rw [mem_powersetCard] at hS hS'
  exact ⟨S, S', hS.1, hS'.1, hS.2, hS'.2, hne, he⟩

omit [DecidableEq α] in
/-- If the digest of an n-set depends on the oracle only through per-element values, and
|digests| < C(|Q|, n), then by pigeonhole (unlimited computation) some function of the value table
on Q gives two n-sets with the same digest, for every oracle. -/
theorem table_attack [Fintype β] {γ : Type*} (D : Ω → Finset α → β) (val : Ω → α → γ) (n : ℕ)
    (h : ∀ H H' S, S.card = n → (∀ x ∈ S, val H x = val H' x) → D H S = D H' S)
    (Q : Finset α) (hc : Fintype.card β < Q.card.choose n) :
    ∃ A : (Q → γ) → Finset α × Finset α, ∀ H,
      let o := A (fun x => val H x.1)
      o.1.card = n ∧ o.2.card = n ∧ o.1 ≠ o.2 ∧ D H o.1 = D H o.2 := by
  have : ∀ tbl : Q → γ, ∃ o : Finset α × Finset α, ∀ H, (fun x : Q => val H x.1) = tbl →
      o.1.card = n ∧ o.2.card = n ∧ o.1 ≠ o.2 ∧ D H o.1 = D H o.2 := by
    intro tbl
    by_cases hex : ∃ H, (fun x : Q => val H x.1) = tbl
    · obtain ⟨H0, h0⟩ := hex
      obtain ⟨S, S', a1, a2, a3, a4, a5, a6⟩ := pigeon (D H0) Q n hc
      refine ⟨(S, S'), fun H hH => ⟨a3, a4, a5, ?_⟩⟩
      have e : ∀ x ∈ Q, val H x = val H0 x := fun x hx => congrFun (hH.trans h0.symm) ⟨x, hx⟩
      rw [h H H0 S a3 fun x hx => e x (a1 hx), h H H0 S' a4 fun x hx => e x (a2 hx), a6]
    · exact ⟨(∅, ∅), fun H hH => absurd ⟨H, hH⟩ hex⟩
  choose A hA using this
  exact ⟨A, fun H => hA _ H rfl⟩

/-- Minimum size of a query-free digest against unlimited computation: if |digests| < C(|Q|, n),
then by pigeonhole some function of the singleton digests on Q gives two n-sets with the same
digest, for every oracle. The time to compute that function is not bounded. -/
theorem queryfree_attack [Fintype β] {n : ℕ} {D : Ω → Finset α → β} {U : β → β → β}
    (h : QueryFree n D U) (Q : Finset α) (hn : 0 < n) (hc : Fintype.card β < Q.card.choose n) :
    ∃ A : (Q → β) → Finset α × Finset α, ∀ H,
      let o := A (fun x => D H {x.1})
      o.1.card = n ∧ o.2.card = n ∧ o.1 ≠ o.2 ∧ D H o.1 = D H o.2 :=
  table_attack D (fun H x => D H {x}) n
    (fun H H' S c e => determined h H H' S (card_pos.mp (by omega)) c.le e) Q hc
end queryfree

section LinearBarrier
variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M] [FiniteDimensional F M]

/-- fewer functionals than the dimension have a common nonzero kernel vector -/
theorem kernel (Φ : Finset (M →ₗ[F] F)) (h : Φ.card < finrank F M) :
    ∃ Z : M, Z ≠ 0 ∧ ∀ φ ∈ Φ, φ Z = 0 := by
  have := LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi fun φ : Φ => φ.1)
    (by simpa using h)
  obtain ⟨Z, hZ, h0⟩ := (Submodule.ne_bot_iff _).mp this
  exact ⟨Z, h0, fun φ hφ => congrFun (LinearMap.mem_ker.mp hZ) ⟨φ, hφ⟩⟩

/-- averaging over a-subsets -/
theorem average {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V] (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) (h1 : ∑ v, p v = 1) (τ : V → Finset X) (t a : ℕ)
    (hτ : ∀ v, (τ v).card ≤ t) (hta : t ≤ a) (ha : a ≤ Fintype.card X) :
    ∃ I : Finset X, I.card = a ∧
      (a.choose t : ℝ) / (Fintype.card X).choose t ≤ ∑ v with τ v ⊆ I, p v := by
  have : ∀ v, ∃ u, τ v ⊆ u ∧ u ⊆ univ ∧ u.card = t := fun v =>
    exists_subsuperset_card_eq (subset_univ _) (hτ v) (by simpa using hta.trans ha)
  choose σ hσ using this
  set n := Fintype.card X
  have hne : (powersetCard a (univ : Finset X)).Nonempty := powersetCard_nonempty.mpr (by simpa)
  have hpos : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos (hta.trans ha)
  have key : ∑ I ∈ powersetCard a (univ : Finset X), ((a.choose t : ℝ) / n.choose t) ≤
      ∑ I ∈ powersetCard a (univ : Finset X), ∑ v with σ v ⊆ I, p v := by
    apply le_of_eq
    simp only [sum_filter]
    rw [sum_comm]
    have : ∀ v, ∑ I ∈ powersetCard a (univ : Finset X), (if σ v ⊆ I then p v else 0) =
        ((n - t).choose (a - t) : ℝ) * p v := by
      intro v
      rw [← sum_filter, sum_const, nsmul_eq_mul,
        card_filter_powersetCard_subset _ _ _ (subset_univ _) (by rw [(hσ v).2.2]; exact hta),
        (hσ v).2.2, card_univ]
    simp only [this]
    rw [← mul_sum, h1, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
    have := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul (n := n) hta)
    push_cast at this
    field_simp
    linarith
  obtain ⟨I, hI, h⟩ := exists_le_of_sum_le hne key
  refine ⟨I, (mem_powersetCard.mp hI).2, h.trans ?_⟩
  refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hp v
  exact mem_filter.mpr ⟨mem_univ _, (hσ v).1.trans (mem_filter.mp hv).2⟩

open Classical in
/-- Linear-algebra barrier with pins. Each position x in X has at most m functionals under it; view v
(probability p v) touches at most t positions and reads only functionals under them;
a m + |pins| < dim M and t <= a <= |X|. Then some M' != M0 agrees with M0 on the pins and on every read
of a view with probability >= C(a,t)/C(|X|,t). -/
theorem view_read_pinned {X V : Type*} [Fintype X] [Fintype V] (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) (h1 : ∑ v, p v = 1) (under : X → Finset (M →ₗ[F] F)) (m : ℕ)
    (hm : ∀ x, (under x).card ≤ m) (τ : V → Finset X) (reads : V → Finset (M →ₗ[F] F))
    (hr : ∀ v, ∀ φ ∈ reads v, ∃ x ∈ τ v, φ ∈ under x) (pins : Finset (M →ₗ[F] F)) (t a : ℕ)
    (hτ : ∀ v, (τ v).card ≤ t) (hta : t ≤ a) (ha : a ≤ Fintype.card X)
    (hK : a * m + pins.card < finrank F M) (M0 : M) :
    ∃ M', M' ≠ M0 ∧ (∀ φ ∈ pins, φ M' = φ M0) ∧ (a.choose t : ℝ) / (Fintype.card X).choose t ≤
      ∑ v with ∀ φ ∈ reads v, φ M' = φ M0, p v := by
  obtain ⟨I, hI, h⟩ := average p hp h1 τ t a hτ hta ha
  obtain ⟨Z, hZ, h0⟩ := kernel (I.biUnion under ∪ pins) (by
    have := card_biUnion_le_card_mul I under m fun x _ => hm x
    have := card_union_le (I.biUnion under) pins
    subst hI
    omega)
  refine ⟨M0 + Z, by simpa using hZ, fun φ hφ => by
    rw [map_add, h0 φ (mem_union_right _ hφ), add_zero], h.trans ?_⟩
  refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hp v
  refine mem_filter.mpr ⟨mem_univ _, fun φ hφ => ?_⟩
  obtain ⟨x, hx, hx'⟩ := hr v φ hφ
  rw [map_add, h0 φ (mem_union_left _ (mem_biUnion.mpr ⟨x, (mem_filter.mp hv).2 hx, hx'⟩)),
    add_zero]
end LinearBarrier

section covers
variable {X : Type*} (child : X → X → Prop) (r : X)
/-- the nodes reachable from the root along paths inside O; child u v says that u is a child of v -/
inductive Interior (O : Set X) : X → Prop
  | root : r ∈ O → Interior O r
  | step {u v} : Interior O v → child u v → u ∈ O → Interior O u
/-- the children of the interior outside O, or the root itself if it is outside O -/
def Boundary (O : Set X) (u : X) : Prop := u ∉ O ∧ (u = r ∨ ∃ v, Interior child r O v ∧ child u v)

open Classical in
/-- Lemma 3(a). Run v has probability p v and calls the names R v, of which at most e are data nodes.
Some set O has at most K data nodes in its interior, and the run misses its boundary with probability at least
C(K,e)/C(N,e). -/
theorem rate_cover [Fintype X] {V : Type*} [Fintype V] (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (h1 : ∑ v, p v = 1)
    (data : X → Prop) (R : V → Finset X) (e K : ℕ) (he : ∀ v, ((R v).filter data).card ≤ e)
    (heK : e ≤ K) (hK : K ≤ Fintype.card X) :
    ∃ O : Set X, (univ.filter fun u => Interior child r O u ∧ data u).card ≤ K ∧
      (K.choose e : ℝ) / (Fintype.card X).choose e ≤ ∑ v with ∀ u ∈ R v, ¬ Boundary child r O u, p v := by
  obtain ⟨I, hI, h⟩ := average p hp h1 (fun v => (R v).filter data) e K he heK hK
  refine ⟨{u | data u → u ∈ I}, hI ▸ card_le_card fun u hu => ?_, h.trans ?_⟩
  · obtain ⟨a, b⟩ := (mem_filter.mp hu).2
    cases a with
    | root h => exact h b
    | step _ _ h => exact h b
  · refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hp v
    exact mem_filter.mpr ⟨mem_univ _, fun u hu hb =>
      hb.1 fun hd => (mem_filter.mp hv).2 (mem_filter.mpr ⟨hu, hd⟩)⟩

/-- the boundary cuts the graph: a path from the root stays in the interior until it meets the boundary -/
theorem interior_or_boundary (O : Set X) :
    (Interior child r O r ∨ Boundary child r O r) ∧
    ∀ u v, Interior child r O v → child u v → Interior child r O u ∨ Boundary child r O u := by
  refine ⟨(em (r ∈ O)).imp .root fun h => ⟨h, .inl rfl⟩, fun u v hv hc => ?_⟩
  exact (em (u ∈ O)).imp (.step hv hc) fun h => ⟨h, .inr ⟨v, hv, hc⟩⟩
end covers

#print axioms determined
#print axioms pigeon
#print axioms table_attack
#print axioms queryfree_attack
#print axioms kernel
#print axioms average
#print axioms view_read_pinned
#print axioms rate_cover
#print axioms interior_or_boundary
end Barrier
