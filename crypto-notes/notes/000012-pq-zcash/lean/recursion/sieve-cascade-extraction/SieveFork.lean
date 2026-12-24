import Mathlib
open Finset Polynomial
namespace SieveCascade

/-- Two runs at one node, as in Lemma 5: p is the likeliest string, and q u ≤ P u is the mass whose first differing node is this one. -/
theorem fork_first {ι : Type*} [Fintype ι] [DecidableEq ι] (P q : ι → ℝ) (hq : ∀ u, 0 ≤ q u)
    (hqP : ∀ u, q u ≤ P u) (p : ι) (hmax : ∀ u, P u ≤ P p) :
    (∑ u ∈ univ.erase p, q u) ^ 2 ≤ ∑ u ∈ univ.erase p, q u * ∑ v ∈ univ.erase u, P v := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hq u)
  have h0 : ∑ u ∈ univ.erase p, q u ≤ ∑ u ∈ univ.erase p, P u := Finset.sum_le_sum fun i _ => hqP i
  have h1 := Finset.add_sum_erase univ P (mem_univ p)
  have h2 := Finset.add_sum_erase univ P (mem_univ u)
  have := hmax u
  linarith

/-- Summing over (fork state, node) pairs with weights w ≥ 0: if mu i ^ 2 ≤ c i on S, then (∑ w mu)^2 ≤ (∑ w) * ∑ w c. -/
theorem fork_sum {κ : Type*} (S : Finset κ) (w mu c : κ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i ∈ S, mu i ^ 2 ≤ c i) :
    (∑ i ∈ S, w i * mu i) ^ 2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * c i := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * mu i)
  have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * mu i) = w i * mu i := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e3 : ∀ i, (Real.sqrt (w i) * mu i) ^ 2 = w i * mu i ^ 2 := fun i => by rw [mul_pow, e2]
  simp only [e1, e2, e3] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ => hw i))
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i)

/-- Sieve count. K = kept log entries (position, value); s = true values. With t true entries and
at most t - k junk entries, the untied positions U and the errors E among them obey k + 2|E| ≤ |U|. -/
theorem sieve_count {J V : Type*} [DecidableEq J] [DecidableEq V] (K : Finset (J × V)) (s : J → V)
    (k : ℕ) (h : (K.filter fun e => e.2 ≠ s e.1).card + k ≤ (K.filter fun e => e.2 = s e.1).card) :
    let U := K.filter fun e => ∀ e' ∈ K, e'.1 = e.1 → e' = e
    k + 2 * (U.filter fun e => e.2 ≠ s e.1).card ≤ U.card := by
  intro U
  set T := K.filter fun e => e.2 = s e.1 with hT
  set N := K.filter fun e => e.2 ≠ s e.1 with hN
  set E := U.filter fun e => e.2 ≠ s e.1 with hE
  set G := U.filter fun e => e.2 = s e.1 with hG
  have hU : G.card + E.card = U.card := Finset.card_filter_add_card_filter_not (s := U) (fun e => e.2 = s e.1)
  have hEN : E ⊆ N := fun e he => by
    simp only [hE, hN, U, mem_filter] at he ⊢; exact ⟨he.1.1, he.2⟩
  have hcov : T ⊆ G ∪ (N \ E).image (fun e => (e.1, s e.1)) := by
    intro e he
    simp only [hT, mem_filter] at he
    by_cases hu : ∀ e' ∈ K, e'.1 = e.1 → e' = e
    · exact mem_union_left _ (by simp only [hG, U, mem_filter]; exact ⟨⟨he.1, hu⟩, he.2⟩)
    · push Not at hu
      obtain ⟨e', h1, h2, h3⟩ := hu
      refine mem_union_right _ (mem_image.2 ⟨e', ?_, ?_⟩)
      · have hj : e'.2 ≠ s e'.1 := fun hh => h3 (Prod.ext h2 (by rw [hh, h2, he.2]))
        refine mem_sdiff.2 ⟨by simp only [hN, mem_filter]; exact ⟨h1, hj⟩, fun hh => ?_⟩
        simp only [hE, U, mem_filter] at hh
        exact h3 (hh.1.2 e he.1 h2.symm).symm
      · exact Prod.ext h2 (by simp [h2, he.2])
  have h1 := (card_le_card hcov).trans (card_union_le _ _)
  have h2 : ((N \ E).image (fun e => (e.1, s e.1))).card ≤ (N \ E).card := card_image_le
  have h3 := card_sdiff_add_card_eq_card hEN
  omega

/-- Unique decoding: two polynomials of degree < k within e and e' errors of one word on U agree
when k + e + e' ≤ |U|. -/
theorem unique_dec {F : Type*} [Field F] [DecidableEq F] (U : Finset F) (y : F → F) (k : ℕ) (f g : F[X])
    (hf : f.degree < k) (hg : g.degree < k)
    (h : k + (U.filter fun x => f.eval x ≠ y x).card + (U.filter fun x => g.eval x ≠ y x).card ≤ U.card) :
    f = g := by
  set A := U.filter fun x => f.eval x ≠ y x
  set B := U.filter fun x => g.eval x ≠ y x
  have hc : k ≤ (U \ (A ∪ B)).card := by
    have := Finset.le_card_sdiff (A ∪ B) U
    have := card_union_le A B
    omega
  refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq (U \ (A ∪ B)) (hf.trans_le (by exact_mod_cast hc))
    (hg.trans_le (by exact_mod_cast hc)) fun x hx => ?_
  simp only [A, B, mem_sdiff, mem_union, mem_filter, not_or, not_and, not_not] at hx
  rw [hx.2.1 hx.1, hx.2.2 hx.1]

/-- The decoding step of Theorem 1, for one row. K holds the kept entries (point, column), s the true columns,
and the true row is the polynomial f. On the points with one kept entry, f is within the unique-decoding radius
of the received row, and it is the only polynomial of degree below k that is. -/
theorem decode_step {F V : Type*} [Field F] [DecidableEq F] [DecidableEq V] (K : Finset (F × V)) (s : F → V)
    (row : V → F) (k : ℕ) (f : F[X]) (hf : f.degree < k) (hs : ∀ x, f.eval x = row (s x))
    (h : (K.filter fun e => e.2 ≠ s e.1).card + k ≤ (K.filter fun e => e.2 = s e.1).card) :
    let U := K.filter fun e => ∀ e' ∈ K, e'.1 = e.1 → e' = e
    let near := fun g : F[X] => k + 2 * (U.filter fun e => g.eval e.1 ≠ row e.2).card ≤ U.card
    near f ∧ ∀ g : F[X], g.degree < k → near g → g = f := by
  classical
  intro U near
  have hinj : Set.InjOn Prod.fst (U : Set (F × V)) := fun a ha b hb hab => by
    simp only [U, coe_filter, Set.mem_setOf_eq] at ha hb
    exact hb.2 a ha.1 hab
  have hnear : near f := by
    have hsub : (U.filter fun e => f.eval e.1 ≠ row e.2) ⊆ U.filter fun e => e.2 ≠ s e.1 := fun e he => by
      rw [mem_filter] at he ⊢
      exact ⟨he.1, fun hh => he.2 (by rw [hs, hh])⟩
    have h1 := card_le_card hsub
    have h2 : k + 2 * (U.filter fun e => e.2 ≠ s e.1).card ≤ U.card := sieve_count K s k h
    show k + 2 * _ ≤ _
    omega
  refine ⟨hnear, fun g hg hgn => ?_⟩
  let y : F → F := fun x => if hx : ∃ e ∈ U, e.1 = x then row hx.choose.2 else 0
  have hy : ∀ e ∈ U, y e.1 = row e.2 := fun e he => by
    have hx : ∃ e' ∈ U, e'.1 = e.1 := ⟨e, he, rfl⟩
    have := hinj (mem_coe.2 hx.choose_spec.1) (mem_coe.2 he) hx.choose_spec.2
    simp only [y, dif_pos hx, this]
  have hcard : ∀ p : F[X], ((U.image Prod.fst).filter fun x => p.eval x ≠ y x).card
      ≤ (U.filter fun e => p.eval e.1 ≠ row e.2).card := fun p => by
    refine (card_le_card ?_).trans (card_image_le (f := Prod.fst))
    intro x hx
    rw [mem_filter, mem_image] at hx
    obtain ⟨⟨e, he, rfl⟩, hne⟩ := hx
    exact mem_image.2 ⟨e, mem_filter.2 ⟨he, by rwa [hy e he] at hne⟩, rfl⟩
  refine unique_dec (U.image Prod.fst) y k g f hg hf ?_
  have h1 := hcard g
  have h2 := hcard f
  have h3 : (U.image Prod.fst).card = U.card := card_image_of_injOn hinj
  have h4 : k + 2 * (U.filter fun e => g.eval e.1 ≠ row e.2).card ≤ U.card := hgn
  have h5 : k + 2 * (U.filter fun e => f.eval e.1 ≠ row e.2).card ≤ U.card := hnear
  omega

/-- The hypotheses of decode_step can hold with junk present: k = 1, three true entries, one tie and one error. -/
example : let K : Finset (ℚ × ℚ) := {(0, 5), (1, 5), (2, 5), (2, 7), (3, 9)}
    (K.filter fun e => e.2 ≠ (fun _ => 5) e.1).card + 1 ≤ (K.filter fun e => e.2 = (fun _ => 5) e.1).card := by
  decide +kernel

/-- Tables with prescribed values on u distinct cells. -/
theorem cells_count {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] {u : ℕ}
    (c : Fin u → ι) (hc : Function.Injective c) (y : Fin u → β) :
    (univ.filter fun X : ι → β => ∀ l, X (c l) = y l).card * Fintype.card β ^ u
      ≤ Fintype.card β ^ Fintype.card ι := by
  classical
  have key : Function.Injective (fun p : {X : ι → β // ∀ l, X (c l) = y l} × (Fin u → β) =>
      (Function.extend c p.2 p.1.1 : ι → β)) := by
    rintro ⟨⟨X, hX⟩, a⟩ ⟨⟨X', hX'⟩, a'⟩ h
    simp only at h
    have ha : a = a' := funext fun l => by
      have := congrFun h (c l); rwa [hc.extend_apply, hc.extend_apply] at this
    have hXX : X = X' := funext fun i => by
      by_cases hi : ∃ l, c l = i
      · obtain ⟨l, rfl⟩ := hi; rw [hX, hX']
      · have := congrFun h i
        rwa [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi] at this
    simp [ha, hXX]
  have := Fintype.card_le_of_injective _ key
  simpa [Fintype.card_subtype] using this

/-- Thin event: union bound over tuples; with |τ| = A^u and n = |β| this is (A/n)^u. -/
theorem thin_bound {ι β τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype τ] {u : ℕ}
    (c : τ → Fin u → ι) (hc : ∀ t, Function.Injective (c t)) (y : τ → Fin u → β) :
    (univ.filter fun X : ι → β => ∃ t, ∀ l, X (c t l) = y t l).card * Fintype.card β ^ u
      ≤ Fintype.card τ * Fintype.card β ^ Fintype.card ι := by
  classical
  have h1 : (univ.filter fun X : ι → β => ∃ t, ∀ l, X (c t l) = y t l) ⊆
      univ.biUnion fun t => univ.filter fun X : ι → β => ∀ l, X (c t l) = y t l := by
    intro X hX; simpa using hX
  have h2 := (card_le_card h1).trans card_biUnion_le
  calc _ ≤ (∑ t, (univ.filter fun X : ι → β => ∀ l, X (c t l) = y t l).card) * Fintype.card β ^ u :=
        Nat.mul_le_mul_right _ h2
    _ = ∑ t, (univ.filter fun X : ι → β => ∀ l, X (c t l) = y t l).card * Fintype.card β ^ u :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _t : τ, Fintype.card β ^ Fintype.card ι := sum_le_sum fun t _ => cells_count _ (hc t) _
    _ = _ := by simp

/-- Fingerprint: rho = (1, r); a nonzero difference (d0, d) passes for at most a 1/|F| fraction. -/
theorem fingerprint {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} (d0 : F) (d : Fin m → F)
    (h : d0 ≠ 0 ∨ d ≠ 0) :
    (univ.filter fun r : Fin m → F => d0 + ∑ i, r i * d i = 0).card * Fintype.card F
      ≤ Fintype.card F ^ m := by
  classical
  by_cases hd : d = 0
  · have h0 : d0 ≠ 0 := h.resolve_right (not_not.2 hd)
    simp [hd, h0]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hd
    have hj : d j ≠ 0 := hj
    have key : Function.Injective (fun p : {r : Fin m → F // d0 + ∑ i, r i * d i = 0} × F =>
        Function.update p.1.1 j p.2) := by
      rintro ⟨⟨r, hr⟩, a⟩ ⟨⟨r', hr'⟩, a'⟩ h
      simp only at h
      have ha : a = a' := by simpa using congrFun h j
      have hne : ∀ i, i ≠ j → r i = r' i := fun i hi => by simpa [Function.update_of_ne hi] using congrFun h i
      have hs : ∑ i ∈ univ.erase j, r i * d i = ∑ i ∈ univ.erase j, r' i * d i :=
        sum_congr rfl fun i hi => by rw [hne i (ne_of_mem_erase hi)]
      have e1 := Finset.add_sum_erase univ (fun i => r i * d i) (mem_univ j)
      have e2 := Finset.add_sum_erase univ (fun i => r' i * d i) (mem_univ j)
      have hjj : r j = r' j := mul_right_cancel₀ hj (by
        linear_combination hr - hr' - hs + e1 - e2)
      have : r = r' := funext fun i => if hi : i = j then hi ▸ hjj else hne i hi
      simp [ha, this]
    have := Fintype.card_le_of_injective _ key
    simpa [Fintype.card_subtype] using this

/-- Lemma 4, from one root to all: if each of s independent roots succeeds with probability at least x ≤ 1,
and k ≤ s x, then all fail with probability at most exp(-k). -/
theorem spot_bound (x k : ℝ) (s : ℕ) (hx : x ≤ 1) (h : k ≤ s * x) : (1 - x) ^ s ≤ Real.exp (-k) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
  calc (1 - x) ^ s ≤ Real.exp (-x) ^ s := pow_le_pow_left₀ (by linarith) h1 s
    _ = Real.exp (s * -x) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)
end SieveCascade
#print axioms SieveCascade.fork_first
#print axioms SieveCascade.fork_sum
#print axioms SieveCascade.sieve_count
#print axioms SieveCascade.unique_dec
#print axioms SieveCascade.decode_step
#print axioms SieveCascade.thin_bound
#print axioms SieveCascade.fingerprint
#print axioms SieveCascade.spot_bound
