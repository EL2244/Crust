import Mathlib
open Polynomial Finset

namespace SharedChallengeCore

theorem pin_agreement {F : Type*} [Field F] [DecidableEq F] (k s : ℕ) (E : Finset F) (w : F → F) (p G U : F[X])
    (hp : p ≠ 0) (hps : p.natDegree ≤ s) (hG : G.degree < (k+s : ℕ)) (hU : U.degree < k)
    (h : ∀ x ∈ E, p.eval x * w x = G.eval x)
    (ha : k + s ≤ (E.filter fun x => U.eval x = w x).card) :
    p * U = G ∧ (E.filter fun x => U.eval x ≠ w x).card ≤ s := by
  have hpu : (p * U).degree < (k+s : ℕ) := by
    by_cases hu : U = 0
    · subst hu; simp only [mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree (mul_ne_zero hp hu), natDegree_mul hp hu]
      rw [degree_eq_natDegree hu] at hU
      have : U.natDegree < k := by exact_mod_cast hU
      exact_mod_cast (by omega : p.natDegree + U.natDegree < k + s)
  have hc : ((k+s : ℕ) : WithBot ℕ) ≤ ((E.filter fun x => U.eval x = w x).card : ℕ) := by exact_mod_cast ha
  have e : p * U = G := by
    apply eq_of_degrees_lt_of_eval_finset_eq (E.filter fun x => U.eval x = w x) (hpu.trans_le hc) (hG.trans_le hc)
    intro x hx
    rw [mem_filter] at hx
    rw [eval_mul, hx.2, h x hx.1]
  refine ⟨e, le_trans ?_ ((card_roots' p).trans hps)⟩
  refine le_trans (Finset.card_le_card (t := p.roots.toFinset) ?_) (Multiset.toFinset_card_le _)
  intro x hx
  rw [mem_filter] at hx
  have := h x hx.1
  rw [← e, eval_mul] at this
  simp only [Multiset.mem_toFinset, mem_roots hp, IsRoot]
  by_contra hne
  exact hx.2 (mul_left_cancel₀ hne this).symm

/-- Greedy step of the pin probability bound, abstractly: V antitone on finsets, and above S0 membership in V E is decided point by point.
If codim V E ≥ j, some S with S0 ⊆ S ⊆ E and |S| ≤ |S0| + j has codim V S ≥ j. -/
theorem pin_greedy {F A α : Type*} [Field F] [AddCommGroup A] [Module F A] [FiniteDimensional F A] [DecidableEq α]
    (V : Finset α → Submodule F A) (S0 E : Finset α) (h0 : S0 ⊆ E)
    (anti : ∀ S T, S ⊆ T → V T ≤ V S)
    (loc : ∀ a, (∀ x ∈ E, a ∈ V (insert x S0)) → a ∈ V S0 → a ∈ V E) (j : ℕ)
    (hj : Module.finrank F (V E) + j ≤ Module.finrank F A) :
    ∃ S, S0 ⊆ S ∧ S ⊆ E ∧ S.card ≤ S0.card + j ∧ Module.finrank F (V S) + j ≤ Module.finrank F A := by
  induction j with
  | zero => exact ⟨S0, subset_rfl, h0, le_rfl, by simpa using Submodule.finrank_le _⟩
  | succ j ih =>
    obtain ⟨S, a1, a2, a3, a4⟩ := ih (by omega)
    by_cases hle : V S ≤ V E
    · exact ⟨S, a1, a2, by omega, by have := Submodule.finrank_mono hle; omega⟩
    · obtain ⟨a, ha, hna⟩ := SetLike.not_le_iff_exists.1 hle
      have : ∃ x ∈ E, a ∉ V (insert x S0) := by
        by_contra hh; push Not at hh; exact hna (loc a hh (anti _ _ a1 ha))
      obtain ⟨x, hx, hxa⟩ := this
      have hlt : V (insert x S) < V S := lt_of_le_of_ne (anti _ _ (subset_insert _ _))
        (fun e => hxa (anti _ _ (insert_subset_insert _ a1) (e ▸ ha)))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := card_insert_le x S
      exact ⟨insert x S, a1.trans (subset_insert _ _), insert_subset hx a2, by omega, by omega⟩

/-- The locality hypothesis of pin_greedy holds for Reed-Solomon words when |S0| = N. -/
theorem rs_local {F : Type*} [Field F] [DecidableEq F] (S0 E : Finset F) (w : F → F)
    (h : ∀ x ∈ E, ∃ g : F[X], g.degree < S0.card ∧ ∀ y ∈ insert x S0, w y = g.eval y)
    (h0 : ∃ g : F[X], g.degree < S0.card ∧ ∀ y ∈ S0, w y = g.eval y) :
    ∃ g : F[X], g.degree < S0.card ∧ ∀ y ∈ E, w y = g.eval y := by
  obtain ⟨g, hg, e⟩ := h0
  refine ⟨g, hg, fun x hx => ?_⟩
  obtain ⟨g', hg', e'⟩ := h x hx
  have : g = g' := eq_of_degrees_lt_of_eval_finset_eq S0 hg hg'
    (fun y hy => by rw [← e y hy, e' y (mem_insert_of_mem hy)])
  rw [this]; exact e' x (mem_insert_self _ _)

/-- Coset count: a set whose differences lie in V has density ≤ |F|^-codim. -/
theorem coset_count {F A : Type*} [Field F] [Fintype F] [AddCommGroup A] [Module F A] [Fintype A]
    (V : Submodule F A) (C : Finset A) (hC : ∀ a ∈ C, ∀ b ∈ C, a - b ∈ V) (j : ℕ)
    (hj : Module.finrank F V + j ≤ Module.finrank F A) :
    C.card * Fintype.card F ^ j ≤ Fintype.card A := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simp
  have h1 : C.card ≤ Fintype.card V := by
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective (fun a : C => (⟨a - b, hC a a.2 b hb⟩ : V)) fun x y h => ?_
    exact Subtype.ext (sub_left_injective (congrArg Subtype.val h))
  rw [Module.card_eq_pow_finrank (K := F) (V := V)] at h1
  rw [Module.card_eq_pow_finrank (K := F) (V := A)]
  calc _ ≤ Fintype.card F ^ Module.finrank F V * Fintype.card F ^ j := Nat.mul_le_mul_right _ h1
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right Fintype.card_pos hj

/-- Messages P ω c for randomness ω and challenge vector c; a run is any pair (ω, m)
with P ω (V m) = m. Equal counts for every fixed challenge vector give equal counts against any strategy V. -/
theorem adaptive_counts {Ω Ω' C M : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq M]
    (P : Ω → C → M) (P' : Ω' → C → M)
    (h : ∀ c m, (univ.filter fun ω => P ω c = m).card * Fintype.card Ω' = (univ.filter fun ω => P' ω c = m).card * Fintype.card Ω)
    (V : M → C) (run : Ω → M) (run' : Ω' → M)
    (hr : ∀ ω m, run ω = m ↔ P ω (V m) = m) (hr' : ∀ ω m, run' ω = m ↔ P' ω (V m) = m) (m : M) :
    (univ.filter fun ω => run ω = m).card * Fintype.card Ω' = (univ.filter fun ω => run' ω = m).card * Fintype.card Ω := by
  simp only [hr, hr']; exact h _ _

/-- Causal prover and causal challenger: the fixed-point equation has exactly one solution, so the run hypothesis of adaptive_counts holds for the real run. -/
theorem causal_run {C M : Type*} [Inhabited M] (n : ℕ) (P : (Fin n → C) → Fin n → M) (V : (Fin n → M) → Fin n → C)
    (hP : ∀ c c' i, (∀ j ≤ i, c j = c' j) → P c i = P c' i)
    (hV : ∀ m m' i, (∀ j < i, m j = m' j) → V m i = V m' i) :
    ∃! m, P (V m) = m := by
  have step : ∀ m m' (t : ℕ), (∀ j : Fin n, j.1 < t → m j = m' j) → ∀ j : Fin n, j.1 < t+1 → P (V m) j = P (V m') j := by
    intro m m' t h j hj
    exact hP _ _ _ fun a ha => hV _ _ _ fun b hb => h b (by have : b.1 < a.1 := hb; have : a.1 ≤ j.1 := ha; omega)
  have ex : ∀ t : ℕ, ∃ m, ∀ j : Fin n, j.1 < t → P (V m) j = m j := by
    intro t
    induction t with
    | zero => exact ⟨fun _ => default, fun _ h => absurd h (by omega)⟩
    | succ t ih => obtain ⟨m, hm⟩ := ih; exact ⟨P (V m), step _ _ t hm⟩
  obtain ⟨m, hm⟩ := ex n
  have hm' : P (V m) = m := funext fun j => hm j j.2
  refine ⟨m, hm', fun y hy => ?_⟩
  have : ∀ t : ℕ, ∀ j : Fin n, j.1 < t → y j = m j := by
    intro t
    induction t with
    | zero => exact fun _ h => absurd h (by omega)
    | succ t ih => intro j hj; have := step _ _ t ih j hj; rwa [hy, hm'] at this
  exact funext fun j => this n j j.2

/-- Every q of degree ≤ 2m vanishing at r is (X-r)(A+X^m B) for exactly one pair of degree < m. -/
theorem row_mask {F : Type*} [Field F] (m : ℕ) (r : F) (q : F[X]) (hq : q.degree < (2*m+1 : ℕ)) (hr : q.eval r = 0) :
    ∃! ab : F[X] × F[X], (ab.1.degree < m ∧ ab.2.degree < m) ∧ (X - C r) * (ab.1 + X^m * ab.2) = q := by
  obtain ⟨u, rfl⟩ := dvd_iff_isRoot.2 hr
  have hX : (X^m : F[X]).Monic := monic_X_pow m
  have h1 : (u %ₘ X^m).degree < m := by simpa using degree_modByMonic_lt u hX
  have h2 : (u /ₘ X^m).degree < m := by
    by_cases hz : u /ₘ X^m = 0
    · rw [hz]; exact WithBot.bot_lt_coe _
    · have hu : u ≠ 0 := by rintro rfl; simp at hz
      rw [degree_eq_natDegree (mul_ne_zero (X_sub_C_ne_zero r) hu), natDegree_mul (X_sub_C_ne_zero r) hu, natDegree_X_sub_C] at hq
      have : 1 + u.natDegree < 2*m+1 := by exact_mod_cast hq
      rw [degree_eq_natDegree hz, natDegree_divByMonic u hX, natDegree_X_pow]
      exact_mod_cast (by omega : u.natDegree - m < m)
  refine ⟨(u %ₘ X^m, u /ₘ X^m), ⟨⟨h1, h2⟩, by simp only; rw [modByMonic_add_div]⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨⟨ha, _⟩, e⟩
  have e' := mul_left_cancel₀ (X_sub_C_ne_zero r) e
  have := div_modByMonic_unique b a hX ⟨e', by simpa using ha⟩
  exact Prod.ext this.2.symm this.1.symm

/-- Generalised ring switch; the trace is Algebra.trace from K to ZMod 2, mapped into L. -/
theorem ring_switch {K L β : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K] [Field L] [Algebra K L] [Fintype β]
    (a : β → L) (d : β → K) (x : K) :
    ∑ b, a b * algebraMap K L (algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K (d b * x))) =
    ∑ j ∈ range (Module.finrank (ZMod 2) K), (∑ b, a b * algebraMap K L (d b) ^ 2 ^ j) * algebraMap K L x ^ 2 ^ j := by
  simp only [FiniteField.algebraMap_trace_eq_sum_pow, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  simp [mul_pow, mul_assoc]

/-- Stratified sampling with G groups. -/
theorem strata {t G : ℕ} (ht : 0 < t) (a : Fin G → Fin t → ℝ) (h0 : ∀ g j, 0 ≤ a g j) (α : ℝ)
    (h : ∀ g, ∑ j, a g j ≤ t * α) : ∑ g, ∏ j, a g j ≤ G * α ^ t := by
  have : ∀ g, ∏ j, a g j ≤ α ^ t := by
    intro g
    have htp : (0:ℝ) < t := by exact_mod_cast ht
    have k := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin t => (t:ℝ)⁻¹) (a g)
      (fun _ _ => by positivity) (by simp; field_simp) (fun j _ => h0 g j)
    rw [Real.finsetProd_rpow _ _ (fun j _ => h0 g j), ← Finset.mul_sum] at k
    have hp : 0 ≤ ∏ j, a g j := Finset.prod_nonneg fun j _ => h0 g j
    have k2 : (∏ j, a g j) ^ (t:ℝ)⁻¹ ≤ α := k.trans (by rw [inv_mul_le_iff₀ htp]; exact h g)
    calc _ = ((∏ j, a g j) ^ (t:ℝ)⁻¹) ^ t := (Real.rpow_inv_natCast_pow hp ht.ne').symm
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hp _) k2 t
  calc _ ≤ ∑ _g : Fin G, α ^ t := Finset.sum_le_sum fun g _ => this g
    _ = _ := by simp

/-- Johnson: L = |ι| sets of size A in n = |α| points with pairwise intersections ≤ D satisfy (L A)^2 ≤ n L (A + (L-1) D). -/
theorem johnson {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] (S : ι → Finset α) (A D : ℕ)
    (hA : ∀ i, (S i).card = A) (hD : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ D) :
    (Fintype.card ι * A)^2 ≤ Fintype.card α * (Fintype.card ι * (A + (Fintype.card ι - 1) * D)) := by
  have e1 : ∑ x, ∑ i, (if x ∈ S i then 1 else 0 : ℕ) = Fintype.card ι * A := by
    rw [Finset.sum_comm]; simp [hA]
  have e2 : ∑ x, (∑ i, (if x ∈ S i then 1 else 0 : ℕ))^2 = ∑ i, ∑ j, (S i ∩ S j).card := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ x, (if x ∈ S i then 1 else 0 : ℕ) * (if x ∈ S j then 1 else 0) = if x ∈ S i ∩ S j then 1 else 0 := by
      intro x; by_cases a : x ∈ S i <;> by_cases b : x ∈ S j <;> simp [a, b]
    simp only [this]
    rw [Finset.sum_ite_mem, univ_inter]; simp
  have e3 : ∀ i, ∑ j, (S i ∩ S j).card ≤ A + (Fintype.card ι - 1) * D := by
    intro i
    rw [← Finset.add_sum_erase _ _ (mem_univ i), inter_self, hA]
    have := Finset.sum_le_card_nsmul (univ.erase i) (fun j => (S i ∩ S j).card) D
      (fun j hj => hD i j (ne_of_mem_erase hj).symm)
    simpa [card_erase_of_mem] using this
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset α)) (f := fun x => ∑ i, (if x ∈ S i then 1 else 0 : ℕ))
  rw [e1, e2] at cs
  refine cs.trans (Nat.mul_le_mul_left _ ?_)
  simpa using Finset.sum_le_card_nsmul univ _ _ (fun i _ => e3 i)

/-- V_{S,g} for words depending linearly on the challenge a. -/
def VS {K A κ : Type*} [Field K] [AddCommGroup A] [Module K A] (w : κ → A →ₗ[K] (K → K)) (N : ℕ)
    (g : Finset κ) (S : Finset K) : Submodule K A where
  carrier := {a | ∀ i ∈ g, ∃ q : K[X], q.degree < N ∧ ∀ x ∈ S, w i a x = q.eval x}
  zero_mem' := fun i _ => ⟨0, WithBot.bot_lt_coe _, by simp⟩
  add_mem' := fun ha hb i hi => by
    obtain ⟨p, hp, e⟩ := ha i hi; obtain ⟨q, hq, e'⟩ := hb i hi
    exact ⟨p + q, (degree_add_le _ _).trans_lt (max_lt hp hq), fun x hx => by simp [e x hx, e' x hx]⟩
  smul_mem' := fun c a ha i hi => by
    obtain ⟨p, hp, e⟩ := ha i hi
    exact ⟨c • p, (degree_smul_le _ _).trans_lt hp, fun x hx => by simp [e x hx]⟩

open Classical in
/-- Pin probability: the challenges c admitting a group g, a set E ⊆ D of more than N+s points and polynomials of degree < N
matching v0 + w c on E, with codim V_{E,g} > s, have density ≤ 2^|κ| C(|D|, N+s+1) |K|^-(s+1). -/
theorem pin_probability {K A κ : Type*} [Field K] [Fintype K] [AddCommGroup A] [Module K A] [Fintype A] [Fintype κ]
    (w : κ → A →ₗ[K] (K → K)) (v0 : κ → K → K) (D : Finset K) (N s : ℕ) :
    (univ.filter fun c : A => ∃ (g : Finset κ) (E : Finset K), E ⊆ D ∧ N + s < E.card ∧
        (∀ i ∈ g, ∃ z : K[X], z.degree < N ∧ ∀ x ∈ E, v0 i x + w i c x = z.eval x) ∧
        Module.finrank K (VS w N g E) + (s+1) ≤ Module.finrank K A).card * Fintype.card K ^ (s+1)
      ≤ 2 ^ Fintype.card κ * D.card.choose (N+s+1) * Fintype.card A := by
  let T : Finset κ × Finset K → Finset A := fun y => univ.filter fun c =>
    (∀ i ∈ y.1, ∃ z : K[X], z.degree < N ∧ ∀ x ∈ y.2, v0 i x + w i c x = z.eval x) ∧
      Module.finrank K (VS w N y.1 y.2) + (s+1) ≤ Module.finrank K A
  have anti : ∀ g S S', S ⊆ S' → VS w N g S' ≤ VS w N g S := fun g S S' h a ha i hi => by
    obtain ⟨q, hq, e⟩ := ha i hi; exact ⟨q, hq, fun x hx => e x (h hx)⟩
  have hT : ∀ y, (T y).card * Fintype.card K ^ (s+1) ≤ Fintype.card A := by
    intro y
    rcases (T y).eq_empty_or_nonempty with h | ⟨b, hb⟩
    · simp [h]
    refine coset_count (VS w N y.1 y.2) _ (fun a ha b hb i hi => ?_) _ (mem_filter.1 hb).2.2
    obtain ⟨p, hp, e⟩ := (mem_filter.1 ha).2.1 i hi
    obtain ⟨q, hq, e'⟩ := (mem_filter.1 hb).2.1 i hi
    refine ⟨p - q, (degree_sub_le _ _).trans_lt (max_lt hp hq), fun x hx => ?_⟩
    rw [eval_sub, ← e x hx, ← e' x hx]; simp
  let I := (univ : Finset (Finset κ)) ×ˢ D.powersetCard (N+s+1)
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card (t := I.biUnion T) ?_).trans card_biUnion_le)) ?_
  · intro c hc
    obtain ⟨g, E, hE, hcard, hz, hco⟩ := (mem_filter.1 hc).2
    obtain ⟨S0, h0, hN⟩ := exists_subset_card_eq (s := E) (n := N) (by omega)
    obtain ⟨S, _, a2, a3, a4⟩ := pin_greedy (VS w N g) S0 E h0 (anti g)
      (fun a h1 h2 i hi => by
        subst hN
        exact rs_local S0 E (w i a) (fun x hx => h1 x hx i hi) (h2 i hi)) (s+1) hco
    obtain ⟨S', b1, b2, b3⟩ := exists_subsuperset_card_eq (n := N+s+1) a2 (by omega) (by omega)
    refine mem_biUnion.2 ⟨(g, S'), mem_product.2 ⟨mem_univ _, mem_powersetCard.2 ⟨b2.trans hE, b3⟩⟩,
      mem_filter.2 ⟨mem_univ _, fun i hi => ?_, ?_⟩⟩
    · obtain ⟨z, h1, h2⟩ := hz i hi; exact ⟨z, h1, fun x hx => h2 x (b2 hx)⟩
    · have := Submodule.finrank_mono (anti g _ _ b1)
      show Module.finrank K (VS w N g S') + (s+1) ≤ _
      omega
  · rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul I _ _ fun y _ => hT y).trans ?_
    simp [I, card_product, card_powersetCard]

/-- If V, a K-space of coefficient arrays, has codimension ≤ s and every element of V combines every client's rows into
a polynomial of degree < N on E, then each combination with scalars lam in a finite extension L has one denominator for all clients. -/
theorem pin_denominator_over_extension {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {ι κ : Type*} [Fintype ι] (s N : ℕ) (E : Set K) (v : κ → ι → K → K) (V : Submodule K (ι → Fin (s+1) → K))
    (hV : ∀ a ∈ V, ∀ i, ∃ g : K[X], g.degree < N ∧ ∀ x ∈ E, ∑ l, (∑ j, a l j * x ^ (j:ℕ)) * v i l x = g.eval x)
    (hc : Module.finrank K ((ι → Fin (s+1) → K) ⧸ V) ≤ s) (lam : ι → L) :
    ∃ p : Fin (s+1) → L, p ≠ 0 ∧ ∀ i, ∃ G : L[X], G.degree < N ∧ ∀ x ∈ E,
      (∑ j, p j * algebraMap K L x ^ (j:ℕ)) * ∑ l, lam l * algebraMap K L (v i l x) = G.eval (algebraMap K L x) := by
  let b := Module.finBasis K L
  let f : Fin (Module.finrank K L) → (Fin (s+1) → L) →ₗ[K] (ι → Fin (s+1) → K) := fun t =>
    LinearMap.pi fun l => LinearMap.pi fun j => b.coord t ∘ₗ LinearMap.mulLeft K (lam l) ∘ₗ LinearMap.proj j
  have hk : LinearMap.ker (LinearMap.pi fun t => V.mkQ ∘ₗ f t) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    have hp : 0 < Module.finrank K L := Module.finrank_pos
    simp only [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).1 hk
  have hm : ∀ t, f t p ∈ V := fun t => by simpa using congrFun (LinearMap.mem_ker.1 hp) t
  refine ⟨p, hp0, fun i => ?_⟩
  choose g hg he using fun t => hV _ (hm t) i
  refine ⟨∑ t, b t • (g t).map (algebraMap K L), ?_, fun x hx => ?_⟩
  · refine mem_degreeLT.1 (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (mem_degreeLT.2 ?_))
    exact degree_map_le.trans_lt (hg t)
  · have r : ∀ y : L, ∑ t, b t * algebraMap K L (b.repr y t) = y := fun y => by
      conv_rhs => rw [← b.sum_repr y]
      simp [Algebra.smul_def, mul_comm]
    have e : ∀ t, (b t • (g t).map (algebraMap K L)).eval (algebraMap K L x) =
        ∑ l, ∑ j : Fin (s+1), b t * algebraMap K L (b.repr (lam l * p j) t) * (algebraMap K L x ^ (j:ℕ) * algebraMap K L (v i l x)) := by
      intro t
      rw [eval_smul, eval_map, eval₂_hom, ← he t x hx]
      simp [f, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [eval_finset_sum, Finset.sum_congr rfl fun t _ => e t, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, r]; ring

/-- Lemma 3(a), rearranged: L (A^2 - n D) ≤ n (A - D). -/
theorem johnson_list {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] (S : ι → Finset α) (A D : ℕ)
    (hA : ∀ i, (S i).card = A) (hD : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ D) (h : Fintype.card α * D < A ^ 2) :
    Fintype.card ι ≤ Fintype.card α * (A - D) / (A ^ 2 - Fintype.card α * D) := by
  have j := johnson S A D hA hD
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt h)]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · simp [h0]
  obtain ⟨i⟩ := Fintype.card_pos_iff.1 h0
  have hn : A ≤ Fintype.card α := hA i ▸ card_le_univ _
  generalize Fintype.card ι = L at *
  generalize Fintype.card α = n at *
  have hd : D ≤ A := by nlinarith
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  have k : (l + 1) * A ^ 2 ≤ n * (A + l * D) :=
    Nat.le_of_mul_le_mul_left (by
      rw [Nat.add_sub_cancel] at j
      calc (l + 1) * ((l + 1) * A ^ 2) = ((l + 1) * A) ^ 2 := by ring
        _ ≤ n * ((l + 1) * (A + l * D)) := j
        _ = (l + 1) * (n * (A + l * D)) := by ring) (Nat.succ_pos l)
  zify [h.le, hd] at k ⊢
  nlinarith

/-- at the parameters of Section G the list has at most 59 members -/
theorem johnson_params : 73629 * 16383 < 35063 ^ 2 ∧ 73629 * (35063 - 16383) / (35063 ^ 2 - 73629 * 16383) = 59 := by
  norm_num

/-- the bound of pin_probability at the parameters of Section G (n = 2048, |D| = 996300, k + 2s + 1 = 21085, |K| = 2^64, s + 1 = 2351) is below 2^-1048 -/
theorem pin_params : 2 ^ 2048 * Nat.choose 996300 21085 * 2 ^ 1048 < (2 ^ 64) ^ 2351 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-! ### Lemma 1 in one statement -/
section Lemma1
open Classical
variable {K L ι κ : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι]

/-- E_Γ: the points of D where every wallet of the group g passes the test with multipliers c and answers z. -/
noncomputable def passes (D : Finset K) (v : κ → ι → K → K) (v0 : κ → K → K) {s : ℕ} (c : ι → Fin (s+1) → K)
    (g : Finset κ) (z : κ → K[X]) : Finset K :=
  D.filter fun x => ∀ i ∈ g, (z i).eval x = v0 i x + ∑ l, (∑ j, c l j * x ^ (j:ℕ)) * v i l x

lemma mem_passes {D : Finset K} {v : κ → ι → K → K} {v0 : κ → K → K} {s : ℕ} {c : ι → Fin (s+1) → K}
    {g : Finset κ} {z : κ → K[X]} {x : K} : x ∈ passes D v v0 c g z ↔
    x ∈ D ∧ ∀ i ∈ g, (z i).eval x = v0 i x + ∑ l, (∑ j, c l j * x ^ (j:ℕ)) * v i l x := by simp [passes]

/-- g_i: the combination of the rows of wallet i with scalars ρ. -/
noncomputable def mix (v : κ → ι → K → K) (ρ : ι → L) (i : κ) (x : K) : L := ∑ l, ρ l * algebraMap K L (v i l x)

/-- p is a common denominator on E for the functions f i of the group, with numerators G i. -/
def Den (k s : ℕ) (g : Finset κ) (E : Finset K) (f : κ → K → L) (p : L[X]) (G : κ → L[X]) : Prop :=
  p ≠ 0 ∧ p.natDegree ≤ s ∧ ∀ i ∈ g, (G i).degree < (k+s : ℕ) ∧
    ∀ x ∈ E, p.eval (algebraMap K L x) * f i x = (G i).eval (algebraMap K L x)

/-- Part (b) of Lemma 1. -/
theorem den_agreement {k s : ℕ} {g : Finset κ} {E : Finset K} {f : κ → K → L} {p : L[X]} {G : κ → L[X]}
    (h : Den k s g E f p G) (γ : κ → L) (U : L[X]) (hU : U.degree < k)
    (ha : k + s ≤ (E.filter fun x => U.eval (algebraMap K L x) = ∑ i ∈ g, γ i * f i x).card) :
    p * U = ∑ i ∈ g, C (γ i) * G i ∧
      (E.filter fun x => U.eval (algebraMap K L x) ≠ ∑ i ∈ g, γ i * f i x).card ≤ s := by
  obtain ⟨h0, hs, hG⟩ := h
  have inj := (algebraMap K L).injective
  let w : L → L := Function.extend (algebraMap K L) (fun x => ∑ i ∈ g, γ i * f i x) 0
  have hw : ∀ x, w (algebraMap K L x) = ∑ i ∈ g, γ i * f i x := fun x => inj.extend_apply _ _ x
  have := pin_agreement k s (E.map ⟨_, inj⟩) w p (∑ i ∈ g, C (γ i) * G i) U h0 hs
    (mem_degreeLT.1 (Submodule.sum_mem _ fun i hi => by
      rw [C_mul']; exact Submodule.smul_mem _ _ (mem_degreeLT.2 (hG i hi).1))) hU
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      simp only [Function.Embedding.coeFn_mk, hw, eval_finset_sum, eval_mul, eval_C, mul_sum]
      exact sum_congr rfl fun i hi => by rw [← (hG i hi).2 x hx]; ring)
    (by rw [filter_map, card_map]; simpa [hw] using ha)
  rw [filter_map, card_map] at this
  simpa [hw] using this

/-- Part (a) of Lemma 1: the multipliers c for which some group passes on more than k+2s points, while some
combination of the rows has no common denominator there, have density at most 2^n C(|D|, k+2s+1) |K|^-(s+1). -/
theorem common_denominator [Fintype K] [FiniteDimensional K L] [Fintype κ] (k s : ℕ) (D : Finset K)
    (v : κ → ι → K → K) (v0 : κ → K → K) :
    (univ.filter fun c : ι → Fin (s+1) → K => ∃ (g : Finset κ) (z : κ → K[X]) (ρ : ι → L),
        (∀ i ∈ g, (z i).degree < (k+s : ℕ)) ∧ k + 2 * s < (passes D v v0 c g z).card ∧
        ¬ ∃ p G, Den k s g (passes D v v0 c g z) (mix v ρ) p G).card * Fintype.card K ^ (s+1)
      ≤ 2 ^ Fintype.card κ * D.card.choose (k+2*s+1) * Fintype.card (ι → Fin (s+1) → K) := by
  let w : κ → (ι → Fin (s+1) → K) →ₗ[K] (K → K) := fun i =>
    { toFun := fun c x => ∑ l, (∑ j, c l j * x ^ (j:ℕ)) * v i l x
      map_add' := fun a b => by funext x; simp [add_mul, sum_add_distrib]
      map_smul' := fun a b => by funext x; simp [mul_sum, sum_mul, mul_assoc] }
  have key := pin_probability w v0 D (k+s) s
  rw [show k + s + s + 1 = k + 2 * s + 1 by ring] at key
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun c hc => ?_)) (by convert key)
  obtain ⟨g, z, ρ, hz, hcard, hn⟩ := (mem_filter.1 hc).2
  refine mem_filter.2 ⟨mem_univ _, g, passes D v v0 c g z, fun x hx => (mem_passes.1 hx).1, by omega,
    fun i hi => ⟨z i, hz i hi, fun x hx => ((mem_passes.1 hx).2 i hi).symm⟩, ?_⟩
  by_contra hco
  apply hn
  have hq := Submodule.finrank_quotient_add_finrank (VS w (k+s) g (passes D v v0 c g z))
  obtain ⟨p, hp, H⟩ := pin_denominator_over_extension (L := L) (κ := g) s (k+s) (passes D v v0 c g z : Set K)
    (fun i => v i) (VS w (k+s) g (passes D v v0 c g z)) (fun a ha i => ha i i.2) (by omega) ρ
  choose G hG using H
  refine ⟨∑ j : Fin (s+1), monomial j (p j), fun i => if h : i ∈ g then G ⟨i, h⟩ else 0, fun h => hp ?_,
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 j.2),
    fun i hi => ?_⟩
  · funext j
    simpa [coeff_monomial, Fin.val_inj] using congrArg (fun q => coeff q j) h
  · simp only [hi, dif_pos, eval_finset_sum, eval_monomial]
    exact ⟨(hG ⟨i, hi⟩).1, fun x hx => (hG ⟨i, hi⟩).2 x hx⟩

set_option exponentiation.threshold 64 in
/-- At the parameters of Section G that density is at most 2^-1048. -/
theorem common_denominator_params [Fintype K] [FiniteDimensional K L] [Fintype κ] (D : Finset K)
    (hK : Fintype.card K = 2 ^ 64) (hn : Fintype.card κ ≤ 2048) (hD : D.card = 996300)
    (v : κ → ι → K → K) (v0 : κ → K → K) :
    (univ.filter fun c : ι → Fin (2350+1) → K => ∃ (g : Finset κ) (z : κ → K[X]) (ρ : ι → L),
        (∀ i ∈ g, (z i).degree < (16384+2350 : ℕ)) ∧ 16384 + 2 * 2350 < (passes D v v0 c g z).card ∧
        ¬ ∃ p G, Den 16384 2350 g (passes D v v0 c g z) (mix v ρ) p G).card * 2 ^ 1048
      ≤ Fintype.card (ι → Fin (2350+1) → K) := by
  have h := common_denominator (L := L) 16384 2350 D v v0
  have q := pin_params.le
  have n := Nat.pow_le_pow_right two_pos hn
  rw [hK, hD] at h
  change _ * (2 ^ 64) ^ 2351 ≤ _ * Nat.choose 996300 21085 * _ at h
  have b0 : 0 < ((2:ℕ) ^ 64) ^ 2351 := by positivity
  generalize ((2:ℕ) ^ 64) ^ 2351 = B at *
  generalize Nat.choose 996300 21085 = c at *
  generalize (2:ℕ) ^ 2048 = t at *
  generalize (2:ℕ) ^ 1048 = u at *
  refine Nat.le_of_mul_le_mul_right ?_ b0
  calc _ = _ * B * u := by ring
    _ ≤ t * c * _ * u := Nat.mul_le_mul_right _ (h.trans (by gcongr))
    _ = _ * (t * c * u) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ q
end Lemma1

/-- Lemma 7 for n messages: run ω is a transcript of P ω against V, and run' ω one of P' ω. -/
theorem adaptive {Ω Ω' C M : Type*} [Fintype Ω] [Fintype Ω'] [Inhabited M] [DecidableEq M] (n : ℕ)
    (P : Ω → (Fin n → C) → Fin n → M) (P' : Ω' → (Fin n → C) → Fin n → M) (V : (Fin n → M) → Fin n → C)
    (hP : ∀ ω c c' i, (∀ j ≤ i, c j = c' j) → P ω c i = P ω c' i)
    (hP' : ∀ ω c c' i, (∀ j ≤ i, c j = c' j) → P' ω c i = P' ω c' i)
    (hV : ∀ m m' i, (∀ j < i, m j = m' j) → V m i = V m' i)
    (h : ∀ c m, (univ.filter fun ω => P ω c = m).card * Fintype.card Ω'
      = (univ.filter fun ω => P' ω c = m).card * Fintype.card Ω)
    (run : Ω → Fin n → M) (run' : Ω' → Fin n → M)
    (hr : ∀ ω, P ω (V (run ω)) = run ω) (hr' : ∀ ω, P' ω (V (run' ω)) = run' ω) (m : Fin n → M) :
    (univ.filter fun ω => run ω = m).card * Fintype.card Ω'
      = (univ.filter fun ω => run' ω = m).card * Fintype.card Ω :=
  adaptive_counts P P' h V run run'
    (fun ω m => ⟨fun e => e ▸ hr ω, fun e => (causal_run n _ V (hP ω) hV).unique (hr ω) e⟩)
    (fun ω m => ⟨fun e => e ▸ hr' ω, fun e => (causal_run n _ V (hP' ω) hV).unique (hr' ω) e⟩) m

#print axioms den_agreement
#print axioms common_denominator
#print axioms common_denominator_params
#print axioms adaptive
#print axioms johnson_list
#print axioms johnson_params
#print axioms pin_params
#print axioms pin_probability
#print axioms pin_denominator_over_extension
#print axioms pin_agreement
#print axioms pin_greedy
#print axioms rs_local
#print axioms coset_count
#print axioms adaptive_counts
#print axioms causal_run
#print axioms row_mask
#print axioms ring_switch
#print axioms strata
#print axioms johnson
end SharedChallengeCore
