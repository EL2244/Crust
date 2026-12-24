import LastingTransfers.Proof.Check
/-! # The check, tree by tree: witnesses and controls

The bounds of (b), (c) and (e) are met, the claims hold at `q = 8380417` with seven rows, and each claim fails where its
condition on order, values or weights is dropped. -/
noncomputable section
namespace LastingTransfers.Witness
open Classical Common LastingTransfers.Proof
open scoped ENNReal

instance primeForCheck : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

theorem not_binds {F K V B : Type} [Field F] [AddCommGroup K] [Module F K] [AddCommGroup V] [Module F V] [Fintype B] {m s : ℕ}
    {T : Fin m → Tree F K V B s} {ω : Fin s → B → F} {v : B ⊕ Fin s → V} (t : Fin m) (hf : (T t).Fits ω (comb ω v))
    (he : ¬ (T t).Encodes v) : ¬ Binds T ω v := fun h => he ((h.1 t).1 hf)

theorem div_le_inv {a b c : ℕ} (hc : c ≠ 0) (h : a * c ≤ b) : (a : ℝ≥0∞) / b ≤ 1 / c := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_div, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hc)) (.inl (by simp))]
  exact_mod_cast h

theorem card_pow (k : ℕ) : (Fintype.card Fq : ℝ≥0∞) ^ k = ((q ^ k : ℕ) : ℝ≥0∞) := by rw [ZMod.card, Nat.cast_pow]

/-- All three cases of (a) occur. A column that does not fit passes, under some tags, for exactly one given digit. One that fits
passes for all digits under the true tags, and for none under other tags. -/
theorem anyDigit :
    ∀ (F K V B : Type) [Field F] [AddCommGroup K] [Module F K] [AddCommGroup V] [Module F V] [Fintype B] (s : ℕ)
      (T : Tree F K V B s) (ω : Fin s → B → F) (y : Fin s → V),
      (¬ T.Fits ω y → ∀ β : K, ∃ τ, {d | T.Passes ω y τ d} = {β}) ∧
      (T.Fits ω y → (∀ d, T.Passes ω y (comb ω T.M) d) ∧
        (0 < s → Nontrivial K → ∃ τ, ∀ d, ¬ T.Passes ω y τ d)) := by
  intro F K V B _ _ _ _ _ _ s T ω y
  refine ⟨fun h β => ⟨fun r => comb ω T.M r + T.gap ω y r • β, ?_⟩, fun h => ⟨fun d => ?_, fun hs _ => ?_⟩⟩
  · have hβ : T.Passes ω y (fun r => comb ω T.M r + T.gap ω y r • β) β := (T.passes_iff ω y _ β).2 fun r => by simp
    exact Set.eq_singleton_iff_unique_mem.2 ⟨hβ, fun d hd => (T.eq_digit ω y _ h hd).trans (T.eq_digit ω y _ h hβ).symm⟩
  · exact (T.passes_iff ω y _ d).2 fun r => by rw [(T.fits_iff ω y).1 h r, zero_smul, sub_self]
  · obtain ⟨a, ha⟩ := exists_ne (0 : K)
    refine ⟨fun r => comb ω T.M r + a, fun d hd => ha ?_⟩
    simpa [(T.fits_iff ω y).1 h ⟨0, hs⟩, eq_comm] using (T.passes_iff ω y _ d).1 hd ⟨0, hs⟩

/-- A column that leaves the encoding of `v` on some block fits with chance exactly `|F|^-s`, so with one tree the bound of
(b) is met. One that leaves it on masks alone never fits. -/
theorem offBlock :
    ∀ (F K V B : Type) [Field F] [Fintype F] [AddCommGroup K] [Module F K] [AddCommGroup V] [Module F V] [Fintype B] (s : ℕ)
      (T : Tree F K V B s) (v : B ⊕ Fin s → V),
      ((∃ b, T.x (.inl b) ≠ T.e (v (.inl b))) →
        chance (unif (Fin s → B → F)) (fun ω => T.Fits ω (comb ω v)) = 1 / (Fintype.card F : ℝ≥0∞) ^ s ∧
        chance (unif (Fin s → B → F)) (fun ω => ¬ Binds (fun _ : Fin 1 => T) ω v) = 1 / (Fintype.card F : ℝ≥0∞) ^ s) ∧
      ((∀ b, T.x (.inl b) = T.e (v (.inl b))) → ¬ T.Encodes v → ∀ ω, ¬ T.Fits ω (comb ω v)) := by
  intro F K V B _ _ _ _ _ _ _ s T v
  refine ⟨fun ⟨b, hb⟩ => ?_, fun hb he ω hf =>
    masks_only ω (mt (encodes_iff T v).2 he) (fun b => sub_eq_zero.2 (hb b)) ((fits_comb T ω v).1 hf)⟩
  have fit : chance (unif (Fin s → B → F)) (fun ω => T.Fits ω (comb ω v)) = 1 / (Fintype.card F : ℝ≥0∞) ^ s := by
    simp only [fits_comb]; exact chance_block _ (sub_ne_zero.2 hb)
  refine ⟨fit, le_antisymm ((reference F K V B 1 s _ v).trans (by simp)) (fit.ge.trans (chance_mono _ fun ω h => ?_))⟩
  exact not_binds (T := fun _ : Fin 1 => T) 0 h fun e => hb (e _)

/-- Two verifiers with one tree each, on columns that differ on a block: the event of (c) has chance exactly `|F|^-s`, which is
the bound at `mn = 2`. -/
theorem twoColumns :
    ∀ (F K B : Type) [Field F] [Fintype F] [AddCommGroup K] [Module F K] [Fintype B] (s : ℕ)
      (T : Fin 2 → Fin 1 → Tree F K F B s), (∀ h t, (T h t).e = .id) → (∃ b, (T 0 0).x (.inl b) ≠ (T 1 0).x (.inl b)) →
      chance (unif (Fin s → B → F)) (fun ω => ¬ ∀ y, ∃ v, comb ω v = y ∧ ∀ h, Binds (T h) ω v) =
        1 / (Fintype.card F : ℝ≥0∞) ^ s := by
  intro F K B _ _ _ _ _ s T hT ⟨b, hb⟩
  refine le_antisymm ((noReference F K B 2 1 s T hT).1.trans (by simp))
    ((chance_block (fun p => (T 0 0).x p - (T 1 0).x p) (sub_ne_zero.2 hb)).ge.trans (chance_mono _ fun ω h all => ?_))
  obtain ⟨v, hv, hB⟩ := all (comb ω (T 0 0).x)
  have e0 : (T 0 0).Encodes v := ((hB 0).1 0).1 fun r => by rw [hT, hv]; rfl
  have e1 : (T 1 0).Encodes v := ((hB 1).1 0).1 fun r => by
    have := h r
    rw [comb_sub, sub_eq_zero] at this
    rw [hT, hv, ← this]; rfl
  exact hb (by rw [e0, e1, hT, hT])

set_option exponentiation.threshold 600 in
/-- At `q = 8380417` with seven rows: (b) is at most `2^-156` for up to 27 trees, (c) at most `2^-143` for 27 trees at each of 24
verifiers, and (e) at most `2^-505` for 22 trees. -/
theorem atQ :
    ∀ (B : Type) [Fintype B],
      (∀ (V : Type) [AddCommGroup V] [Module Fq V] (m : ℕ) (T : Fin m → Tree Fq Fq V B 7) (v : B ⊕ Fin 7 → V), m ≤ 27 →
        chance (unif (Fin 7 → B → Fq)) (fun ω => ¬ Binds T ω v) ≤ 1 / 2 ^ 156) ∧
      (∀ T : Fin 24 → Fin 27 → Tree Fq Fq Fq B 7, (∀ h t, (T h t).e = .id) →
        chance (unif (Fin 7 → B → Fq)) (fun ω => ¬ ∀ y, ∃ v, comb ω v = y ∧ ∀ h, Binds (T h) ω v) ≤ 1 / 2 ^ 143) ∧
      ∀ (V : Type) [AddCommGroup V] [Module Fq V] (T : Fin 22 → Tree Fq Fq V B 7) (v : B ⊕ Fin 7 → V)
        (ω ω' : Fin 7 → B → Fq) (y' : Fin 7 → V) (d : Fin 22 → Fq) (r : Fin 7) (b : B), (∀ t, (T t).Encodes v) →
        ω r b ≠ ω' r b → chance (unif (Fin 22 → Fq)) (fun u => ∀ t,
          ((T t).fresh b (u t)).Passes ω' y' (comb ω ((T t).fresh b (u t)).M) (d t)) ≤ 1 / 2 ^ 505 := by
  intro B _
  refine ⟨fun V _ _ m T v hm => (reference Fq Fq V B m 7 T v).trans ?_,
    fun T hT => (noReference Fq Fq B 24 27 7 T hT).1.trans ?_,
    fun V _ _ T v ω ω' y' d r b hT hω => ((splitViews Fq Fq V B 22 7 T v ω y' d hT).1 ω' r b hω).trans ?_⟩
  · rw [card_pow]
    exact_mod_cast div_le_inv (a := m) (b := q ^ 7) (c := 2 ^ 156) (by positivity)
      ((Nat.mul_le_mul_right _ hm).trans (by norm_num [q]))
  · rw [card_pow, Nat.choose_two_right]
    exact_mod_cast div_le_inv (a := 27 * 24 * (27 * 24 - 1) / 2) (b := q ^ 7) (c := 2 ^ 143) (by positivity) (by norm_num [q])
  · rw [card_pow]
    exact_mod_cast div_le_inv (a := 1) (b := q ^ 22) (c := 2 ^ 505) (by positivity) (by norm_num [q])

/-- At `q = 8380417` with seven rows, 22 trees on blocks of five residues, any forms and any reference on one block or more: some
columns and tags give the event of (b) a chance of at least `q^-7`. -/
theorem atQ_met :
    ∀ (B : Type) [Fintype B] [Nonempty B] (e : Fin 22 → (Fin 5 → Fq) →ₗ[Fq] Fq) (v : B ⊕ Fin 7 → Fin 5 → Fq),
      ∃ T : Fin 22 → Tree Fq Fq (Fin 5 → Fq) B 7, (∀ t, (T t).e = e t) ∧
        1 / (q : ℝ≥0∞) ^ 7 ≤ chance (unif (Fin 7 → B → Fq)) fun ω => ¬ Binds T ω v := by
  intro B _ ⟨b⟩ e v
  let T : Fin 22 → Tree Fq Fq (Fin 5 → Fq) B 7 := fun t => ⟨e t, fun p => e t (v p) + 1, 0⟩
  have hb : (T 0).x (.inl b) ≠ (T 0).e (v (.inl b)) := by simp [T]
  have fit := ((offBlock Fq Fq _ B 7 (T 0) v).1 ⟨b, hb⟩).1
  rw [ZMod.card] at fit
  exact ⟨T, fun _ => rfl, fit.ge.trans (chance_mono _ fun ω h => not_binds 0 h fun h' => hb (h' _))⟩

/-- Control for (b): false blocks `x` stand before the weights, and only the mask places of the columns come after them. Then
the check does not bind, with certainty. -/
theorem lateMasks :
    ∀ (B : Type) [Fintype B] (v : B ⊕ Fin 7 → Fq) (x : B → Fq), (∃ b, x b ≠ v (.inl b)) →
      ∃ μ : (Fin 7 → B → Fq) → Fin 7 → Fq, ∀ M : Fin 18 → B ⊕ Fin 7 → Fq, chance (unif (Fin 7 → B → Fq))
        (fun ω => ¬ Binds (fun t => (⟨.id, Sum.elim x (μ ω), M t⟩ : Tree Fq Fq Fq B 7)) ω v) = 1 := by
  intro B _ v x ⟨b, hb⟩
  refine ⟨fun ω r => comb ω v r - ∑ c, ω r c • x c, fun M => chance_true _ fun ω => not_binds 0 (fun r => ?_) fun h => hb (h (.inl b))⟩
  exact sub_add_cancel _ _

/-- Control for (b): with eight blocks under seven rows and true mask places, blocks that come after the weights leave the
reference unseen, with certainty. -/
theorem lateBlocks :
    ∀ v : Fin 8 ⊕ Fin 7 → Fq, ∃ x : (Fin 7 → Fin 8 → Fq) → Fin 8 → Fq, ∀ M : Fin 18 → Fin 8 ⊕ Fin 7 → Fq,
      chance (unif (Fin 7 → Fin 8 → Fq)) (fun ω =>
        ¬ Binds (fun t => (⟨.id, Sum.elim (x ω) fun r => v (.inr r), M t⟩ : Tree Fq Fq Fq (Fin 8) 7)) ω v) = 1 := by
  intro v
  have ker : ∀ ω : Fin 7 → Fin 8 → Fq, ∃ z : Fin 8 → Fq, z ≠ 0 ∧ ∀ r, ∑ c, ω r c • z c = 0 := fun ω => by
    obtain ⟨z, hz, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := (Matrix.of ω).mulVecLin) (by simp))
    exact ⟨z, h0, fun r => congrFun (LinearMap.mem_ker.1 hz) r⟩
  choose z hz h0 using ker
  refine ⟨fun ω c => v (.inl c) + z ω c, fun M => chance_true _ fun ω => not_binds 0 (fun r => ?_) fun h => hz ω ?_⟩
  · show v (.inr r) + ∑ c, ω r c • (v (.inl c) + z ω c) = v (.inr r) + ∑ c, ω r c • v (.inl c)
    simp only [smul_add, Finset.sum_add_distrib, h0, add_zero]
  · exact funext fun c => add_eq_left.1 (h (.inl c))

/-- Control for (b): the trees stand first, all on the column `x`, and the reference has other blocks `z`. If its mask blocks
come after the weights, the check does not bind, with certainty. -/
theorem lateReference :
    ∀ (B : Type) [Fintype B] (x : B ⊕ Fin 7 → Fq) (z : B → Fq), (∃ b, x (.inl b) ≠ z b) →
      ∃ μ : (Fin 7 → B → Fq) → Fin 7 → Fq, ∀ M : Fin 18 → B ⊕ Fin 7 → Fq, chance (unif (Fin 7 → B → Fq))
        (fun ω => ¬ Binds (fun t => (⟨.id, x, M t⟩ : Tree Fq Fq Fq B 7)) ω (Sum.elim z (μ ω))) = 1 := by
  intro B _ x z ⟨b, hb⟩
  refine ⟨fun ω r => comb ω x r - ∑ c, ω r c • z c, fun M => chance_true _ fun ω => not_binds 0 (fun r => ?_) fun h => hb (h (.inl b))⟩
  exact (sub_add_cancel _ _).symm

/-- Control for (c): two verifiers hold columns on two different vectors, and each is shown values of its own. Under all weights
all columns fit and pass for all digits, and no one vector is encoded at both. -/
theorem ownValues :
    ∀ (B : Type) [Fintype B] (x : Fin 2 → B ⊕ Fin 7 → Fq) (T : Fin 2 → Fin 18 → Tree Fq Fq Fq B 7), x 0 ≠ x 1 →
      (∀ h t, (T h t).e = .id ∧ (T h t).x = x h) →
      (∀ ω h t, (T h t).Fits ω (comb ω (x h)) ∧ ∀ d, (T h t).Passes ω (comb ω (x h)) (comb ω (T h t).M) d) ∧
      ¬ ∃ v, ∀ h t, (T h t).Encodes v := by
  intro B _ x T hx hT
  have enc : ∀ h t v, (T h t).Encodes v ↔ x h = v := fun h t v => by
    rw [Tree.Encodes, (hT h t).1, (hT h t).2, funext_iff]; rfl
  exact ⟨fun ω h t => ⟨((enc h t _).2 rfl).fits ω, fun d => complete _ _ _ _ _ _ _ ω d ((enc h t _).2 rfl)⟩,
    fun ⟨v, hv⟩ => hx (((enc 0 0 v).1 (hv 0 0)).trans ((enc 1 0 v).1 (hv 1 0)).symm)⟩

/-- Control for (d): values are shown on two lists of weights under one set of masks. If the lists differ on block `b`, a test
tells the blocks `x` from the same blocks with another value at `b`, with chances 1 and 0. -/
theorem twoLists :
    ∀ (B : Type) [Fintype B] (ω ω' : Fin 7 → B → Fq) (r : Fin 7) (b : B) (x : B → Fq) (a : Fq), ω r b ≠ ω' r b → a ≠ x b →
      ∃ test : (Fin 7 → Fq) × (Fin 7 → Fq) → Prop,
        chance ((unif (Fin 7 → Fq)).map fun μ => (comb ω (Sum.elim x μ), comb ω' (Sum.elim x μ))) test = 1 ∧
        chance ((unif (Fin 7 → Fq)).map fun μ =>
          (comb ω (Sum.elim (Function.update x b a) μ), comb ω' (Sum.elim (Function.update x b a) μ))) test = 0 := by
  intro B _ ω ω' r b x a hω ha
  have gap : ∀ μ, comb ω (Sum.elim x μ) r - comb ω' (Sum.elim x μ) r = ∑ c, ω r c • x c - ∑ c, ω' r c • x c := fun μ =>
    add_sub_add_left_eq_sub _ _ _
  refine ⟨fun y => y.1 r - y.2 r = ∑ c, ω r c • x c - ∑ c, ω' r c • x c, ?_, ?_⟩ <;>
    rw [chance_eq, mean_map, ← chance_eq]
  · exact chance_true _ gap
  · refine chance_false _ fun μ h => ?_
    rw [← gap μ] at h
    simp only [← Sum.update_elim_inl, comb_update, Sum.elim_inl, smul_eq_mul] at h
    exact mul_ne_zero (sub_ne_zero.2 hω) (sub_ne_zero.2 ha) (by linear_combination h)

/-- The bound of (e) is met: if the weights differ in one row alone and the other rows hold the true values, all trees pass with
chance exactly `|K|^-m`. -/
theorem splitMet :
    ∀ (F K V B : Type) [Field F] [AddCommGroup K] [Module F K] [Fintype K] [AddCommGroup V] [Module F V] [Fintype B] (m s : ℕ)
      (T : Fin m → Tree F K V B s) (v : B ⊕ Fin s → V) (ω ω' : Fin s → B → F) (y' : Fin s → V) (d : Fin m → K) (r : Fin s) (b : B),
      (∀ t, (T t).Encodes v) → ω r b ≠ ω' r b → (∀ r', r' ≠ r → ω' r' = ω r' ∧ y' r' = comb ω v r') →
      chance (unif (Fin m → K)) (fun u => ∀ t,
        ((T t).fresh b (u t)).Passes ω' y' (comb ω ((T t).fresh b (u t)).M) (d t)) = 1 / (Fintype.card K : ℝ≥0∞) ^ m := by
  intro F K V B _ _ _ _ _ _ _ m s T v ω ω' y' d r b hT hω hr
  have one := chance_single fun t => (T t).M (.inl b) + (ω r b - ω' r b)⁻¹ •
    ((T t).gap ω' y' r • d t - (comb ω (T t).M r - comb ω' (T t).M r))
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at one
  refine le_antisymm ((splitViews F K V B m s T v ω y' d hT).1 ω' r b hω) (one.ge.trans (chance_mono _ fun u h t => ?_))
  refine (split_row _ ω ω' y' _ _ b).2 fun r' => ?_
  by_cases e : r' = r
  · rw [e, h, add_sub_cancel_left, smul_inv_smul₀ (sub_ne_zero.2 hω)]
  · obtain ⟨h1, h2⟩ := hr r' e
    have h3 : (T t).gap ω' y' r' = 0 := by rw [Tree.gap, h2, ← (hT t).fits ω r', comb, comb, h1, sub_self]
    rw [h3, comb, comb, h1]; simp

/-- Control for (e): the weights differ only on a block `b'` whose keys are zero, and the values are true. Then all trees pass with
certainty, whatever the fresh tags on another block `b` are. -/
theorem otherBlock :
    ∀ (F K V B : Type) [Field F] [AddCommGroup K] [Module F K] [Fintype K] [AddCommGroup V] [Module F V] [Fintype B] (m s : ℕ)
      (T : Fin m → Tree F K V B s) (v : B ⊕ Fin s → V) (ω ω' : Fin s → B → F) (d : Fin m → K) (b b' : B),
      (∀ t, (T t).Encodes v) → b' ≠ b → (∀ r c, c ≠ b' → ω r c = ω' r c) → (∀ t, (T t).key (d t) (.inl b') = 0) →
      chance (unif (Fin m → K)) (fun u => ∀ t,
        ((T t).fresh b (u t)).Passes ω' (comb ω v) (comb ω ((T t).fresh b (u t)).M) (d t)) = 1 := by
  intro F K V B _ _ _ _ _ _ _ m s T v ω ω' d b b' hT hb hω hk
  refine chance_true _ fun u t r => (complete F K V B s ((T t).fresh b (u t)) v ω (d t) (hT t) r).trans ?_
  refine congrArg (· + _) (congrArg (_ + ·) (Finset.sum_congr rfl fun c _ => ?_))
  by_cases e : c = b'
  · have : ((T t).fresh b (u t)).key (d t) (.inl b') = 0 := by
      rw [← hk t]
      exact congrArg (· - _) (Function.update_of_ne (Sum.inl_injective.ne hb) _ _)
    rw [e, this, smul_zero, smul_zero]
  · rw [hω r c e]

/-- The control `otherBlock` at `q = 8380417`, with seven rows, 22 trees on blocks of five residues, any forms, values and digits:
some honest trees and two different lists of weights pass with certainty over fresh tags on block 0. -/
theorem otherBlock_met :
    ∀ (e : Fin 22 → (Fin 5 → Fq) →ₗ[Fq] Fq) (v : Fin 2 ⊕ Fin 7 → Fin 5 → Fq) (d : Fin 22 → Fq),
      ∃ (T : Fin 22 → Tree Fq Fq (Fin 5 → Fq) (Fin 2) 7) (ω ω' : Fin 7 → Fin 2 → Fq),
        (∀ t, (T t).e = e t ∧ (T t).Encodes v) ∧ ω ≠ ω' ∧ chance (unif (Fin 22 → Fq)) (fun u => ∀ t,
          ((T t).fresh 0 (u t)).Passes ω' (comb ω v) (comb ω ((T t).fresh 0 (u t)).M) (d t)) = 1 := by
  intro e v d
  refine ⟨fun t => ⟨e t, fun p => e t (v p), fun p => e t (v p) • d t⟩, 0, fun _ => Pi.single 1 1, fun t => ⟨rfl, fun _ => rfl⟩,
    fun h => by simpa using congrFun (congrFun h 0) 1,
    otherBlock _ _ _ _ _ _ _ v _ _ d 0 1 (fun _ _ => rfl) (by decide) (fun r c hc => ?_) fun t => sub_self _⟩
  simp [Pi.single_eq_of_ne hc]

end LastingTransfers.Witness
