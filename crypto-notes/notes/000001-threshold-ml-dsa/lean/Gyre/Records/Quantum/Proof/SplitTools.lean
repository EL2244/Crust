import Gyre.Keyed.Quantum.Proof.SplitTools
import Gyre.Keyed.Proof.SplitLate
/-! # Families of random oracles may be fixed one after the other, and guesses of secrets that are not yet read -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Classical Function Prog Finset
open Gyre.Keyed (mean_piecewise)
open Gyre.Keyed.Typed.Lifted (Route fixF spot)
open scoped ENNReal
variable {I I' X X' F Q α β σ τ ι K : Type} {O : I → Type} {O' : I' → Type} {Y : X → Type} {Y' : X' → Type} {V : F → Type} {R : Q → Type}

theorem relabel_off (ν : (y : I) → PMF (O y)) (μ : (x : X) → PMF (Y x)) (e : (y : I) → (x : X) × (Y x → O y)) (he : Injective fun y => (e y).1)
    (hm : ∀ y, (μ (e y).1).map (e y).2 = ν y) (c : Prog I O α) :
    lazy ν c (fun _ => none) = lazy μ (c.via fun y => (e y).2 <$> call (e y).1) fun _ => none := by
  rw [← relabelled _ _ _ _ _ ν μ _ (fun y => (e y).2) c he hm]
  have := serve_still (fun y => (e y).2 <$> call (R := Y) (e y).1) c ()
  simp only [Functor.map_map] at this
  rw [this, Functor.map_map]
  exact congrArg (lazy μ · _) (id_map _)
/-- A bound that holds at each value of one family holds when that family is drawn. -/
theorem fix_le [∀ z, Countable (V z)] (μ : (x : X) → PMF (Y x)) (μ' : (x : X') → PMF (Y' x)) (κ : (z : F) → PMF (V z))
    (c : Prog (X ⊕ F) (Two Y V) α) (c' : Prog (X' ⊕ F) (Two Y' V) β) (φ : α → ℝ≥0∞) (φ' : β → ℝ≥0∞)
    (h : ∀ g, mean (lazy μ (c.via (fixF g)) fun _ => none) φ ≤ mean (lazy μ' (c'.via (fixF g)) fun _ => none) φ') :
    mean (lazy (Gyre.Late.both μ κ) c fun _ => none) φ ≤ mean (lazy (Gyre.Late.both μ' κ) c' fun _ => none) φ' := by
  have outer {X α : Type} {Y : X → Type} (μ : (x : X) → PMF (Y x)) (c : Prog (X ⊕ F) (Two Y V) α) (φ : α → ℝ≥0∞) :
      mean (lazy (Gyre.Late.both μ κ) c fun _ => none) φ =
        mean (lazy κ (c.serve (Gyre.Late.drawing (ro μ)) fun _ => none) fun _ => none) fun r => φ r.1 := by
    rw [← Gyre.Late.aside_lazy, ← mean_map _ Prod.fst, ← Gyre.Late.Chain.lazy_ro, aside, moved]
    congr 2 <;> funext x <;> rcases x with _ | _ <;> rfl
  have inner {X α : Type} {Y : X → Type} (μ : (x : X) → PMF (Y x)) (c : Prog (X ⊕ F) (Two Y V) α) (φ : α → ℝ≥0∞) (g) :
      mean (fixed g (c.serve (Gyre.Late.drawing (ro μ)) fun _ => none)) (fun r => φ r.1) = mean (lazy μ (c.via (fixF g)) fun _ => none) φ := by
    rw [Gyre.Late.fixed_drawing, Gyre.Late.Chain.lazy_ro, mean_map, lawWith_via]
    congr 2; funext x t
    rcases x with x | z
    exacts [(lawWith_call ..).symm, rfl]
  rw [outer, outer]
  exact Gyre.Late.averaged' κ _ _ _ _ fun g => by rw [inner, inner]; exact h g
/-- Two families of oracles that hold the same third family. -/
theorem split_le [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (ν : (y : I) → PMF (O y)) (μ : (x : X) → PMF (Y x)) (e : Route O Y V)
    (he : Injective fun y => (e y).1) (hm : ∀ y, Gyre.Keyed.Typed.Lifted.Fair μ (e y) (ν y))
    (ν' : (y : I') → PMF (O' y)) (μ' : (x : X') → PMF (Y' x)) (e' : Route O' Y' V)
    (he' : Injective fun y => (e' y).1) (hm' : ∀ y, Gyre.Keyed.Typed.Lifted.Fair μ' (e' y) (ν' y))
    (c : Prog I O α) (c' : Prog I' O' β) (φ : α → ℝ≥0∞) (φ' : β → ℝ≥0∞)
    (h : ∀ g, mean (lazy μ (c.via (e.read g)) fun _ => none) φ ≤ mean (lazy μ' (c'.via (e'.read g)) fun _ => none) φ') :
    mean (lazy ν c fun _ => none) φ ≤ mean (lazy ν' c' fun _ => none) φ' := by
  rw [relabel_off ν _ e he hm, relabel_off ν' _ e' he' hm']
  refine fix_le _ _ _ _ _ _ _ fun g => ?_
  simp only [via_via, via_map, via_call]
  exact h g
/-- Reads after the end change no test of the result. -/
theorem lazy_tail (ν : (y : I) → PMF (O y)) (c : Prog I O α) (d : α → Prog I O β) (φ : α → ℝ≥0∞) (T) :
    mean (lazy ν (c >>= fun a => (a, ·) <$> d a) T) (fun r => φ r.1) = mean (lazy ν c T) φ := by
  simp only [Gyre.Late.Chain.lazy_ro, mean_map, mean_lawWith_seq, mean_lawWith_map, mean_const]
theorem serve_same_abs {Q' : Type} {R' : Q' → Type} (f : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, (h' x (f s)).Same ((fun r => (r.1, f r.2)) <$> h x s)) (c : Prog Q R α) (s : σ) :
    (c.serve h' (f s)).Same ((fun r => (r.1, f r.2)) <$> c.serve h s) := by
  induction c using Prog.induction_do generalizing s with
  | hp a => exact .refl _
  | hs β q k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind]; exact .right _ fun a => ih a s
  | hc x k ih =>
    simp only [serve_seq, serve_call, _root_.map_bind]
    refine ((e x s).left _).trans ?_
    rw [bind_map_left]; exact .right _ fun r => ih r.1 r.2
theorem unif_any {γ : Type} {i i' : Fintype γ} {n n' : Nonempty γ} {f g : γ → ℝ≥0∞} (h : ∀ a, f a = g a) :
    mean (@unif γ i n) f = mean (@unif γ i' n') g := by rw [Subsingleton.elim i i', funext h]

section Secrets
variable [Nonempty K]
/-- The host reads the secrets only at places that the state after its answer shows. The count `N` of hits grows by `ε` in the mean over the
secrets that are not shown, for each marked call. -/
theorem guess_le [Fintype (ι → K)] (h : (ι → K) → (x : Q) → σ → PMF (R x × σ)) (S : σ → Set ι) (N : σ → (ι → K) → ℝ≥0∞) (o : Q → Bool) (ε : ℝ≥0∞)
    (keep : ∀ κ x s, ∀ r ∈ (h κ x s).support, S s ⊆ S r.2 ∧ ∀ a, mean (unif (ι → K)) (fun b => N r.2 ((S r.2).piecewise a b)) ≤
      mean (unif (ι → K)) (fun b => N s ((S r.2).piecewise a b)) + (o x).toNat * ε)
    (reads : ∀ κ κ' x s r, (∀ i ∈ S r.2, κ i = κ' i) → h κ x s r = h κ' x s r)
    (c : Prog Q R α) (n : ℕ) (hc : Law.Calls o c n) (s : σ) (κ₀ : ι → K) :
    mean (unif (ι → K)) (fun κ => mean (lawWith (h ((S s).piecewise κ₀ κ)) c s) fun r => N r.2 ((S s).piecewise κ₀ κ)) ≤
      mean (unif (ι → K)) (fun κ => N s ((S s).piecewise κ₀ κ)) + n * ε := by
  induction c generalizing s κ₀ n with
  | ret a => simp [lawWith]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact mean_le _ fun b hb => ih b n (hc b hb) s κ₀
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    let W (κ : ι → K) := (S s).piecewise κ₀ κ
    let G (κ : ι → K) (r : R x × σ) := mean (lawWith (h κ) (k r.1) r.2) fun r => N r.2 κ
    have key (r : R x × σ) : mean (unif (ι → K)) (fun κ => h (W κ) x s r * G (W κ) r) ≤
        mean (unif (ι → K)) fun κ => h (W κ) x s r * (N s (W κ) + n * ε) := by
      by_cases hr : ∃ κ, r ∈ (h κ x s).support
      · obtain ⟨κ, hr⟩ := hr
        obtain ⟨sub, grow⟩ := keep κ x s r hr
        rw [mean_piecewise (S r.2), mean_piecewise (S r.2) fun κ => h (W κ) x s r * _]
        refine mean_mono _ fun a _ => ?_
        have e (b : ι → K) : W ((S r.2).piecewise a b) = (S r.2).piecewise (W a) b := by
          ext i
          by_cases h1 : i ∈ S s
          · simp [W, h1, sub h1]
          · by_cases h2 : i ∈ S r.2 <;> simp [W, h1, h2]
        have e' (b : ι → K) : h ((S r.2).piecewise (W a) b) x s r = h (W a) x s r := reads _ _ x s r fun i hi => by simp [hi]
        simp only [e, e', mean_mul, mean_add, mean_const]
        gcongr
        refine (ih r.1 _ (hc.2 r.1) r.2 (W a)).trans ((add_le_add (grow _) le_rfl).trans_eq ?_)
        rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hc.1]
      · refine mean_mono _ fun κ _ => ?_
        have : h (W κ) x s r = 0 := by
          by_contra h0
          exact hr ⟨_, (PMF.mem_support_iff _ _).2 h0⟩
        simp [this]
    show mean _ (fun κ => mean (h (W κ) x s) (G (W κ))) ≤ _
    calc _ = ∑' r, mean (unif (ι → K)) fun κ => h (W κ) x s r * G (W κ) r := by
          simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
      _ ≤ ∑' r, mean (unif (ι → K)) fun κ => h (W κ) x s r * (N s (W κ) + n * ε) := ENNReal.tsum_le_tsum key
      _ = mean (unif (ι → K)) fun κ => mean (h (W κ) x s) fun _ => N s (W κ) + n * ε := by
          simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
      _ = _ := by simp only [mean_const, mean_add]; rfl
variable [Fintype K]
theorem resample' [Fintype ι] {i₀ : Fintype (ι → K)} (i : ι) (f : (ι → K) → ℝ≥0∞) :
    mean (@unif (ι → K) i₀ _) f = mean (unif K) fun v => mean (@unif (ι → K) i₀ _) fun g => f (update g i v) := by
  convert Gyre.Late.Chain.resample (V := fun _ : ι => K) i f
/-- A test that at most `m` values of one place pass, in a row that is not fixed. -/
theorem site_le {J : Type} [Fintype ι] [Fintype J] {i₀ : Fintype (ι → J → K)} (S : Set ι) (a : ι → J → K) {s : ι} (hs : s ∉ S) (j : J)
    (P : (ι → J → K) → Prop) (m : ℕ) (h : ∀ v : ι → J → K, {k | P (update v s (update (v s) j k))}.encard ≤ m) :
    mean (@unif (ι → J → K) i₀ _) (fun b => ind (P (S.piecewise a b))) ≤ m / Fintype.card K := by
  rw [resample' s, mean_comm]
  refine mean_le _ fun b _ => ?_
  rw [resample' j, mean_comm]
  refine mean_le _ fun v _ => ?_
  refine le_trans (le_of_eq (congrArg _ (funext fun k => congrArg ind ?_))) (mean_unif_set _ m (h (update (S.piecewise a b) s v)))
  rw [Set.mem_setOf, update_self, update_idem]
  refine congrArg P (funext fun i => ?_)
  by_cases e : i = s
  · subst e; simp [hs]
  · by_cases c : i ∈ S <;> simp [e, c]
/-- Uniform values at distinct places are uniform. -/
theorem mean_unif_comp {J : Type} [Fintype (ι → K)] [Fintype (J → K)] {e : J → ι} (he : Injective e) (f : (J → K) → ℝ≥0∞) :
    mean (unif (ι → K)) (fun w => f (w ∘ e)) = mean (unif (J → K)) f := by
  have := mean_unif_equiv (Involutive.toPerm (fun y : (ι → K) × (J → K) => (extend e y.2 y.1, y.1 ∘ e)) fun y => by
    refine Prod.ext (funext fun i => ?_) (extend_comp he _ _)
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi; exact he.extend_apply ..
    · exact (extend_apply' _ _ _ hi).trans (extend_apply' _ _ _ hi)) fun y => f y.2
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa [Involutive.toPerm] using this
/-- The chance that some value of a family of random functions has `m` preimages. -/
theorem load_le {B : Type} [Fintype B] {i₀ : Fintype (B × K → K)} (m : ℕ) :
    mean (@unif (B × K → K) i₀ _) (fun g => ind (∃ b v, (m : ℕ∞) ≤ {k | g (b, k) = v}.encard)) ≤ Fintype.card B * Fintype.card K / m.factorial := by
  have one (b : B) (v : K) (S : Finset K) : mean (@unif (B × K → K) i₀ _) (fun g => ind (∀ k ∈ S, g (b, k) = v)) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ ^ #S := by
    induction S using Finset.induction_on with
    | empty => simpa using mean_ind_le_one _ _
    | insert k S hk ih =>
      rw [resample' (b, k), card_insert_of_notMem hk, pow_succ']
      refine (mean_mono _ (g' := fun w => ind (w ∈ ({v} : Set K)) * (Fintype.card K : ℝ≥0∞)⁻¹ ^ #S) fun w _ => ?_).trans ?_
      · by_cases e : w = v
        · rw [ind_pos (show w ∈ ({v} : Set K) from e), one_mul]
          refine le_trans (mean_ind_mono _ fun g _ hg k' hk' => ?_) ih
          simpa [update_apply, show k' ≠ k from fun u => hk (u ▸ hk')] using hg k' (mem_insert_of_mem hk')
        · exact mean_le _ fun g _ => (ind_neg fun hg => e (by simpa using hg k (mem_insert_self _ _))).trans_le zero_le
      · simp only [mul_comm (ind _), mean_mul]
        rw [mul_comm]; gcongr
        simpa using mean_unif_set ({v} : Set K) 1 (by simp)
  have c0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by simp
  calc _ ≤ mean (@unif (B × K → K) i₀ _) fun g => ind (∃ y ∈ (univ : Finset (B × K)) ×ˢ powersetCard m univ, ∀ k ∈ y.2, g (y.1.1, k) = y.1.2) :=
        mean_ind_mono _ fun g _ ⟨b, v, h⟩ => by
          rw [show {k | g (b, k) = v} = ((univ.filter fun k => g (b, k) = v : Finset K) : Set K) by simp, Set.encard_coe_eq_coe_finsetCard] at h
          obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq (Nat.cast_le.1 h)
          exact ⟨((b, v), S), by simp, fun k hk => (mem_filter.1 (hS hk)).2⟩
    _ ≤ ∑ _y ∈ (univ : Finset (B × K)) ×ˢ powersetCard m (univ : Finset K), (Fintype.card K : ℝ≥0∞)⁻¹ ^ m :=
        (mean_ind_exists_le _ _ _).trans (sum_le_sum fun y hy => (one ..).trans_eq (by rw [(mem_powersetCard.1 (mem_product.1 hy).2).2]))
    _ ≤ _ := by
        rw [sum_const, card_product, card_powersetCard, card_univ, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul,
          mul_assoc, div_eq_mul_inv]
        gcongr
        rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_le_iff (pow_ne_zero _ c0) (by finiteness), ← ENNReal.div_eq_inv_mul,
          ENNReal.le_div_iff_mul_le (.inl (by simp [Nat.factorial_ne_zero])) (.inl (by finiteness))]
        exact_mod_cast (Nat.mul_comm ..).trans_le ((Nat.descFactorial_eq_factorial_mul_choose ..).symm.trans_le (Nat.descFactorial_le_pow ..))
end Secrets
end Gyre.Records.Typed.Lifted
