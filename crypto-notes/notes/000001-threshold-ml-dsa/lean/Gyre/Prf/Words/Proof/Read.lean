import Gyre.Prf.Words.Statement.Read
import Gyre.Prf.Main
import Quantum.Lift.Proof.Cells
/-! # Values read from uniform words are close to uniform -/
noncomputable section
namespace Gyre.Prf.Words
open Common Classical Finset Quantum Gyre.Keyed Gyre.Keyed.Typed Gyre.Keyed.Typed.Lifted
open Gyre.Engine (Setup Party Ext)
open Quantum.Cells (Near)
open scoped BigOperators

section
variable {A V V' ι N : Type} [Fintype A] [Nonempty A] [Fintype V] [Nonempty V] [Fintype V'] [Nonempty V'] [Fintype ι] [Fintype N] {δ δ' : ℝ}
omit [Fintype V] [Nonempty V] in
theorem mass (f : A → V) (v : V) [DecidablePred fun a => f a = v] : ((unif A).map f v).toReal = #{a | f a = v} / Fintype.card A := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp), Finset.card_filter, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : f a = v
  · simp [h]
  · simp [h, Ne.symm h]
theorem flat (v : V) : (unif V v).toReal = 1 / Fintype.card V := by simp
omit [Fintype V] [Nonempty V] in
theorem weaker {ν ν' : PMF V} (h : Near ν ν' δ) (le : δ ≤ δ') : Near ν ν' δ' :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right le ENNReal.toReal_nonneg)
theorem renamed {f : A → V} (σ : V ≃ V') (h : Near (unif V) ((unif A).map f) δ) : Near (unif V') ((unif A).map fun a => σ (f a)) δ := fun v => by
  have := h (σ.symm v)
  simp only [mass, flat, Fintype.card_congr σ, Equiv.eq_symm_apply] at this ⊢
  exact this
theorem before {A' : Type} [Fintype A'] [Nonempty A'] {f : A → V} (σ : A' ≃ A) (h : Near (unif V) ((unif A).map f) δ) :
    Near (unif V) ((unif A').map fun a => f (σ a)) δ := by
  rwa [show (unif A').map (fun a => f (σ a)) = (unif A).map f from by rw [← unif_map_equiv σ, PMF.map_comp]; rfl]
theorem exact (B M : ℕ) [NeZero B] [NeZero M] (h : M ∣ B) : Near (unif (Fin M)) ((unif (Fin B)).map fun x : Fin B => Fin.ofNat M x) 0 := fun v => by
  obtain ⟨c, rfl⟩ := h
  have e : #{x : Fin (M * c) | Fin.ofNat M x = v} = c := by
    have := Cells.count_mod (M * c) M v (NeZero.pos M) v.2
    rw [Nat.mul_mod_right, if_neg (Nat.not_lt_zero _), Nat.mul_div_cancel_left _ (NeZero.pos M), add_zero] at this
    refine Eq.trans ?_ this; congr 1; ext x; simp [Fin.ext_iff]
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (NeZero.ne (M * c)))
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [mass, flat, e, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, zero_mul, abs_nonpos_iff]
  field_simp
  simp
omit [Fintype ι] in
theorem product (s : Finset ι) (a : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (h : ∀ i, |a i - c| ≤ δ * c) :
    |∏ i ∈ s, a i - c ^ #s| ≤ ((1 + δ) ^ #s - 1) * c ^ #s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ, pow_succ]
    have e : a i * ∏ j ∈ s, a j - c ^ #s * c = (a i - c) * (∏ j ∈ s, a j - c ^ #s) + (a i - c) * c ^ #s + c * (∏ j ∈ s, a j - c ^ #s) := by ring
    rw [e]
    have p : 0 ≤ c ^ #s := by positivity
    have one : 0 ≤ (1 + δ) ^ #s - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
    calc _ ≤ |a i - c| * |∏ j ∈ s, a j - c ^ #s| + |a i - c| * c ^ #s + c * |∏ j ∈ s, a j - c ^ #s| := by
          refine (abs_add_three _ _ _).trans (le_of_eq ?_); simp [abs_mul, abs_of_nonneg hc, abs_of_nonneg p]
      _ ≤ (δ * c) * (((1 + δ) ^ #s - 1) * c ^ #s) + (δ * c) * c ^ #s + c * (((1 + δ) ^ #s - 1) * c ^ #s) := by gcongr <;> exact h i
      _ = _ := by ring
/-- Places that read different words are independent. -/
theorem spread [DecidableEq ι] [DecidableEq N] (j : ι → N) (hj : Function.Injective j) {m : A → V} (hδ : 0 ≤ δ) (h : Near (unif V) ((unif A).map m) δ) :
    Near (unif (ι → V)) ((unif (N → A)).map fun w i => m (w (j i))) ((1 + δ) ^ Fintype.card ι - 1) := fun v => by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ({w | (fun i => m (w (j i))) = v} : Finset (N → A)) = Fintype.piFinset fun n => ({a | ∀ i, j i = n → m a = v i} : Finset A) := by
    ext w; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    exact ⟨fun h a i e => e ▸ h i, fun h i => h _ i rfl⟩
  have f : ((unif (N → A)).map (fun w i => m (w (j i))) v).toReal = ∏ i, ((unif A).map m (v i)).toReal := by
    rw [mass, e, Fintype.card_piFinset, Fintype.card_fun, Nat.cast_prod, Nat.cast_pow, ← card_univ (α := N), ← prod_const, ← prod_div_distrib,
      ← prod_subset (subset_univ (univ.image j)) fun n _ hn => ?_, prod_image hj.injOn]
    · exact prod_congr rfl fun i _ => by rw [mass]; simp [hj.eq_iff]
    · rw [filter_true_of_mem fun a _ i hi => (hn (mem_image.2 ⟨i, mem_univ _, hi⟩)).elim, card_univ, div_self hA]
  have := product univ (fun i => ((unif A).map m (v i)).toReal) (1 / Fintype.card V) (by positivity) hδ fun i => by
    have := h (v i); rwa [flat] at this
  rwa [f, flat, Fintype.card_fun, Nat.cast_pow, ← one_div_pow, ← card_univ (α := ι)]
theorem single [DecidableEq N] (n : N) {m : A → V} (hδ : 0 ≤ δ) (h : Near (unif V) ((unif A).map m) δ) : Near (unif V) ((unif (N → A)).map fun w => m (w n)) δ := by
  have := renamed (Equiv.funUnique Unit V) (spread (fun _ : Unit => n) (fun _ _ _ => rfl) hδ h)
  rw [Fintype.card_unit, pow_one, add_sub_cancel_left] at this
  exact this
theorem pairs [DecidableEq ι] [DecidableEq N] (j j' : ι → N) (hj : Function.Injective (Sum.elim j j')) {m : A → V} (h : Near (unif V) ((unif A).map m) 0) :
    Near (unif ((ι → V) × (ι → V))) ((unif (N → A)).map fun w => (fun i => m (w (j i)), fun i => m (w (j' i)))) 0 := by
  have := renamed (Equiv.sumArrowEquivProdArrow ι ι V) (spread _ hj le_rfl h)
  rw [add_zero, one_pow, sub_self] at this
  exact this
theorem near_mod (a n M : ℕ) [NeZero a] [NeZero M] (σ : Fin M ≃ V) :
    Near (unif V) ((unif (Fin n → Fin a)).map fun w => σ (Fin.ofNat M (finFunctionFinEquiv w))) (M / (a ^ n : ℕ)) :=
  before (f := fun x : Fin (a ^ n) => σ (Fin.ofNat M x)) finFunctionFinEquiv (Main.near_equiv (a ^ n) M σ)
theorem exact_mod (a n M : ℕ) [NeZero a] [NeZero M] (σ : Fin M ≃ V) (h : M ∣ a ^ n) :
    Near (unif V) ((unif (Fin n → Fin a)).map fun w => σ (Fin.ofNat M (finFunctionFinEquiv w))) 0 :=
  before (f := fun x : Fin (a ^ n) => σ (Fin.ofNat M x)) finFunctionFinEquiv (renamed σ (exact (a ^ n) M h))
end

/-- The share of one field element. -/
def small : ℝ := q / (256 ^ 64 : ℕ)
theorem small_pos : 0 ≤ small := by unfold small; positivity
set_option exponentiation.threshold 600 in
theorem grown {n : ℕ} (h : n ≤ 2 ^ 25) : (1 + small) ^ n - 1 ≤ 1 / 2 ^ 463 := by
  have a : (2 ^ 25 : ℕ) * small ≤ 1 / 2 ^ 464 := by norm_num [small, q]
  have b : (1 + small) ^ n ≤ Real.exp ((2 ^ 25 : ℕ) * small) :=
    (pow_le_pow_right₀ (by linarith [small_pos]) h).trans (by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith [small_pos]) (by linarith [Real.add_one_le_exp small]) _)
  have z : 0 ≤ (2 ^ 25 : ℕ) * small := mul_nonneg (Nat.cast_nonneg _) small_pos
  have c := (abs_le.1 (Real.abs_exp_sub_one_le (x := (2 ^ 25 : ℕ) * small) (by rw [abs_of_nonneg z]; exact a.trans (by norm_num)))).2
  rw [abs_of_nonneg z] at c
  have d : (2 : ℝ) * (1 / 2 ^ 464) = 1 / 2 ^ 463 := by norm_num
  exact (sub_le_sub_right b 1).trans (c.trans ((mul_le_mul_of_nonneg_left a zero_le_two).trans_eq d))
theorem near_element : Near (unif Fq) ((unif Dig).map element) small :=
  near_mod 256 64 q (ZMod.finEquiv q).toEquiv
theorem near_figures (a n : ℕ) [NeZero a] (h : a ^ n ∣ 256 ^ 64) : Near (unif (Fin n → ZMod a)) ((unif Dig).map (figures a n)) 0 :=
  exact_mod 256 64 (a ^ n) (finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (ZMod.finEquiv a).toEquiv)) h
theorem near_bits : Near (unif Key) ((unif Dig).map (figures 2 256)) 0 := near_figures 2 256 (by norm_num)
theorem place {ι : Type} {M : ℕ} [NeZero M] (f : ι → ℕ) (hf : Function.Injective f) (lt : ∀ i, f i < M) : Function.Injective fun i => Fin.ofNat M (f i) :=
  fun a b h => hf (by have := congrArg Fin.val h; rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (lt a), Nat.mod_eq_of_lt (lt b)] at this)
abbrev Close {V : Type} (ν : PMF V) (m : Block → V) : Prop := Near ν ((unif Block).map m) (1 / 2 ^ 463)
/-- The form for any two instances. -/
theorem any {V : Type} {i j : Fintype V} {k : Nonempty V} {m : Block → V} {δ : ℝ} (h : Near (@unif V i k) ((unif Block).map m) δ) (le : δ ≤ 1 / 2 ^ 463) :
    Close (@unif V j k) m := by rw [Subsingleton.elim j i]; exact weaker h le
theorem zero_le : (0 : ℝ) ≤ 1 / 2 ^ 463 := by positivity
theorem small_le : small ≤ 1 / 2 ^ 463 := by simpa using grown (n := 1) (by norm_num)
theorem close_key : Close (unif Key) (key · 0) := any (single _ le_rfl near_bits) zero_le
theorem close_digest : Close (unif Digest) digest := any (single _ le_rfl (near_figures 256 64 dvd_rfl)) zero_le
theorem close_word : Close (unif Dig) (word · 0) := any (single (m := id) _ le_rfl fun v => by simp [PMF.map_id]) zero_le
theorem close_element : Close (unif Fq) fun w => element (word w 0) := any (single _ small_pos near_element) small_le
theorem close_challenge : Close (unif (Ext Fq)) challenge :=
  any (spread _ (place (fun i : Fin 16 => i.val) Fin.val_injective fun i => by omega) small_pos near_element) (grown (by simp))
theorem whole (n : ℕ) : Near (unif (Fin n → Fq)) ((unif (Fin n → Dig)).map fun w i => element (w i)) ((1 + small) ^ n - 1) := by
  simpa using spread (fun i : Fin n => i) (fun _ _ h => h) small_pos near_element
theorem close_column : Close (unif Long) column := any (whole (2 ^ 25)) (grown le_rfl)
theorem close_pair {p : Setup} (h : p.N ≤ 128) :
    Close (unif ((Party p → Key) × (Party p → Key))) fun w => (fun i => key w i, fun i => key w (p.N + i)) :=
  any (pairs (fun i : Party p => Fin.ofNat (2 ^ 25) i.val) (fun i : Party p => Fin.ofNat (2 ^ 25) (p.N + i.val)) (by
    have := place (M := 2 ^ 25) (Sum.elim (fun i : Party p => i.val) fun i : Party p => p.N + i.val)
      (by rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> first | (congr 1; exact Fin.ext (by omega)) | omega)
      (by rintro (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega)
    rintro (a | a) (b | b) e <;> exact this e) near_bits) zero_le
variable {p : Setup} {π : Primitives}
theorem close_typed : ∀ x : Typed.In p π, Close x.law (typed x)
  | .mask .. | .half .. | .tagKey .. | .tag .. => close_key | .kappa .. | .hash _ | .nonce .. => close_digest
  | .stream .. | .pad .. => close_column | .coin _ => close_challenge
theorem close_late : ∀ x : Late.In (kinds p π), Close x.law (late x)
  | .hash _ | .kappa .. => close_digest | .challenge _ => close_challenge | .stream .. => close_column | .pad .. => close_element
theorem close_label (l : Party.Label) : ∀ i k, Close (@unif l.Out i k) (label l) := by
  cases l
  case challenge | points | pads | give => exact fun _ _ => any close_column le_rfl
  all_goals exact fun _ _ => any close_word le_rfl
end Gyre.Prf.Words
