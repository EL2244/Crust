import Glaze.Falls.Proof.Rows
import Glaze.Lasting.Witness.Primes

/-! # Rows and covers: the numbers of Table 3 in proofs/glaze-lasting-pool.md, other row lengths, plays and controls -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Falls.Witness

open Finset Polynomial Adaptive Rows
open scoped Classical

/-- The modulus of the late form. -/
abbrev Q : ℕ := 2 ^ 132 - 10239

instance : Fact Q.Prime := ⟨Lasting.Witness.prime_late⟩

/-- Points 1 to `k`, the next `2k - 1 + d` numbers as columns, and digits below `2^11`, modulo `Q`. -/
def late {N : ℕ} {Pair : Type} (k d : ℕ) (prover : Pair → Fin N) (Δ : Pair → Fin (2 * k - 2) ⊕ Fin (d + 1) → Fin (2 ^ 11)) :
    Setting N (ZMod Q) Pair (Fin (2 ^ 11)) :=
  ⟨k, d, fun p => (p.val + 1 : ℕ), fun c => (c.val + k + 1 : ℕ), fun c => (c.val + (3 * k - 1) : ℕ), fun δ => (δ.val : ℕ), prover, Δ⟩

theorem cast_inj {a b : ℕ} (ha : a < 2 ^ 11) (hb : b < 2 ^ 11) (h : (a : ZMod Q) = b) : a = b := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ha.trans (by norm_num)), Nat.mod_eq_of_lt (hb.trans (by norm_num))] at h

theorem sum_ne : ∀ k ∈ Icc 1 18, ¬ ((Q : ℕ) : ℤ) ∣ ∑ p : Fin k, ∏ c : Fin (2 * k - 2), (((p.val + 1 : ℕ) : ℤ) - (c.val + k + 1 : ℕ)) := by
  decide +kernel

/-- Witness: modulo `2^132 - 10239`, with the points 1 to `k` and the next numbers as columns, covers with a given sum exist
for each `k` from 1 to 18 and each `d`. -/
theorem fits {N : ℕ} {Pair : Type} (k d : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 18) (prover : Pair → Fin N)
    (Δ : Pair → Fin (2 * k - 2) ⊕ Fin (d + 1) → Fin (2 ^ 11)) : (late k d prover Δ).Fits := by
  refine ⟨fun a b h => Fin.ext ?_, fun e => sum_ne k (mem_Icc.2 ⟨h1, h2⟩) ?_⟩
  · have ha : a.val < 2 * k - 2 := a.2
    have hb : b.val < 2 * k - 2 := b.2
    have := cast_inj (by omega) (by omega) h
    omega
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Setting.total, Setting.zero, Lagrange.eval_nodal, late] at e
    push_cast at e ⊢
    exact e

/-- Witness: rows of 12 values with `d = 8`, the points 1 to 12, the columns 13 to 43 and digits below `2^11` meet the premise,
and points, columns and digits differ. The same holds for 13 values with `d = 9`. -/
theorem fits_real {N : ℕ} {Pair : Type} (prover : Pair → Fin N) : ∀ x ∈ ({(12, 8), (13, 9)} : Finset (ℕ × ℕ)), ∀ Δ,
    let s := late x.1 x.2 prover Δ
    s.Fits ∧ Function.Injective (Sum.elim s.pt s.col) ∧ Function.Injective s.ι := by
  intro x hx Δ s
  have h : 12 ≤ x.1 ∧ x.1 ≤ 13 ∧ x.2 ≤ 9 := by
    rcases mem_insert.1 hx with rfl | hx
    · decide
    · rw [mem_singleton.1 hx]; decide
  refine ⟨fits _ _ (by omega) (by omega) prover Δ, ?_, fun a b e => Fin.ext (cast_inj a.2 b.2 e)⟩
  rintro (⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩) e <;>
    dsimp only [s, late] at ha hb <;>
    have := cast_inj (by omega) (by omega) e <;>
    first
    | (obtain rfl : a = b := by dsimp only at this; omega
       rfl)
    | omega

variable {N : ℕ} {F Pair Digit Row Cover : Type} [Field F] {s : Setting N F Pair Digit}

/-- Control: if the polynomial that vanishes at the first columns has the sum zero, then for all values at these columns
some sum belongs to no cover. -/
theorem no_cover (hk : 1 ≤ s.k) (h1 : Function.Injective s.first) (h0 : s.total s.zero = 0) (u : Fin (2 * s.k - 2) → F) :
    ∃ σ, ¬ ∃ M : F[X], M.degree < (2 * s.k - 1 : ℕ) ∧ (∀ c, M.eval (s.first c) = u c) ∧ s.total M = σ := by
  refine ⟨s.total (Lagrange.interpolate univ s.first u) + 1, fun ⟨M, d, e, hσ⟩ => ?_⟩
  have lt := Lagrange.degree_interpolate_lt u (s := univ) h1.injOn
  rw [card_univ, Fintype.card_fin] at lt
  have := congrArg s.total (Setting.eq_zero_of_first hk h1 ((degree_sub_le M _).trans_lt (max_lt d (lt.trans
    (by exact_mod_cast (by omega : 2 * s.k - 2 < 2 * s.k - 1))))) fun c => by
      rw [eval_sub, e, Lagrange.eval_interpolate_at_node _ h1.injOn (mem_univ c), sub_self])
  rw [s.total_sub, s.total_C_mul, h0, mul_zero, hσ, add_sub_cancel_left] at this
  exact one_ne_zero this

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- The points 1 and 2 and the columns 3, 5 and 4, modulo 11. -/
def small : Setting 1 (ZMod 11) Unit (Fin 2) := ⟨2, 0, ![1, 2], ![3, 5], ![4], ![0, 1], fun _ => 0, fun _ _ => 0⟩

/-- Control: points and columns may all differ while this sum is zero. -/
theorem small_zero : Function.Injective (Sum.elim small.pt small.col) ∧ small.total small.zero = 0 := by
  refine ⟨by decide, ?_⟩
  simp only [Setting.total, Setting.zero, Lagrange.eval_nodal]
  decide

theorem chance_all {Act Out Tape : Type} [Fintype Tape] [Nonempty Tape] {sys : System Act Out Tape} {env : Env Act Out} {n : ℕ}
    {W : List (Act × Out) → Prop} (h : ∀ t, W (view sys env t n)) : chance sys env n W = 1 := by
  rw [chance, Nat.card_congr (Equiv.subtypeUnivEquiv h), Nat.card_eq_fintype_card, div_self]
  exact_mod_cast Fintype.card_ne_zero

theorem chance_none {Act Out Tape : Type} [Fintype Tape] {sys : System Act Out Tape} {env : Env Act Out} {n : ℕ}
    {W : List (Act × Out) → Prop} (h : ∀ t, ¬ W (view sys env t n)) : chance sys env n W = 0 := by
  have : IsEmpty {t : Tape // W (view sys env t n)} := ⟨fun t => h t.1 t.2⟩
  rw [chance, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

variable [Fintype Digit]

/-- Control: the claim on rows needs the premise on the points. If the first columns differ and the sum is zero, one event
has chance 1 in the real system and 0 in the ideal one. -/
theorem needs_fits [Fintype (Tape s Empty Unit)] (hk : 1 ≤ s.k) (h1 : Function.Injective s.first) (h0 : s.total s.zero = 0) (p : Pair) :
    ∃ (env : Env (Act s Empty Unit) (Out s Empty Unit)) (W : List (Act s Empty Unit × Out s Empty Unit) → Prop),
      chance real env 2 W = 1 ∧ chance ideal env 2 W = 0 := by
  have top : ∀ u σ, (s.cover u σ).coeff (2 * s.k - 2) = 0 := fun u σ => by
    have lt := Lagrange.degree_interpolate_lt u (s := univ) h1.injOn
    rw [card_univ, Fintype.card_fin] at lt
    rw [Setting.cover, h0, div_zero, C_0, zero_mul, add_zero, coeff_eq_zero_of_degree_lt lt]
  let L : degreeLT F (2 * s.k - 1) := ⟨X ^ (2 * s.k - 2), mem_degreeLT.2 (by
    rw [degree_X_pow]; exact_mod_cast (by omega : 2 * s.k - 2 < 2 * s.k - 1))⟩
  refine ⟨fun v => if v = [] then .cover p () 0 else .opens p () Empty.elim L 0,
    fun v => ∃ R y, (v.map Prod.snd).head? = some (.opened R y) ∧ R.coeff (2 * s.k - 2) = 1,
    chance_all fun t => ?_, chance_none fun t => ?_⟩
  · simp [view, real, book, Book.Takes, Book.weighted, top, L]
  · simp [view, ideal, leak, simulator, book, Book.Takes, drawn, top]

/-- A row, a cover and an opening on one pair. -/
def play (p : Pair) (f W : degreeLT F s.k) (σ : F) (L : degreeLT F (2 * s.k - 1)) (T : s.Col → F) : List (Act s Unit Unit) :=
  [.opens p () (fun _ => W) L T, .cover p () σ, .row p () f]

/-- Witness: in a real play the handed polynomial has the sum of the cover plus the weighted values, and the sums of tags
pass the column test on keys that the verifier forms from its leaves and the differences. -/
theorem played (hs : s.Fits) (p : Pair) (f W : degreeLT F s.k) (σ : F) (L : degreeLT F (2 * s.k - 1)) (T : s.Col → F)
    (t : Tape s Unit Unit) :
    let key := fun i (d : s.Col → F) c => ∑ x, (s.ι (s.Δ p c) - s.ι x) * held t p p i c x + s.ι (s.Δ p c) * d c
    ∃ R y d d', (replay real t (play p f W σ L T)).map Prod.snd = [.opened R y, .sent d', .sent d] ∧
      s.total R = σ + s.total (W.1 * f.1) + s.total L ∧
      ∀ c, y c = s.ι (s.Δ p c) * R.eval (s.col c) -
        (key (.inr ()) d' c + W.1.eval (s.col c) * key (.inl ()) d c + (s.ι (s.Δ p c) * L.1.eval (s.col c) - T c)) := by
  intro key
  have all : ∀ i c, ∑ x, (s.ι (s.Δ p c) - s.ι x) * held t p p i c x =
      s.ι (s.Δ p c) * ∑ x, t p i c x - ∑ x, s.ι x * t p i c x := fun i c => by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x = s.Δ p c <;> simp [held, h, sub_mul]
  refine ⟨_, _, _, _, by simp [play, replay, real, book, Book.Takes, Book.weighted, Book.weights]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩,
    by simp only [s.total_add, s.cover_total hs, add_assoc], fun c => ?_⟩
  simp only [key, all, eval_add, eval_mul]
  ring

/-- The real system with no record of openings, so that a cover may open again. -/
def again [Fintype Row] : System (Act s Row Cover) (Out s Row Cover) (Tape s Row Cover) := fun as =>
  real (as.filter fun a => ∀ p m W L T, a ≠ .opens p m W L T)

/-- Control: if a cover opens twice, the two handed polynomials differ by the weighted row. -/
theorem twice (p : Pair) (f W : degreeLT F s.k) (σ : F) (t : Tape s Unit Unit) :
    ∃ R y R' y' rest, (replay again t (.opens p () 0 0 0 :: play p f W σ 0 0)).map Prod.snd = .opened R' y' :: .opened R y :: rest ∧
      R - R' = W.1 * f.1 := by
  refine ⟨_, _, _, _, _, by simp [play, replay, again, real, book, Book.Takes, Book.weighted, Book.weights]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, ?_⟩
  simp

/-- Control: the missing leaf of a column, beside the leaves of the verifier and the difference, gives the value of the row. -/
theorem leaf_shows [Fintype Row] (p : Pair) (r : Row) (f : degreeLT F s.k) (t : Tape s Row Cover) :
    ∃ d, real [] (.row p r f) t = .sent d ∧
      ∀ c, d c + ∑ x, held t p p (.inl r) c x + t p (.inl r) c (s.Δ p c) = f.1.eval (s.col c) := by
  refine ⟨_, by simp [real, book, Book.Takes]; rfl, fun c => ?_⟩
  rw [← add_sum_erase _ (t p (.inl r) c) (mem_univ (s.Δ p c)), ← add_sum_erase _ (held t p p (.inl r) c) (mem_univ (s.Δ p c)),
    sum_congr rfl (f := held t p p (.inl r) c) (g := t p (.inl r) c) fun x hx => if_pos ⟨rfl, ne_of_mem_erase hx⟩]
  simp [held]

theorem ideal_outs [Fintype Row] (t : Tape s Row Cover) (as : List (Act s Row Cover)) :
    (replay ideal t as).map Prod.snd = (replay simulator t (leaks as)).map Prod.snd := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [replay, leaks, List.map_cons, ih, ideal]

/-- Hiding: two lists of acts with the same leaks give real outputs with the same distribution. -/
theorem hidden [Fintype F] [Fintype Pair] [Fintype Row] [Fintype Cover] (hs : s.Fits) {as as' : List (Act s Row Cover)}
    (h : leaks as = leaks as') :
    ∃ φ : Tape s Row Cover ≃ Tape s Row Cover, ∀ t, (replay real t as).map Prod.snd = (replay real (φ t) as').map Prod.snd := by
  obtain ⟨φ, hφ⟩ := shift hs as
  obtain ⟨ψ, hψ⟩ := shift hs as'
  refine ⟨φ.trans ψ.symm, fun t => ?_⟩
  rw [hφ, hψ, ideal_outs, ideal_outs, h, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Witness: two plays on rows whose weighted values have the same sum give real outputs with the same distribution. -/
theorem hidden_row [Fintype F] [Fintype Pair] (hs : s.Fits) (p : Pair) (f g W : degreeLT F s.k) (σ : F)
    (L : degreeLT F (2 * s.k - 1)) (T : s.Col → F) (h : s.total (W.1 * f.1) = s.total (W.1 * g.1)) :
    ∃ φ : Tape s Unit Unit ≃ Tape s Unit Unit, ∀ t,
      (replay real t (play p f W σ L T)).map Prod.snd = (replay real (φ t) (play p g W σ L T)).map Prod.snd :=
  hidden hs (by
    simp [play, leaks, leak, book, Book.Takes, Book.weighted, Book.weights, s.total_add, h]
    funext r
    simp [Book.weights])

/-- Witness: at 12 values and `d = 8` a row other than zero has a weighted sum of zero under the weights 1, so `hidden_row`
hides it behind the zero row. -/
theorem hidden_met (prover : Pair → Fin N) (Δ : Pair → Fin (2 * 12 - 2) ⊕ Fin (8 + 1) → Fin (2 ^ 11)) :
    ∃ f W : degreeLT (ZMod Q) 12, f ≠ 0 ∧ W.1 = 1 ∧ (late 12 8 prover Δ).total (W.1 * f.1) = (late 12 8 prover Δ).total (W.1 * 0) := by
  refine ⟨⟨C 12 * X + C (-78), mem_degreeLT.2 (degree_linear_le.trans_lt (by decide))⟩,
    ⟨1, mem_degreeLT.2 (degree_one_le.trans_lt (by decide))⟩, fun e => ?_, rfl, ?_⟩
  · have := congrArg (fun f : degreeLT (ZMod Q) 12 => f.1.coeff 1) e
    simp only [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, add_zero, ZeroMemClass.coe_zero, coeff_zero] at this
    exact absurd (cast_inj (a := 12) (b := 0) (by norm_num) (by norm_num) (by simpa using this)) (by decide)
  · change ∑ p : Fin 12, (1 * (C 12 * X + C (-78)) : (ZMod Q)[X]).eval ((p.val + 1 : ℕ) : ZMod Q) =
      ∑ p : Fin 12, (1 * 0 : (ZMod Q)[X]).eval ((p.val + 1 : ℕ) : ZMod Q)
    simp only [one_mul, eval_zero, sum_const_zero, eval_add, eval_mul, eval_C, eval_X]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero]
    push_cast
    ring

/-- Control: modulo 11, on points and columns that all differ, the real and the ideal system differ. -/
theorem small_fails : ∃ (env : Env (Act small Empty Unit) (Out small Empty Unit))
    (W : List (Act small Empty Unit × Out small Empty Unit) → Prop), chance real env 2 W = 1 ∧ chance ideal env 2 W = 0 :=
  needs_fits (s := small) (by decide) (by decide) small_zero.2 ()

/-- The ideal system, but that a fall shows the coins as they are. -/
def unwritten [Fintype Row] : System (Act s Row Cover) (Out s Row Cover) (Tape s Row Cover) := fun as a t =>
  match leak as a with
  | .fall j _ => .leaves (own t j)
  | _ => ideal as a t

/-- Control: the missing leaves must be written. After a row and the fall of its prover, difference and leaves give the value
of the row at each column for sure in the real system, and not for sure if the simulator shows its coins as they are. -/
theorem write_needed [Fintype F] [Fintype Pair] (hk : 1 ≤ s.k) (p : Pair) :
    ∃ (env : Env (Act s Unit Empty) (Out s Unit Empty)) (W : List (Act s Unit Empty × Out s Unit Empty) → Prop),
      chance real env 2 W = 1 ∧ chance unwritten env 2 W < 1 := by
  let f : degreeLT F s.k := ⟨1, mem_degreeLT.2 (by rw [degree_one]; exact_mod_cast hk)⟩
  refine ⟨fun v => if v = [] then .row p () f else .fall (s.prover p),
    fun v => ∃ e d, v.map Prod.snd = [.leaves e, .sent d] ∧ ∀ c, d c + ∑ x, e p (.inl ()) c x = 1, chance_all fun t => ?_, ?_⟩
  · refine ⟨own t (s.prover p), fun c => 1 - ∑ x, t p (.inl ()) c x, by simp [view, real, book, Book.Takes, f], fun c => ?_⟩
    simp [own]
  · rw [chance, div_lt_one (by exact_mod_cast Fintype.card_pos), Nat.card_eq_fintype_card, Nat.cast_lt]
    refine Fintype.card_subtype_lt (x := 0) fun ⟨e, d, h, h'⟩ => ?_
    simp [view, unwritten, ideal, leak, simulator, book, Book.Takes] at h
    have := h' (.inr 0)
    rw [← h.1, ← h.2] at this
    simp [own, diff] at this

end Glaze.Falls.Witness

end
