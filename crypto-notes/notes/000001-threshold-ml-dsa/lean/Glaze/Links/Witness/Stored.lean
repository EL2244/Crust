import Glaze.Links.Proof.Root
import Glaze.Links.Witness.Many

/-! # A play on many set-ups with lost marks, at 17 of 25

A prover narrows one column to two digits in each set-up, names a verifier at which this test passed, and guesses both digits in
sessions. It meets the event of `LostStoredClaim` and gains more than the factor for one verifier. -/

noncomputable section

namespace Glaze.Links.Witness.Stored

open Finset Glaze.Lasting
open scoped Classical

variable {V f n b : ℕ} [NeZero V] [NeZero f]

/-- The event of `LostStoredClaim`. -/
def Stores {Fresh : Type} (F : ℕ) (σ : Plan V f 1 n b) (t₀ : ℕ) (v : List (Shown n) → Fin V)
    (S : List (Shown n) → Finset (Fin f)) (B : List (Shown n) → (Fin f → Finset (Fin n)) → Fresh → Prop)
    (τ : Fresh → Plan V f 1 n b) (ω : Digits V f 1 n b × Fresh) : Prop :=
  let s₀ := Book.play F σ ω.1 Book.start t₀
  let h := s₀.view
  (∀ j, s₀.fails (v h, j, 0) ≤ F ∨ (v h, j, 0) ∈ s₀.stored) ∧
  ∃ t J, let s := Book.play F (τ ω.2) ω.1 s₀ t
    (∀ j ∈ S h, s.fails (v h, j, 0) ≤ F ∧ J j = s.known (v h, j, 0)) ∧ (∀ j ∉ S h, J j = ∅) ∧ B h J ω.2

omit [NeZero V] [NeZero f] in
theorem stores_le {Fresh : Type} [Fintype Fresh] {F : ℕ} {ε : ℝ} {σ : Plan V f 1 n b} {t₀ : ℕ} {v : List (Shown n) → Fin V}
    {S : List (Shown n) → Finset (Fin f)} {B : List (Shown n) → (Fin f → Finset (Fin n)) → Fresh → Prop}
    {τ : Fresh → Plan V f 1 n b} (h : 2 * (2 * F + 1) < 2 ^ b) (hB : ∀ h J, chance (B h J) ≤ ε) :
    chance (Stores F σ t₀ v S B τ) ≤ phiStored V f n b F * ε :=
  lostStoredClaim V f n b F Fresh ε σ t₀ v S B τ h hB

/-- The list of the verifier with a given number toward the first prover. -/
def first (V f : ℕ) [NeZero V] [NeZero f] (i : ℕ) : Link V f 1 := (Fin.ofNat V i, 0, 0)

theorem val_first {i : ℕ} (h : i < V) : (first V f i).1.val = i := Nat.mod_eq_of_lt h

theorem first_val (u : Fin V) : first V f u.val = (u, 0, 0) := by simp [first]

/-- Early test number `i` names the sets `A` at verifier number `i`. -/
def sweepSetups (V f : ℕ) [NeZero V] [NeZero f] (A : Fin n → Finset (Fin (2 ^ b))) : Plan V f 1 n b :=
  fun h => ⟨first V f h.length, False, A, False.elim⟩

/-- A late guess of the digit `d` at the column `c₀` of the list `p`. -/
def guess (p : Link V f 1) (c₀ : Fin n) (d : Fin (2 ^ b)) : Probe (Link V f 1) (Fin (2 ^ b)) n :=
  ⟨p, True, only c₀ {d}, fun _ c => by by_cases e : c = c₀ <;> simp [only, e]⟩

/-- The event of a family on one of eight fresh values: the value is 0 if the first prover knows no column, and else 1. -/
def Hit (_ : List (Shown n)) (J : Fin f → Finset (Fin n)) (x : Fin 8) : Prop := x = if J 0 = ∅ then 0 else 1

theorem chance_hit (h : List (Shown n)) (J : Fin f → Finset (Fin n)) : chance (Hit h J) ≤ 1 / 8 := by
  unfold Hit
  rw [chance_eq, sum_eq_single (if J 0 = ∅ then 0 else 1) (fun x _ e => ind_neg e) fun e => absurd (mem_univ _) e, ind_pos rfl]
  simp

theorem sweep_state (F : ℕ) (A : Fin n → Finset (Fin (2 ^ b))) (Δ : Digits V f 1 n b) {t : ℕ} (ht : t ≤ V) :
    let s := Book.play F (sweepSetups V f A) Δ Book.start t
    s.view.length = t ∧ s.stored = ∅ ∧ (∀ p, t ≤ p.1.val ∨ p.2.1 ≠ 0 → s.fails p = 0 ∧ ∀ c x, x ∈ s.fits p c) ∧
    (∀ u : Fin V, u.val < t → (∀ c, Δ (u, 0, 0) c ∈ A c) → some ⊤ ∈ s.view) ∧
    (some ⊤ ∈ s.view → lastTop s.view < t ∧ s.fails (first V f (lastTop s.view)) = 0 ∧ s.fits (first V f (lastTop s.view)) = A) := by
  induction t with
  | zero => exact ⟨rfl, rfl, fun _ _ => ⟨rfl, fun _ _ => mem_univ _⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun h => nomatch h⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
    rw [Book.play_succ]
    generalize Book.play F (sweepSetups V f A) Δ Book.start t = s at h1 h2 h3 h4 h5
    have e : sweepSetups V f A s.view = ⟨first V f t, False, A, False.elim⟩ := by rw [sweepSetups, h1]
    have v : (first V f t).1.val = t := val_first (by omega)
    obtain ⟨f0, all⟩ := h3 (first V f t) (.inl v.ge)
    rw [Book.step_taken _ _ (by rw [e]; simp [Book.Refuses, f0, h2]), e]
    generalize hr : firstMiss A (Δ (first V f t)) = r
    refine ⟨congrArg (· + 1) h1, (if_neg not_false).trans h2, fun p hp => ?_, fun u hu pass => ?_, fun top => ?_⟩
    · have ne : p ≠ first V f t := fun e' => by
        rw [e', v] at hp
        exact hp.elim (by omega) fun h => h rfl
      rw [Book.fails_ne _ _ ne, Book.fits_ne _ _ ne]
      exact h3 p (hp.imp_left fun h => by omega)
    · by_cases e' : u.val = t
      · rw [← e', first_val, top_iff.2 pass] at hr
        exact hr ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h4 u (by omega) pass)
    · by_cases e' : r = ⊤
      · subst e'
        have : lastTop (some ⊤ :: s.view) = t := (if_pos rfl).trans h1
        change lastTop (some ⊤ :: s.view) < _ ∧ Book.fails _ (first V f (lastTop (some ⊤ :: s.view))) = 0 ∧
          Book.fits _ (first V f (lastTop (some ⊤ :: s.view))) = A
        rw [this]
        refine ⟨Nat.lt_succ_self t, (Book.fails_self _ ⊤).trans ((if_pos rfl).trans f0), (Book.fits_self _ ⊤).trans ?_⟩
        exact funext fun c => Finset.ext fun x => by simp [narrow, all c x]
      · have : lastTop (some r :: s.view) = lastTop s.view := if_neg (by simpa using e')
        obtain ⟨k1, k2, k3⟩ := h5 ((List.mem_cons.1 top).resolve_left (by simpa using Ne.symm e'))
        have ne : first V f (lastTop s.view) ≠ first V f t := fun e'' => by
          have := val_first (V := V) (f := f) (i := lastTop s.view) (by omega)
          rw [e'', v] at this
          omega
        change lastTop (some r :: s.view) < _ ∧ Book.fails _ (first V f (lastTop (some r :: s.view))) = 0 ∧
          Book.fits _ (first V f (lastTop (some r :: s.view))) = A
        rw [this, Book.fails_ne _ _ ne, Book.fits_ne _ _ ne]
        exact ⟨by omega, k2, k3⟩

theorem guess_right {F : ℕ} {s : Book (Link V f 1) (Fin (2 ^ b)) n} {Δ : Digits V f 1 n b} (fit : s.Fits Δ) (p : Link V f 1)
    (c₀ : Fin n) : (s.next F (guess p c₀ (Δ p c₀)) ⊤).fails p = s.fails p ∧ c₀ ∈ (s.next F (guess p c₀ (Δ p c₀)) ⊤).known p := by
  refine ⟨(Book.fails_self _ ⊤).trans (if_pos rfl), mem_filter.2 ⟨mem_univ _, card_eq_one.2 ⟨Δ p c₀, Finset.ext fun y => ?_⟩⟩⟩
  rw [show (s.next F (guess p c₀ (Δ p c₀)) ⊤).fits p = _ from Book.fits_self _ ⊤]
  simp only [narrow, WithTop.coe_lt_top, if_true, mem_inter, guess, only, mem_singleton, and_iff_right_iff_imp]
  exact fun e => e ▸ fit p c₀

/-- The play that narrows the column `c₀` to two digits by an early test at each verifier in turn, names the last verifier at
which it passed, and guesses both digits in turn by late tests if the fresh value asks for a known column. -/
def Narrows (V f : ℕ) [NeZero V] [NeZero f] (F : ℕ) (c₀ : Fin n) (d₀ d₁ : Fin (2 ^ b)) : Digits V f 1 n b × Fin 8 → Prop :=
  Stores F (sweepSetups V f (only c₀ {d₀, d₁})) V (fun h => Fin.ofNat V (lastTop h)) (fun _ => {0}) Hit
    fun _ h => guess (first V f (lastTop h)) c₀ (if h.length ≤ V then d₀ else d₁)

theorem chance_first (c₀ : Fin n) (X : Finset (Fin (2 ^ b))) :
    chance (fun Δ : Digits V f 1 n b => ∃ u, Δ (u, 0, 0) c₀ ∈ X) = 1 - (1 - X.card / 2 ^ b : ℝ) ^ V := by
  have e := chance_compl fun Δ : Digits V f 1 n b => ∀ p : Link V f 1, p.2.1 = 0 → Δ p c₀ ∉ X
  have e1 := chance_compl fun x : Fin n → Fin (2 ^ b) => ∀ c, x c ∈ only c₀ X c
  rw [chance_all fun c x => x ∈ only c₀ X c, prod_eq_single c₀ (fun c _ e => chance_sure fun _ => by simp [only, e])
    fun e => absurd (mem_univ _) e, chance_mem, only, if_pos rfl, card_digit] at e1
  simp only [mem_only] at e1
  have e2 : ∀ p : Link V f 1, chance (fun x : Fin n → Fin (2 ^ b) => p.2.1 = 0 → x c₀ ∉ X) =
      if p.2.1 = 0 then (1 - X.card / 2 ^ b : ℝ) else 1 := fun p => by
    split_ifs with h
    · simpa only [h, forall_true_left] using e1
    · exact chance_sure fun _ h' => absurd h' h
  rw [chance_all fun (p : Link V f 1) (x : Fin n → Fin (2 ^ b)) => p.2.1 = 0 → x c₀ ∉ X, prod_congr rfl fun p _ => e2 p] at e
  simp only [Fintype.prod_prod_type, Fintype.prod_unique, prod_ite_eq', mem_univ, if_true, prod_const, card_univ,
    Fintype.card_fin] at e
  rw [← e]
  congr 1
  ext Δ
  constructor
  · exact fun ⟨u, h⟩ all => all (u, 0, 0) rfl h
  · intro h
    obtain ⟨⟨u, j, l⟩, h⟩ := not_forall.1 h
    obtain ⟨rfl, h⟩ : j = 0 ∧ ¬ Δ (u, j, l) c₀ ∉ X := Classical.not_imp.1 h
    obtain rfl : l = 0 := Subsingleton.elim _ _
    exact ⟨u, not_not.1 h⟩

theorem narrows_ge {F : ℕ} (hF : 1 ≤ F) (c₀ : Fin n) {d₀ d₁ : Fin (2 ^ b)} (ne : d₀ ≠ d₁) :
    2 * (1 - (1 - 2 / 2 ^ b : ℝ) ^ V) * (1 / 8) ≤ chance (Narrows V f F c₀ d₀ d₁) := by
  let A := only c₀ ({d₀, d₁} : Finset (Fin (2 ^ b)))
  have yes : ∀ (x : Bool) (Δ : Digits V f 1 n b), (∃ u, Δ (u, 0, 0) c₀ ∈ ({d₀, d₁} : Finset _)) →
      Narrows V f F c₀ d₀ d₁ (Δ, if x then 1 else 0) :=
    fun x Δ ⟨u, h⟩ => by
    obtain ⟨len, -, h3, h4, hp⟩ := sweep_state F A Δ le_rfl
    have top := h4 u u.2 (mem_only.2 h)
    have fit := ((Book.fits_start Δ).play (F := F) (sweepSetups V f A) V).1
    unfold Narrows Stores Hit
    dsimp only
    generalize Book.play F (sweepSetups V f A) Δ Book.start V = s at len h3 top hp fit
    obtain ⟨-, k2, k3⟩ := hp top
    let τ : Plan V f 1 n b := fun h => guess (first V f (lastTop h)) c₀ (if h.length ≤ V then d₀ else d₁)
    refine ⟨fun j => .inl ?_, ?_⟩
    · by_cases hj : j = 0
      · subst hj
        exact k2.trans_le (Nat.zero_le F)
      · exact (h3 _ (.inr hj)).1.trans_le (Nat.zero_le F)
    suffices win : ∃ t, (Book.play F τ Δ s t).fails (first V f (lastTop s.view)) ≤ F ∧
        ((Book.play F τ Δ s t).known (first V f (lastTop s.view)) = ∅ ↔ x = false) by
      obtain ⟨t, w1, w2⟩ := win
      refine ⟨t, fun j => if j = 0 then (Book.play F τ Δ s t).known (first V f (lastTop s.view)) else ∅, fun j hj => ?_,
        fun j hj => if_neg (by simpa using hj), by cases x <;> simp at w2 <;> simp [w2]⟩
      obtain rfl := mem_singleton.1 hj
      exact ⟨w1, if_pos rfl⟩
    generalize hp : first V f (lastTop s.view) = p₀ at k2 k3
    cases x with
    | false =>
      refine ⟨0, k2.trans_le (Nat.zero_le F), iff_of_true (eq_empty_of_forall_notMem fun c hc => ?_) rfl⟩
      have : (s.fits p₀ c).card = 1 := (mem_filter.1 hc).2
      rw [k3] at this
      exact card_ne_one ne (by by_cases e : c = c₀ <;> simp [A, only, e]) (by by_cases e : c = c₀ <;> simp [A, only, e]) this
    | true =>
    suffices win : ∃ t, (Book.play F τ Δ s t).fails p₀ ≤ F ∧ c₀ ∈ (Book.play F τ Δ s t).known p₀ from
      win.imp fun t w => ⟨w.1, iff_of_false (ne_empty_of_mem w.2) (by simp)⟩
    have e1 : τ s.view = guess p₀ c₀ d₀ := by simp only [τ, hp, len, le_refl, if_true]
    have s1 : Book.play F τ Δ s 1 = s.next F (guess p₀ c₀ d₀) (firstMiss (only c₀ {d₀}) (Δ p₀)) :=
      (Book.step_taken τ Δ (by rw [e1]; simp [Book.Refuses, guess, k2])).trans (by rw [e1]; rfl)
    by_cases hx : Δ p₀ c₀ = d₀
    · refine ⟨1, ?_⟩
      rw [s1, top_iff.2 (mem_only.2 (mem_singleton.2 hx)), ← hx]
      exact ⟨((guess_right fit p₀ c₀).1.trans k2).trans_le (Nat.zero_le F), (guess_right fit p₀ c₀).2⟩
    have hy : Δ p₀ c₀ = d₁ := by
      have := fit p₀ c₀
      rw [k3] at this
      simpa [A, only, hx] using this
    have miss : firstMiss (only c₀ {d₀}) (Δ p₀) ≠ ⊤ := fun e => hx (mem_singleton.1 (mem_only.1 (top_iff.1 e)))
    have fit1 := fit.next (F := F) (guess p₀ c₀ d₀)
    have one : (s.next F (guess p₀ c₀ d₀) (firstMiss (only c₀ {d₀}) (Δ p₀))).fails p₀ = 1 :=
      (Book.fails_self _ _).trans ((if_neg miss).trans ((if_pos trivial).trans (congrArg (· + 1) k2)))
    have e2 : τ (s.next F (guess p₀ c₀ d₀) (firstMiss (only c₀ {d₀}) (Δ p₀))).view = guess p₀ c₀ (Δ p₀ c₀) := by
      simp [τ, Book.next, lastTop, miss, hp, len, hy]
    refine ⟨2, ?_⟩
    rw [Book.play_succ, s1, Book.step_taken τ Δ (by rw [e2]; simp [Book.Refuses, guess] at one ⊢; omega), e2,
      show firstMiss (guess p₀ c₀ (Δ p₀ c₀)).pass (Δ (guess p₀ c₀ (Δ p₀ c₀)).pair) = ⊤ from
        top_iff.2 (mem_only.2 (mem_singleton_self _))]
    exact ⟨((guess_right fit1 p₀ c₀).1.trans one).trans_le hF, (guess_right fit1 p₀ c₀).2⟩
  have some := chance_first (V := V) (f := f) c₀ ({d₀, d₁} : Finset (Fin (2 ^ b)))
  rw [card_pair ne, Nat.cast_ofNat] at some
  have h0 := chance_mono' (yes false)
  have h1 := chance_mono' (yes true)
  have two := sum_le_sum_of_subset_of_nonneg (f := fun y : Fin 8 => chance fun Δ => Narrows V f F c₀ d₀ d₁ (Δ, y))
    (subset_univ {0, 1}) fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [sum_pair (by decide)] at two
  simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
  rw [chance_pair, Fintype.card_fin, Nat.cast_ofNat]
  linarith

theorem narrows_le {F : ℕ} (h : 2 * (2 * F + 1) < 2 ^ b) (c₀ : Fin n) (d₀ d₁ : Fin (2 ^ b)) :
    chance (Narrows V f F c₀ d₀ d₁) ≤ phiStored V f n b F * (1 / 8) :=
  stores_le h chance_hit

/-- At 17 of 25, `2^10` set-ups and one lost mark, on 31 columns of 11 bits and with events of chance `ε = 1/8`, the play wins with
over `1.99 ε`. This is over the factor `ϑ_1^16` for one verifier, so the root of `V` cannot be left out, and within `φ_1 < 4.29`. -/
theorem growth : (∀ (h : List (Shown 31)) (J : Fin 16 → Finset (Fin 31)), chance (Hit h J) ≤ 1 / 8) ∧
    1.99 * (1 / 8) < chance (Narrows (n := 31) (b := 11) (9 * 2 ^ 10) 16 1 0 0 1) ∧ phiStored 1 16 31 11 1 < 1.99 ∧
    chance (Narrows (n := 31) (b := 11) (9 * 2 ^ 10) 16 1 0 0 1) ≤ phiStored (9 * 2 ^ 10) 16 31 11 1 * (1 / 8) ∧
    phiStored (9 * 2 ^ 10) 16 31 11 1 < 4.29 := by
  refine ⟨chance_hit, lt_of_lt_of_le ?_ (narrows_ge le_rfl 0 (by decide)), ?_,
    narrows_le (by norm_num) _ _ _,
    (storedFigures.1 (1, 2.05, 4.29) (by simp)).2.2 _ le_rfl⟩
  · have := pow_le_pow_left₀ (by positivity) miss_two.le 9
    rw [← pow_mul, mul_comm (2 ^ 10) 9] at this
    generalize (1 - 2 / 2 ^ 11 : ℝ) ^ (9 * 2 ^ 10) = y at this ⊢
    norm_num at this ⊢
    linarith
  · have := phiStored_lt (V := 1) 1 16 1 1 1 1.62317 1.99 le_rfl (by decide +kernel)
    simpa using this

/-- Control: at 17 of 25 and `2^10` set-ups the factor of `LostRowsClaim` is over 9,000 at two lost marks, where `φ_2` is under 5.93. -/
theorem rows_far : (9000 : ℝ) < 1 + (9 * 2 ^ 10 : ℕ) * ((1 + (1 : ℕ) * (psi 31 11 2 - 1)) ^ 16 - 1) ∧
    phiStored (9 * 2 ^ 10) 16 31 11 2 < 5.93 := by
  refine ⟨?_, (storedFigures.1 (2, 2.67, 5.93) (by simp)).2.2 _ le_rfl⟩
  have e := psi_eq 31 2
  have h := (Rat.cast_lt (K := ℝ)).2 (show (10 : ℚ) < psiRat 31 2 by decide +kernel)
  rw [← e] at h
  rw [Nat.cast_one, one_mul, add_sub_cancel]
  generalize psi 31 11 2 ^ 16 = y at h ⊢
  push_cast at h ⊢
  linarith

end Glaze.Links.Witness.Stored

end
