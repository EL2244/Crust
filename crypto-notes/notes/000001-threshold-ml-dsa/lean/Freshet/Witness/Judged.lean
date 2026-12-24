import Freshet.Main
/-! # Tags for each receiver meet the premises of the bound on votes judged alone

Among `N = n + 1` parties a vote is a vector of `N` independent uniform tags of `k` bits, one for each party. Receiver `r` holds its own
tag of each other vote and compares it. There is no public data.

* `Met`: for all sizes the three premises of `Judged.Claim` hold at `ε = 2^(-k)` and `h = (N - f) k`. For `f < N` the factor
  `log(1/ε')` is at least `k - 1` bits. A state keeps at most `(N - 1) k` bits and a vote at most `N k`, so the bound on votes is within `f`
  bits of the truth, and the bound on states within `2f` bits at `N = 2f + 1`.
* `AtSize`: at 25 parties, `f = 8` and tags of 128 bits the claim gives `16 · 127` bits for a state and `25 · 128 - 8` for a vote.
* `Sharp`: the claim fails with `2f + 1` in place of `2f`, and with `f + 1` in place of `f`. -/
open Finset
set_option synthInstance.maxSize 512
noncomputable section
namespace Freshet.Witness.Judged
open Freshet.Judged

/-- The three premises of `Judged.Claim`, word for word. -/
def Meets {Ω : Type} [Fintype Ω] (S : Space Ω) {N : ℕ} (f : ℕ) (X : Votes Ω N) (ε h : ℝ) : Prop :=
  (∀ r i ω, X.judge r i (X.pub ω) (X.state r ω) (X.vote i ω) = true) ∧
  (∀ r i D Sv, Votes.Case f r i D Sv →
    ∀ σ : X.Pub × (Fin N → Option X.Ks) × (Fin N → Option X.Vt) → X.Vt → ℝ, (∀ z v, 0 ≤ σ z v) → (∀ z, ∑ v, σ z v = 1) →
    ∑ ω, S.w ω * ∑ v, σ (X.knows D Sv ω) v *
      (if X.judge r i (X.pub ω) (X.state r ω) v = true ∧ v ≠ X.vote i ω then 1 else 0) ≤ ε) ∧
  (∀ i (D Sv : Finset (Fin N)), i ∉ Sv → D ⊆ Sv → D.card ≤ f → Sv.card ≤ 2 * f →
    ∀ z v, S.law (fun ω => (X.knows D Sv ω, X.vote i ω)) (z, v) ≤ (2 : ℝ)⁻¹ ^ h * S.law (X.knows D Sv) z)
/-- `Judged.Claim` with `a` added to the factor for states and `b` to the factor for votes. -/
def Raised (a b : ℝ) : Prop := ∀ (Ω : Type) [Fintype Ω] (S : Space Ω) (N f : ℕ) (X : Votes Ω N) (ε h : ℝ), Meets S f X ε h →
  (∀ r, 2 * f + 1 ≤ N → (2 * f + a) * Real.log (1 / (ε + (2 : ℝ)⁻¹ ^ h)) ≤ S.condH (X.state r) X.pub) ∧
  (∀ i (Sv R : Finset (Fin N)), i ∉ Sv → R ⊆ Sv → R.card = f → Sv.card ≤ 2 * f →
    h * Real.log 2 + (f + b) * Real.log (1 / (ε + (2 : ℝ)⁻¹ ^ h)) ≤ S.condH (X.vote i) (X.knows ∅ Sv))

abbrev Tag (k : ℕ) := Fin k → ZMod 2
/-- `ω i r` is the tag of voter `i` for receiver `r`. -/
abbrev Draw (n k : ℕ) := Fin (n + 1) → Fin (n + 1) → Tag k
def uniform (n k : ℕ) : Space (Draw n k) := ⟨fun _ => (Fintype.card (Draw n k) : ℝ)⁻¹, fun _ => by positivity, by simp⟩
abbrev tags (n k : ℕ) : Votes (Draw n k) (n + 1) where
  Pub := Unit
  Vt := Fin (n + 1) → Tag k
  Ks := Fin n → Tag k
  pub _ := ()
  vote i ω := ω i
  state r ω j := ω (r.succAbove j) r
  judge r i _ s v := decide (∀ j, r.succAbove j = i → s j = v r)

def Met : Prop := ∀ n f k : ℕ, let S := uniform n k; let X := tags n k; let ε : ℝ := 2⁻¹ ^ k; let h : ℝ := ((n + 1 - f) * k : ℕ)
  Meets S f X ε h ∧ (f ≤ n → (k - 1) * Real.log 2 ≤ Real.log (1 / (ε + 2⁻¹ ^ h))) ∧
    (∀ r, S.condH (X.state r) X.pub ≤ n * k * Real.log 2) ∧
    ∀ i Sv, S.condH (X.vote i) (X.knows ∅ Sv) ≤ (n + 1) * k * Real.log 2
def AtSize : Prop := let S := uniform 24 128; let X := tags 24 128
  (∀ r, 16 * 127 * Real.log 2 ≤ S.condH (X.state r) X.pub) ∧
    ∀ i (Sv : Finset (Fin 25)), i ∉ Sv → Sv.card = 16 → (25 * 128 - 8) * Real.log 2 ≤ S.condH (X.vote i) (X.knows ∅ Sv)
def Sharp : Prop := (Claim ↔ Raised 0 0) ∧ ¬Raised 1 0 ∧ ¬Raised 0 1

/-! ## Proofs -/
theorem condH_le {Ω α β : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty α]
    (S : Space Ω) (X : Ω → α) (Y : Ω → β) : S.condH X Y ≤ Real.log (Fintype.card α) := by
  set W : Ω → α × β := fun ω => (X ω, Y ω)
  have hm : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hY : S.H Y = ∑ p, S.law W p * -Real.log (S.law Y p.2) := S.H_map W Prod.snd
  have hsum : ∑ p : α × β, S.law Y p.2 / Fintype.card α = 1 := by
    rw [Fintype.sum_prod_type]; simp only [← Finset.sum_div, S.sum_law]; simp [hm.ne']
  have each : ∀ p : α × β, S.law W p * -Real.log (S.law W p) - S.law W p * -Real.log (S.law Y p.2) ≤
      S.law W p * Real.log (Fintype.card α) + (S.law Y p.2 / Fintype.card α - S.law W p) := fun p => by
    have hle : S.law W p ≤ S.law Y p.2 := S.law_map_ge W Prod.snd p
    rcases (S.law_nonneg W p).eq_or_lt with h0 | h0
    · rw [← h0]; have := S.law_nonneg Y p.2; simp; positivity
    · have hy := h0.trans_le hle
      have := Real.log_le_sub_one_of_pos (show 0 < S.law Y p.2 / Fintype.card α / S.law W p by positivity)
      rw [Real.log_div (by positivity) h0.ne', Real.log_div hy.ne' hm.ne'] at this
      have := mul_le_mul_of_nonneg_left this h0.le
      rw [mul_sub _ _ (1 : ℝ), mul_div_cancel₀ _ h0.ne'] at this
      linarith
  have := Finset.sum_le_sum fun p (_ : p ∈ univ) => each p
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, S.sum_law, ← hY,
    ← S.H_self W] at this
  unfold Space.condH; linarith

variable {n k : ℕ}
/-- A sum over all draws does not change under a shift. -/
theorem shifts {ι : Type} (T : Finset ι) (e : ι → Draw n k) (F : Draw n k → ℝ) :
    T.card * ∑ ω, F ω = ∑ ω, ∑ t ∈ T, F (ω + e t) := by
  have : ∀ t, ∑ ω, F (ω + e t) = ∑ ω, F ω := fun t => Equiv.sum_comp (Equiv.addRight (e t)) F
  rw [Finset.sum_comm]; simp [this]
/-- A shift of a vote that the cheater does not know, away from the receivers that it knows, is hidden from it. -/
theorem hidden {i : Fin (n + 1)} {D Sv : Finset (Fin (n + 1))} (hi : i ∉ Sv) {s : Fin (n + 1) → Tag k} (hs : ∀ j ∈ D, s j = 0)
    (ω : Draw n k) : (tags n k).knows D Sv (ω + Pi.single i s) = (tags n k).knows D Sv ω := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;> simp only [Votes.knows] <;> split_ifs with hj
  · congr 1; funext t; by_cases ht : j.succAbove t = i
    · simp [ht, hs j hj]
    · simp [ht]
  · rfl
  · have : j ≠ i := fun e => hi (e ▸ hj)
    simp [this]
  · rfl

/-- A vote whose shifts in `T` are hidden takes each value with chance at most one in the size of `T`. -/
theorem spread {Z : Type} [DecidableEq Z] (K : Draw n k → Z) (i : Fin (n + 1)) (T : Finset (Fin (n + 1) → Tag k))
    (hK : ∀ s ∈ T, ∀ ω, K (ω + Pi.single i s) = K ω) (z : Z) (v : Fin (n + 1) → Tag k) :
    T.card * (uniform n k).law (fun ω => (K ω, ω i)) (z, v) ≤ (uniform n k).law K z := by
  refine (shifts T (fun s => Pi.single i s) _).trans_le (Finset.sum_le_sum fun ω _ => ?_)
  rw [Finset.sum_congr rfl fun s hs => by beta_reduce; rw [hK s hs]]
  by_cases hz : K ω = z
  · simp only [hz, uniform, Prod.mk.injEq, true_and, Pi.add_apply, Pi.single_eq_same, ← eq_neg_add_iff_add_eq, if_true,
      Finset.sum_ite_eq']
    split_ifs
    exacts [le_rfl, by positivity]
  · simp [hz]

theorem meets (n f k : ℕ) : Meets (uniform n k) f (tags n k) (2⁻¹ ^ k) ((n + 1 - f) * k : ℕ) := by
  have one := (uniform n k).one
  have pos := (uniform n k).nonneg
  refine ⟨fun r i ω => decide_eq_true fun j e => e ▸ rfl, fun r i D Sv ⟨hir, hr, hi, _⟩ σ σ0 σ1 => ?_, fun i D Sv hi _ hD _ z v => ?_⟩
  · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hir
    set i := r.succAbove t
    have key := shifts univ (fun a : Tag k => Pi.single i (Pi.single r a)) fun ω =>
      (uniform n k).w ω * ∑ v, σ ((tags n k).knows D Sv ω) v * if ω i r = v r then 1 else 0
    have inner : ∀ ω : Draw n k, ∑ a : Tag k, (uniform n k).w (ω + Pi.single i (Pi.single r a)) *
        ∑ v, σ ((tags n k).knows D Sv (ω + Pi.single i (Pi.single r a))) v *
          (if (ω + Pi.single i (Pi.single r a) : Draw n k) i r = v r then 1 else 0) = (uniform n k).w ω := fun ω => by
      have hid := fun a : Tag k => hidden (k := k) (D := D) hi (s := Pi.single r a)
        (fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hr hj) _) ω
      simp only [hid, uniform, Pi.add_apply, Pi.single_eq_same, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← eq_neg_add_iff_add_eq]
      simp [σ1]
    rw [Finset.sum_congr rfl fun ω _ => inner ω, one] at key
    have card : ((univ : Finset (Tag k)).card : ℝ) = 2 ^ k := by simp
    rw [card] at key
    rw [inv_pow, ← eq_inv_of_mul_eq_one_right key]
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left ?_ (σ0 _ _)) (pos ω)
    split_ifs with h1 h2
    · rfl
    · exact absurd (of_decide_eq_true h1.1 t rfl) h2
    · exact zero_le_one
    · rfl
  · set T := Fintype.piFinset fun j : Fin (n + 1) => if j ∈ D then ({0} : Finset (Tag k)) else univ
    have card : (2 : ℝ) ^ ((n + 1 - f) * k) ≤ T.card := by
      have : T.card = (2 ^ k) ^ (n + 1 - D.card) := by
        simp only [T, Fintype.card_piFinset, apply_ite Finset.card, card_singleton, card_univ, Fintype.card_fun, ZMod.card,
          Fintype.card_fin]
        rw [Finset.prod_ite]; simp [Finset.filter_not, Finset.card_sdiff]
      rw [this, ← pow_mul, mul_comm k]
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by omega))
    rw [Real.rpow_natCast, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right card (@Space.law_nonneg _ _ _ _ (_) _ _)).trans (@spread _ _ _ (_) _ i T (fun s hs =>
      hidden hi fun j hj => by simpa [hj] using Fintype.mem_piFinset.1 hs j) z v)

theorem met : Met := fun n f k => by
  refine ⟨meets n f k, fun hf => ?_, fun r => (condH_le _ _ _).trans_eq ?_, fun i Sv => (condH_le _ _ _).trans_eq ?_⟩
  · have : (2⁻¹ : ℝ) ^ ((n + 1 - f) * k) ≤ 2⁻¹ ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))
    rw [Real.rpow_natCast, one_div, Real.log_inv, le_neg]
    refine (Real.log_le_log (y := 2 * 2⁻¹ ^ k) (by positivity) (by linarith)).trans_eq ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_inv]; ring
  · simp; ring
  · simp; ring

theorem atSize : AtSize := by
  obtain ⟨m, lo, _⟩ := met 24 8 128
  obtain ⟨st, vt⟩ := judgedAlone _ _ _ _ _ _ _ m.1 m.2.1 m.2.2
  have lo := lo (by norm_num)
  refine ⟨fun r => le_trans ?_ (st r (by norm_num)), fun i Sv hi hc => ?_⟩
  · push_cast at lo ⊢; linarith
  · obtain ⟨R, hR, cR⟩ := Finset.exists_subset_card_eq (show 8 ≤ Sv.card by omega)
    refine le_trans ?_ (vt i Sv R hi hR cR hc.le)
    push_cast at lo ⊢; linarith

theorem sharp : Sharp := by
  obtain ⟨m, lo, st, vt⟩ := met 2 1 4
  have := Real.log_pos one_lt_two
  have lo := lo (by norm_num)
  refine ⟨by simp only [Claim, Raised, Meets, add_zero, and_imp], fun R => ?_, fun R => ?_⟩
  · have := ((R _ _ _ _ _ _ _ m).1 0 le_rfl).trans (st 0)
    push_cast at *; linarith
  · have := ((R _ _ _ _ _ _ _ m).2 0 {1} {1} (by decide) le_rfl rfl (by decide)).trans (vt 0 _)
    push_cast at *; linarith

end Freshet.Witness.Judged
