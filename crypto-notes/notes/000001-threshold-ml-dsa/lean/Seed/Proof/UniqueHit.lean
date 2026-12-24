import Seed.Proof.UniqueSet
/-! # The chance of a false fit at one call: after the coin by the mask, and at the coin by universality -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Uq
open Classical Finset Setup
open scoped ENNReal
variable {F S U V P K Y : Type} [Field F] {p : Setup F S U V P} {rule : Rule p K} {xs : List (p.Call K)}

theorem mem_filter' {α : Type} {q : α → Prop} {i : DecidablePred q} {A : Finset α} {a : α} :
    a ∈ @filter α q i A ↔ a ∈ A ∧ q a := mem_filter
/-- Under the coin g the pair y, which is no zero pad, has the check value zero. -/
def Spoils (v : V) (y : p.Pair v) (g : p.Coin) : Prop := y.2 + p.mac v g y.1 = 0 ∧ y.1 ≠ 0
/-- The key k fits its entry and gives a false point. -/
def Falsely (ω : p.Draws K Y) (s : S) (D : p.Deal) (X : p.Fix K) (v : V) (j h : F) (k : K) : Prop :=
  Spoils v (gap ω s D X v j h k) (coin ω s D 0)

variable {ω : p.Draws K Y} {s : S} {D : p.Deal} {X : p.Fix K} {v : V} {j h : F} {k : K} {N : ℕ} {ε : ℝ}

theorem falsely_of (h1 : Fits ω s D X v j h k) (h2 : gives ω s D X v j h k ≠ (column ω s D v j h).1) :
    Falsely ω s D X v j h k := by
  refine ⟨?_, fun e => h2 ?_⟩
  · change check ω s D v (gap ω s D X v j h k) = 0
    revert h1
    unfold Fits entry gap
    split_ifs <;> simp only [check_sub, sub_eq_zero, imp_self]
  · rw [← sub_eq_zero, ← e]
    unfold gives entry gap
    split_ifs with h0
    · subst h0
      simp only [point, Prod.fst_sub]
      abel
    · simp only [Prod.fst_sub]
      abel

theorem card_le_of_universal {G A B : Type} [Fintype G] [Nonempty G] [AddCommGroup A] [Module F A] [AddCommGroup B]
    [Module F B] {mac : G → A →ₗ[F] B} (hu : Universal mac ε) {d : A} (hd : d ≠ 0) (y : B) :
    (#{g | mac g d = y} : ℝ) ≤ ε * Fintype.card G := by
  have := hu d y hd
  rw [share, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at this
  convert this
/-- No universal family beats a uniform value. -/
theorem one_le_of_universal {G A B : Type} [Fintype G] [Nonempty G] [AddCommGroup A] [Module F A] [AddCommGroup B]
    [Module F B] [Fintype B] {mac : G → A →ₗ[F] B} (hu : Universal mac ε) {d : A} (hd : d ≠ 0) :
    1 ≤ ε * Fintype.card B := by
  have h1 : (Fintype.card G : ℝ) = ∑ y : B, (#{g | mac g d = y} : ℝ) := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun g => mac g d) (t := univ) fun _ _ => mem_univ _]
    push_cast
    congr!
  have h2 : ∑ y : B, (#{g | mac g d = y} : ℝ) ≤ ∑ _y : B, ε * Fintype.card G :=
    sum_le_sum fun y _ => card_le_of_universal hu hd y
  rw [← h1, sum_const, card_univ, nsmul_eq_mul] at h2
  have h3 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  nlinarith

/-- From a count times c to a count times a chance. -/
theorem le_of_mul_card {a m b c : ℕ} {e : ℝ≥0∞} (hc : 0 < c) (h : (a : ℝ≥0∞) * c ≤ m * b) (r : ℕ)
    (hm : (m : ℝ≥0∞) ≤ r * e * c) : (a : ℝ≥0∞) ≤ r * e * b := by
  refine (ENNReal.mul_le_mul_iff_left (c := c) (by exact_mod_cast hc.ne') (by simp)).1 (h.trans ?_)
  rw [mul_right_comm _ (b : ℝ≥0∞)]
  gcongr

/-- The set A holds, with each ω, the draws with its secrets and its table H(key; ·) that answer alike along xs. -/
def Shut (rule : Rule p K) (real : Bool) (xs : List (p.Call K)) (A : Finset (p.Draws K Y)) : Prop :=
  ∀ ω ∈ A, ∀ ω' : p.Draws K Y, ω'.secret = ω.secret → ω'.key = ω.key →
    (∀ x ys, x :: ys <:+ xs → rep rule real ω' ys x = rep rule real ω ys x) → ω' ∈ A
theorem Shut.of_whole {real : Bool} {A : Finset (p.Draws K Y)} (h : Tree.Whole (rep rule real) xs A) :
    Shut rule real xs A := fun ω hω ω' _ _ e => h ω hω ω' e

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]

/-- A first call of H(pad; ·) on a key that no honest party reads meets a uniform mask. -/
theorem late_le (hp : p.Ok N ε) (real : Bool) (hx : (s, v, j, h, k) ∉ padCalls xs) (A : Finset (p.Draws K Y))
    (hA : Shut rule real xs A) :
    (#{ω ∈ A | k ≠ trueKey ω s v j h ∧ Falsely ω s D X v j h k} : ℝ≥0∞) ≤ (1 : ℕ) * ENNReal.ofReal ε * #A := by
  rcases (A.filter fun ω => k ≠ trueKey ω s v j h ∧ Falsely ω s D X v j h k).eq_empty_or_nonempty with e | ⟨ω₀, hω₀⟩
  · simp [e]
  have h1 := one_le_of_universal (hp.2.2 v) (mem_filter.1 hω₀).2.2.2
  set A' := A.filter fun ω => k ≠ trueKey ω s v j h with hA'
  let B (ω : p.Draws K Y) : Finset p.Tag := {(ω.pad s v j h k).2 - check ω s D v (gap ω s D X v j h k)}
  have hB : ∀ ω ∈ A', ∀ b, B (setMask s v j h k ω b) = B ω := fun ω hω b => by
    have hk := (mem_filter.1 hω).2
    simp only [B, setMask_get, check_setMask hk, gap_setMask hk, check_add]
    simp only [check, map_zero, add_zero, singleton_inj]
    abel
  have := Tree.card_meets_le (fun ω : p.Draws K Y => (ω.pad s v j h k).2) (setMask s v j h k) (fun _ _ => setMask_get)
    (fun _ => setMask_self) (fun _ _ => setMask_setMask) A' (fun ω hω b => mem_filter.2
      ⟨hA ω (mem_filter.1 hω).1 _ rfl rfl (rep_setMask (mem_filter.1 hω).2 hx real), (mem_filter.1 hω).2⟩) B hB 1
    fun _ _ => (card_singleton _).le
  refine le_of_mul_card (m := 1) (c := Fintype.card p.Tag) Fintype.card_pos (le_trans ?_ (this.trans ?_)) 1 ?_
  · gcongr ?_ * _
    refine Nat.cast_le.2 (card_le_card fun ω hω => ?_)
    obtain ⟨hω, h1, h2⟩ := mem_filter.1 hω
    have : check ω s D v (gap ω s D X v j h k) = 0 := h2.1
    exact mem_filter'.2 ⟨mem_filter.2 ⟨hω, h1⟩, by simp [B, this]⟩
  · gcongr
    exact filter_subset _ _
  · rw [Nat.cast_one, one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hp.1, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1

/-- The keys that can fit falsely when the coin opens: those of the calls T, and the honest key at each place. -/
def cands (ω : p.Draws K Y) (s : S) (D : p.Deal) (X : p.Fix K) (T : Finset (S × V × F × F × K)) :
    Finset (V × F × F × K) := T.image (·.2) ∪
  (univ ×ˢ (p.committee s).biUnion fun j => (places D X j).image (j, ·)).image
    fun y : V × F × F => (y.1, y.2.1, y.2.2, trueKey ω s y.1 y.2.1 y.2.2)
theorem card_cands (hN : #(p.committee s) ≤ N) (hL : X.listed ⊆ p.committee s) (T : Finset (S × V × F × F × K)) :
    #(cands ω s D X T) ≤ #T + Fintype.card V * N ^ 2 := by
  refine (card_union_le _ _).trans (add_le_add card_image_le (card_image_le.trans ?_))
  rw [card_product, card_univ, sq]
  refine Nat.mul_le_mul_left _ ((card_biUnion_le_card_mul _ _ N fun j hj => card_image_le.trans ?_).trans
    (Nat.mul_le_mul_right _ hN))
  unfold places
  split_ifs
  · exact (card_pos.2 ⟨j, hj⟩).trans_le hN
  · exact (card_le_card hL).trans hN

/-- While at most f parties are corrupt the coin is uniform, and each key spoils a share ε of its values at most. -/
theorem early_le (hp : p.Ok N ε) (real : Bool) (hX : (after rule xs).fix s = none)
    (hD : (after rule xs).deal s = some D) (hf : #(corruptIn (after rule xs) s) ≤ p.f s)
    (hL : X.listed ⊆ p.committee s) (T : Finset (S × V × F × F × K)) (A : Finset (p.Draws K Y))
    (hA : Shut rule real xs A) :
    (#{ω ∈ A | ∃ t ∈ cands ω s D X T, Falsely ω s D X t.1 t.2.1 t.2.2.1 t.2.2.2} : ℝ≥0∞) ≤
      (#T + Fintype.card V * N ^ 2 : ℕ) * ENNReal.ofReal ε * #A := by
  obtain ⟨d1, d2, d3, d4⟩ := (inv_after xs s).2.1 D hD
  obtain ⟨h0, hN, hT⟩ := hp.2.1 s
  obtain ⟨i₀, i1, i2⟩ := exists_mem_notMem_of_card_lt_card (s := corruptIn (after rule xs) s) (t := D.dealers)
    (hf.trans_lt (hT.trans_le (d3 ▸ card_le_card d2)))
  have i3 : i₀ ∉ D.forged := fun e => i2 (d4 e)
  obtain ⟨c, hc⟩ := exists_lam (fun e => h0 (mem_filter.1 e).1) hf
  let B (ω : p.Draws K Y) : Finset p.Coin := (cands ω s D X T).biUnion fun t =>
    {g | Spoils t.1 (gap ω s D X t.1 t.2.1 t.2.2.1 t.2.2.2) g}
  set M := ⌊ε * Fintype.card p.Coin⌋₊
  have := Tree.card_meets_le (fun ω : p.Draws K Y => coin ω s D 0) (fun ω g => shift s i₀ c ω (g - coin ω s D 0))
    (fun _ _ => by simp [coin_shift i1 i3]) (fun _ => by simp [shift_zero])
    (fun _ _ _ => by simp [coin_shift i1 i3, shift_shift]) A
    (fun ω hω g => hA ω hω _ rfl rfl (rep_shift hX i2 hc real)) B
    (fun ω _ g => by simp only [B, gap_shift]; rfl) ((#T + Fintype.card V * N ^ 2) * M) fun ω _ => by
      refine (card_biUnion_le_card_mul _ _ M fun t _ => ?_).trans (Nat.mul_le_mul_right _ (card_cands hN hL T))
      set y := gap ω s D X t.1 t.2.1 t.2.2.1 t.2.2.2
      by_cases hy : y.1 = 0
      · exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun g _ e => e.2 hy)).trans_le (Nat.zero_le _)
      · refine Nat.le_floor (le_trans (Nat.cast_le.2 (card_le_card fun g hg => ?_))
          (card_le_of_universal (hp.2.2 t.1) hy (-y.2)))
        exact mem_filter'.2 ⟨mem_univ _, eq_neg_of_add_eq_zero_right (mem_filter.1 hg).2.1⟩
  refine le_of_mul_card (c := Fintype.card p.Coin) Fintype.card_pos (le_trans (le_of_eq ?_) this) _ ?_
  · congr 3
    ext ω
    rw [mem_filter', mem_filter']
    simp only [B, mem_biUnion, mem_filter, mem_univ, true_and, Falsely]
  · rw [Nat.cast_mul, mul_assoc]
    gcongr
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card p.Coin), ← ENNReal.ofReal_mul hp.1]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (mul_nonneg hp.1 (Nat.cast_nonneg _)))
end Seed.Uq
