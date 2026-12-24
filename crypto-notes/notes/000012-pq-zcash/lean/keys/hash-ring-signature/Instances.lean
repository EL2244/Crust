import CheckCombination

/-! Closed instances of Lemma 2 at the parameters of P1: the field of 2^128 elements, 2^26 rows, values of 52 bits. -/
open Finset
namespace RingRelationChecks

abbrev F128 := GaloisField 2 128
noncomputable local instance : Fintype F128 := Fintype.ofFinite _
abbrev TabP1 := Tab F128 (Fin 75) (Fin 46) (Fin 75) Unit (Fin (2 ^ 26)) 3 2
abbrev InpP1 := Inp F128 (Fin 75) (Fin 46) Unit

theorem card_F128 : Fintype.card F128 = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)

theorem emb_inj {K : Type*} [Field K] [CharP K 2] {θ : ℕ → K} {N a b : ℕ} (h : Indep (range N) θ) (ha : a < 2 ^ N)
    (hb : b < 2 ^ N) (e : emb θ N a = emb θ N b) : a = b := by
  have z : ∑ i ∈ range N, θ i * bk (a.testBit i ^^ b.testBit i) = 0 := by
    simp only [← bk_add, mul_add, sum_add_distrib]
    exact CharTwo.add_eq_zero.mpr e
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases x : i < N
  · simpa using indep_bits h _ z i (mem_range.mpr x)
  · have p : 2 ^ N ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le p), Nat.testBit_lt_two_pow (hb.trans_le p)]

/-- A full table with distinct points. Every row has an honest input, for which Γ vanishes, and an input with the
same selectors and a point off the table, for which Γ vanishes for at most 5 / 2^128 of the challenges. -/
theorem ring_P1 : ∃ t : TabP1, t.rows = univ ∧ t.Z.Injective ∧ ∀ E,
    (∃ w : InpP1, t.top E = w.S ∧ t.bot E = w.S' ∧ t.Z E = w.α ∧ ∀ x, comb (three t w (memRing t w)) x = 0) ∧
    ∃ w : InpP1, t.top E = w.S ∧ t.bot E = w.S' ∧ (∀ E ∈ t.rows, t.Z E ≠ w.α) ∧
      frac (fun x => comb (three t w (memRing t w)) x = 0) ≤ 5 / 2 ^ 128 := by
  obtain ⟨-, ⟨θ, hθ⟩, -, T⟩ := instance_P1 (k := 2) (n := 26) rfl
  obtain ⟨t, r, z, -⟩ := T (fun E e => e.elim (emb θ (2 * 26) E) fun _ => 0) 0 0
  refine ⟨t, r, fun a b e => ?_, fun E => ⟨⟨⟨t.top E, t.bot E, t.Z E, 0⟩, rfl, rfl, rfl,
    ring_complete t _ (r ▸ mem_univ E) rfl rfl rfl⟩, ?_⟩⟩
  · rw [z] at e
    exact Fin.ext (emb_inj hθ (by omega) (by omega) (congrFun e none))
  · have n : ∀ E ∈ t.rows, t.Z E ≠ 1 := fun E _ e => by
      rw [z] at e; exact zero_ne_one (α := F128) (congrFun e (some ()))
    refine ⟨⟨t.top E, t.bot E, 1, 0⟩, rfl, rfl, n, (ring_sound t _ n).trans (le_of_eq ?_)⟩
    rw [card_F128]; norm_num

/-- Two real inputs of values 7 and 5 in a full table, and the public amount 1. With outputs 8 and 3 all hypotheses
of tx_complete hold. With outputs 9 and 3, and any carries, those of tx_sound do. -/
def TxInstance (k n : ℕ) : Prop :=
    ∃ (θ : ℕ → F128) (β : ℕ × ℕ → F128) (t : TabP1) (w : Fin 2 → InpP1) (A : Add),
      t.rows = univ ∧ Indep (range (k * n)) θ ∧ Indep (range n ×ˢ range 2) β ∧
      (∀ s, ∃ E, On t (w s) E (emb θ (k * n) (![7, 5] s)) ∧ t.top E = (w s).S ∧ t.bot E = (w s).S') ∧
      (A.o1 = 8 ∧ A.o2 = 3 ∧ A.v1 = 7) ∧ Fits k n A 1 ∧ (∀ j, A.cy j = low k n A j / 2 ^ (k * j)) ∧
      (∀ x, comb (tx t k n A w θ β) x = 0) ∧
      ∀ cy, let B : Add := { A with o1 := 9, cy := cy }
        Fits k n B 1 ∧ ¬ IsTrue t k n B 1 w θ ∧ frac (fun x => comb (tx t k n B w θ β) x = 0) ≤ 5 / 2 ^ 128

theorem tx_instance {k n : ℕ} (hk : k = 1 ∨ k = 2) (h : k * n = 52) : TxInstance k n := by
  obtain ⟨-, ⟨θ, hθ⟩, ⟨β, hβ⟩, T⟩ := instance_P1 h
  obtain ⟨t, r, z, y, c⟩ := T (fun E e => e.elim (emb θ (k * n) E) fun _ => 0)
    (fun E e => e.elim 1 fun _ => emb θ (k * n) E) fun E => emb θ (k * n) E + 1
  have l : ∀ v < 2 ^ 26, v < 2 ^ (k * n) := fun v x => by rw [h]; omega
  obtain ⟨A, a1, a2, a3, f, cy⟩ := fits_exists (o1 := 8) (o2 := 3) (v1 := 7) (net := 1) hk
    (Nat.pos_of_ne_zero (by rintro rfl; simp at h)) (l _ (by omega)) (l _ (by omega)) (l _ (by omega))
    (by rw [h]; norm_num) (by rw [h]; norm_num)
  let E : Fin 2 → Fin (2 ^ 26) := ![⟨7, by omega⟩, ⟨5, by omega⟩]
  let w : Fin 2 → InpP1 := fun s => ⟨t.top (E s), t.bot (E s), fun e => t.Z (E s) e + t.χ (E s) e * 1, 1⟩
  have on : ∀ s, On t (w s) (E s) (emb θ (k * n) (![7, 5] s)) := fun s =>
    ⟨r ▸ mem_univ _, fun e => by simp only [w, add_assoc, CharTwo.add_self_eq_zero, add_zero], by
      simp only [w, c, add_assoc, CharTwo.add_self_eq_zero, add_zero]; fin_cases s <;> rfl⟩
  refine ⟨θ, β, t, w, A, r, hθ, hβ, fun s => ⟨E s, on s, rfl, rfl⟩, ⟨a1, a2, a3⟩, f, cy,
    tx_complete t (by omega) f w θ hβ (v2 := 5) (l _ (by omega)) (by rw [a1, a2, a3]; norm_num) cy
      fun s => .inl ⟨E s, a3 ▸ on s, rfl, rfl⟩, fun cy' => ?_⟩
  intro B
  have g : Fits k n B 1 := ⟨f.hk, f.hn, l 9 (by omega), f.o2, f.v1, f.f, f.φ, f.net⟩
  have no : ¬ IsTrue t k n B 1 w θ := fun ⟨v, _, b, o⟩ => by
    have : v = 6 := by simp only [B, a2, a3] at b; omega
    subst this
    rcases o 1 with ⟨R, -, p, q⟩ | ⟨-, q⟩
    · have p : emb θ (k * n) R = emb θ (k * n) (E 1) := by
        simpa only [w, z, y, Option.elim, add_assoc, CharTwo.add_self_eq_zero, add_zero] using p none
      have q : emb θ (k * n) (![B.v1, 6] 1) = emb θ (k * n) R := by
        simpa only [w, c, add_assoc, CharTwo.add_self_eq_zero, add_zero] using q
      exact absurd (emb_inj hθ (l 6 (by omega)) (l 5 (by omega)) (q.trans p)) (by omega)
    · simp at q
  refine ⟨g, no, (tx_sound t g w hθ hβ no).trans (le_of_eq ?_)⟩
  rw [card_F128]; norm_num

/-- Both chunk widths. -/
theorem tx_P1 : TxInstance 1 52 ∧ TxInstance 2 26 := ⟨tx_instance (.inl rfl) rfl, tx_instance (.inr rfl) rfl⟩
end RingRelationChecks
#print axioms RingRelationChecks.ring_P1
#print axioms RingRelationChecks.tx_P1
