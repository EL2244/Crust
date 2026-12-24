import Refine.Digest.Proof.Ring

/-! # Coins: bits, centred binomial draws and the draw of the trapdoor -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest Rust Result ControlFlow

@[step] theorem bit_spec (l : Slice U8) (i : Usize) (h : i.val / 8 < l.val.length) :
    trapdoor.bit l i ⦃ r => r.val = (l.val[i.val / 8]!.val.testBit (i.val % 8)).toNat ⦄ := by
  unfold trapdoor.bit
  step*
  have e1 : i5.val = i4.val := by rw [i5_post]; scalar_tac
  have e2 : i2 = l.val[i.val / 8]! := by rw [i2_post]; simp_lists [i1_post]
  rw [r_post, e1, i4_post, e2, i3_post, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]

/-- Coin j of the bytes, as 0 or 1. -/
def coinAt (l : List U8) (j : ℕ) : ℤ := (l[j / 8]!.val.testBit (j % 8)).toNat

theorem foldl_range'_add {M : Type} [AddCommMonoid M] (f : ℕ → M) (a : M) (s n : ℕ) :
    (List.range' s n).foldl (fun x j => x + f j) a = a + ∑ i ∈ range n, f (s + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range'_concat, List.foldl_concat, ih, sum_range_succ, add_assoc, Nat.one_mul]

/-- A centred binomial draw is the sum, over eta pairs from pair first on, of the first bit less the second. -/
@[step] theorem binomial_spec (eta : Usize) (l : Slice U8) (first : Usize)
    (h : 2 * (first.val + eta.val) ≤ 8 * l.val.length) (hl : l.val.length ≤ 2 ^ 16) :
    trapdoor.binomial eta l first ⦃ r => r.val < P ∧ (r.val : ZMod P) =
      ((∑ i ∈ range eta.val, (((l.val[2 * (first.val + i) / 8]!.val.testBit (2 * (first.val + i) % 8)).toNat : ℤ) -
        (l.val[(2 * (first.val + i) + 1) / 8]!.val.testBit ((2 * (first.val + i) + 1) % 8)).toNat) : ℤ) : ZMod P) ⦄ := by
  unfold trapdoor.binomial
  step as ⟨e, he⟩
  refine spec_mono (fold_loop _ (fun x : U64 => (x.val : ZMod P))
    (fun a j => a + ((coinAt l.val (2 * j) - coinAt l.val (2 * j + 1) : ℤ) : ZMod P))
    (fun _ x => x.val < P) _ _ _ (by scalar_tac) (by simp [P_val]) ?_ ?_) ?_
  · rintro j it it' x hj1 hj2 en hx
    unfold trapdoor.binomial_loop.body
    simp only [en, bind_tc_ok]
    have b1 : ∀ k : ℕ, (l.val[k / 8]!.val.testBit (k % 8)).toNat < P := fun k => by
      have := Bool.toNat_le (l.val[k / 8]!.val.testBit (k % 8)); rw [P_val]; omega
    step*
    refine ⟨x1, rfl, ?_, ‹_›⟩
    rw [x1_post, i3_post, i2_post, i6_post, i1_post, i5_post, i4_post]
    simp only [coinAt]
    push_cast
    ring
  · rintro it it' x en
    unfold trapdoor.binomial_loop.body
    simp only [en, bind_tc_ok]
    step*
  · rintro r ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [h1, foldl_range'_add, he, Nat.add_sub_cancel_left]
    simp [coinAt]

theorem reduced_of_get (a : Words256) (h : ∀ u < 256, a.val[u]!.val < P) : Reduced a := by
  have hl : a.val.length = 256 := a.property
  intro x hx
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hx
  have := h u (by omega)
  rwa [getElem!_pos a.val u hu] at this

/-- Polynomial number n of those that the bytes give, at 64 eta bytes each. -/
@[step] theorem small_spec (eta : Usize) (l : Slice U8) (n : Usize) (he : 0 < eta.val)
    (h : 64 * eta.val * (n.val + 1) ≤ l.val.length) (hl : l.val.length ≤ 2 ^ 16) :
    trapdoor.small eta l n ⦃ f => Reduced f ∧ poly f = _root_.Digest.Poly.map (Int.castRingHom (ZMod P)) (small (coins eta.val l.val n.val)) ⦄ := by
  unfold trapdoor.small
  have hp : eta.val * (n.val + 1) ≤ 1024 := by nlinarith
  have hn : n.val < 1024 := by nlinarith
  have hmax := usize_big
  refine spec_mono (fill_loop _ (fun u v => v.val < P ∧ (v.val : ZMod P) =
    ((small (coins eta.val l.val n.val) : RZ) ⟨u % 256, Nat.mod_lt _ (by norm_num)⟩ : ZMod P))
    _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro u it it' x _ hu e _ _
    unfold trapdoor.small_loop.body
    simp only [e, bind_tc_ok]
    have hu' : u.val < 256 := by simpa using hu
    have k1 : eta.val * (256 * n.val + u.val) ≤ 2 ^ 18 := by nlinarith
    have k2 : 2 * (eta.val * (256 * n.val + u.val) + eta.val) ≤ 8 * l.val.length := by nlinarith
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have k1' : eta.val * i1.val ≤ 2 ^ 18 := by rw [hi1, hi]; exact k1
    step as ⟨i2, hi2⟩
    have k2' : 2 * (i2.val + eta.val) ≤ 8 * l.val.length := by rw [hi2, hi1, hi]; exact k2
    step as ⟨i3, hi3, hi3'⟩
    step*
    refine ⟨i3, hi3, ?_, by rw [a_post]⟩
    rw [hi3']
    simp only [small, coins, Poly.of_apply, Nat.mod_eq_of_lt hu']
    push_cast
    rw [hi2, hi1, hi, ← Fin.sum_univ_eq_sum_range]
  · intro it it' x e
    unfold trapdoor.small_loop.body
    simp only [e, bind_tc_ok]
    step*
  · rintro r ⟨h1, _⟩
    refine ⟨reduced_of_get r fun u hu => (h1 u (by simp) (by simpa using hu)).1, ?_⟩
    ext u
    have := (h1 u.val (by simp) (by simp)).2
    simp only [Nat.mod_eq_of_lt u.isLt] at this
    simp only [poly, _root_.Digest.Poly.of_apply, _root_.Digest.Poly.map_apply, Int.coe_castRingHom]
    rw [this]

/-- A draw from CBD_η lies from -η to η. -/
theorem small_within {η : ℕ} (b : Coins η) : Within (-η) η (small b) := by
  intro u
  simp only [small, Poly.of_apply]
  have h1 : ∀ i, -1 ≤ (((b u i).1.toNat : ℤ) - (b u i).2.toNat) ∧ (((b u i).1.toNat : ℤ) - (b u i).2.toNat) ≤ 1 := by
    intro i; cases (b u i).1 <;> cases (b u i).2 <;> simp
  constructor
  · calc (-η : ℤ) = ∑ i : Fin η, (-1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (h1 i).1
  · calc _ ≤ ∑ i : Fin η, (1 : ℤ) := Finset.sum_le_sum fun i _ => (h1 i).2
      _ = η := by simp

@[step] theorem from_coins_loop_spec (c : Array U8 2048#usize) (x : Array Words256 32#usize) :
    trapdoor.Trapdoor.from_coins_loop ⟨0#usize, 32#usize⟩ c x ⦃ r =>
      ∀ i < 32, IsTransform r.val[i]! (_root_.Digest.Poly.map (Int.castRingHom (ZMod P)) (small (coins 1 c.val i))) ⦄ := by
  refine spec_mono (fill_loop _
    (fun i (v : Words256) => IsTransform v (_root_.Digest.Poly.map (Int.castRingHom (ZMod P)) (small (coins 1 c.val i))))
    _ _ _ (by simp) (by simp) ?_ ?_) fun r h i hi => h.1 i (by simp) (by simpa using hi)
  · intro i it it' y _ hi e _ _
    unfold trapdoor.Trapdoor.from_coins_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < 32 := by simpa using hi
    step as ⟨s, hs⟩
    have hsl : s.val = c.val := by rw [hs]; simp
    have hlen : s.val.length = 2048 := by rw [hsl]; exact c.property
    step with small_spec 1#usize s i (by simp) (by rw [hlen]; simp; omega) (by rw [hlen]; norm_num) as ⟨a, ha1, ha2⟩
    step as ⟨a1, h1⟩
    step as ⟨a2, h2⟩
    refine ⟨a1, ?_, by rw [h2]⟩
    rw [ha2, hsl] at h1
    exact h1
  · intro it it' y e
    unfold trapdoor.Trapdoor.from_coins_loop.body
    simp only [e, bind_tc_ok]
    step*

@[step] theorem from_coins_spec (c : Array U8 2048#usize) : trapdoor.Trapdoor.from_coins c ⦃ k =>
    HoldsTrapdoor k (.of fun r t => small (coins 1 c.val (16 * r.val + t.val))) ⦄ := by
  unfold trapdoor.Trapdoor.from_coins
  step as ⟨y, hy⟩
  intro r t
  exact hy _ (by have := r.isLt; have := t.isLt; omega)

end Refine.Digest
