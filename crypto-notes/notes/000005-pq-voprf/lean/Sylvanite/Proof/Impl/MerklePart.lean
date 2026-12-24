import Sylvanite.Proof.Impl.Merkle
/-! Subtrees: `build_part` computes one and `put_part` copies it into the whole tree. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Merkle
open Sylvanite.Merkle

theorem build_level_spec (tag : U64) (w : Usize) (t : Slice Dg) (h4 : 4 ∣ w.val) (hl : 4 * w.val ≤ t.val.length) :
    merkle.build_level tag w t ⦃ r => r.val.length = t.val.length ∧
      (∀ k, 2 * w.val ≤ k → treeV r.val k = treeV t.val k) ∧ ∀ k, w.val ≤ k → k < 2 * w.val →
        treeV r.val k = nodeF tag k (treeV t.val (2 * k)) (treeV t.val (2 * k + 1)) ⦄ := by
  unfold merkle.build_level merkle.build_level_loop
  apply loop.spec_decr_nat (fun (p : Slice Dg × Usize) => 2 * w.val - p.2.val)
    (fun p => p.1.val.length = t.val.length ∧ 4 ∣ p.2.val ∧ w.val ≤ p.2.val ∧ p.2.val ≤ 2 * w.val ∧
      (∀ k, 2 * w.val ≤ k → treeV p.1.val k = treeV t.val k) ∧ ∀ k, w.val ≤ k → k < p.2.val →
        treeV p.1.val k = nodeF tag k (treeV t.val (2 * k)) (treeV t.val (2 * k + 1)))
  · rintro ⟨u, j⟩ ⟨a1, a2, a3, a4, a5, a6⟩
    dsimp only at a1 a2 a3 a4 a5 a6 ⊢
    have := u.property
    unfold merkle.build_level_loop.body
    step as ⟨e, he⟩
    split
    · have hj : j.val < e.val := by scalar_tac
      step as ⟨d, hd⟩
      step with aidx as ⟨d0, f0⟩
      step with supd as ⟨u0, l0, g0⟩
      step with aidx as ⟨d1, f1⟩
      step as ⟨j1, e1⟩
      step with supd as ⟨u1, l1, g1⟩
      step with aidx as ⟨d2, f2⟩
      step as ⟨j2, e2⟩
      step with supd as ⟨u2, l2, g2⟩
      step with aidx as ⟨d3, f3⟩
      step as ⟨j3, e3⟩
      step with supd as ⟨u3, l3, g3⟩
      step as ⟨j4, e4⟩
      have key : ∀ k, k < j.val ∨ j.val + 4 ≤ k → treeV u3.val k = treeV u.val k := fun k hk => by
        rw [g3, g2, g1, g0]
        iterate 4 rw [Function.update_of_ne (by omega)]
      refine ⟨by omega, by omega, by omega, by omega, fun k hk => ?_, fun k h1 h2 => ?_, by omega⟩
      · rw [key k (by omega), a5 k hk]
      · by_cases hk : k < j.val
        · rw [key k (.inl hk), a6 k h1 hk]
        · obtain ⟨l, rfl⟩ : ∃ l, k = j.val + l := ⟨k - j.val, by omega⟩
          have hl : l < 4 := by omega
          rw [← a5 (2 * _) (by omega), ← a5 (2 * _ + 1) (by omega),
            ← hd l hl, g3, g2, g1, g0, e1, e2, e3, f0, f1, f2, f3]
          interval_cases l <;> simp
    · have hj : j.val = 2 * w.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨a1, a5, hj ▸ a6⟩
  · exact ⟨rfl, h4, le_rfl, by simp only; omega, fun _ _ => rfl, fun k h1 h2 => by simp only at h2; omega⟩

/-- Levels `lo..=hi` of the subtree `t` hold the nodes of `G` below node `top`. -/
def SubOk (G : ℕ → Digest) (top lo hi : ℕ) (t : List Dg) : Prop :=
  ∀ j, lo ≤ j → j ≤ hi → ∀ x < 2 ^ j, treeV t (2 ^ j + x) = G (top * 2 ^ j + x)

theorem build_part_spec (tag : U64) (top : Usize) (t : Slice Dg) {G : ℕ → Digest} {L N : ℕ} (hL : 2 ≤ L)
    (hG : ∀ i, 1 ≤ i → i < N → G i = nodeF tag i (G (2 * i)) (G (2 * i + 1)))
    (h1 : 1 ≤ top.val) (hN : (top.val + 1) * 2 ^ L ≤ 2 * N) (hb : N ≤ 2 ^ 16)
    (hl : t.val.length = 2 * 2 ^ L) (ht : SubOk G top.val L L t.val) :
    merkle.build_part tag top t ⦃ r => r.val.length = 2 * 2 ^ L ∧ SubOk G top.val 2 L r.val ⦄ := by
  unfold merkle.build_part
  step as ⟨w0, hw0⟩
  have um := usize_big
  unfold merkle.build_part_loop
  apply loop.spec_decr_nat (fun (p : Slice Dg × Usize) => p.2.val)
    (fun p => p.1.val.length = 2 * 2 ^ L ∧ ∃ j, 1 ≤ j ∧ j < L ∧ p.2.val = 2 ^ j ∧ SubOk G top.val (j + 1) L p.1.val)
  · rintro ⟨u, w⟩ ⟨a1, j, j1, j2, a2, a3⟩
    dsimp only at a1 a2 a3 ⊢
    unfold merkle.build_part_loop.body
    have p1 : 2 ^ (j + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) j2
    have p2 : (top.val + 1) * 2 ^ (j + 1) ≤ 2 * N := (Nat.mul_le_mul_left _ p1).trans hN
    rw [pow_succ, ← a2] at p1 p2
    obtain ⟨s, hs⟩ : ∃ s, top.val = s + 1 := ⟨top.val - 1, by omega⟩
    have p3 : s * w.val + 2 * w.val ≤ N := by rw [hs] at p2; nlinarith
    split
    · have hw : 4 ≤ w.val := by scalar_tac
      have j3 : 2 ≤ j := by
        by_contra c
        have : j = 1 := by omega
        subst this; omega
      step as ⟨i, hi⟩
      have hi : i.val = s := by omega
      step with Usize.mul_spec (x := i) (y := w) (by rw [hi]; omega) as ⟨i1, hi1⟩
      step as ⟨tg, htg⟩
      step with build_level_spec tg w u (a2 ▸ Nat.pow_dvd_pow 2 j3) (by omega) as ⟨r, r1, r2, r3⟩
      step as ⟨w1, hw1⟩
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      refine ⟨r1.trans a1, ⟨k, by omega, by omega, by rw [hw1, a2, pow_succ]; omega, fun j' b1 b2 x hx => ?_⟩, by omega⟩
      rcases Nat.eq_or_lt_of_le b1 with rfl | b
      · rw [← a2] at hx ⊢
        have c0 := a3 _ le_rfl j2 (2 * x) (by rw [pow_succ, ← a2]; omega)
        have c1 := a3 _ le_rfl j2 (2 * x + 1) (by rw [pow_succ, ← a2]; omega)
        rw [pow_succ, ← a2] at c0 c1
        have q : top.val * w.val = s * w.val + w.val := by rw [hs]; ring
        rw [r3 _ (by omega) (by omega), hG _ (by omega) (by omega),
          show 2 * (w.val + x) = w.val * 2 + 2 * x by omega, add_assoc, c0, c1,
          show 2 * (top.val * w.val + x) = top.val * (w.val * 2) + 2 * x by ring, add_assoc]
        simp only [nodeF, Hash.node]
        congr 1
        rw [htg, hi1, hi, q, BitVec.add_assoc, ← BitVec.ofNat_add, add_assoc]
      · have : 2 ^ (k + 1 + 1) ≤ 2 ^ j' := Nat.pow_le_pow_right (by omega) b
        rw [pow_succ, ← a2] at this
        rw [r2 _ (by omega)]; exact a3 _ b b2 x hx
    · have hw : w.val < 4 := by scalar_tac
      have : j = 1 := by
        by_contra c
        have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      subst this
      simp only [WP.spec_ok]
      exact ⟨a1, a3⟩
  · obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    refine ⟨hl, k, by omega, by omega, ?_, ht⟩
    simp only [hw0, Slice.len_val, Slice.length, hl, pow_succ]; omega

/-- Every entry that `put_part` writes gets its value in `G`. -/
theorem put_part_spec (tree : Slice Dg) (top : Usize) (t : Slice Dg) {G : ℕ → Digest} {L : ℕ} (hL : 2 ≤ L)
    (hN : (top.val + 1) * 2 ^ L ≤ tree.val.length) (hb : tree.val.length ≤ 2 ^ 20) (h1 : 1 ≤ top.val)
    (hl : t.val.length = 2 * 2 ^ L) (ht : SubOk G top.val 2 L t.val) :
    merkle.put_part tree top t ⦃ r => r.val.length = tree.val.length ∧
      (∀ k, treeV tree.val k = G k → treeV r.val k = G k) ∧
      ∀ j, 2 ≤ j → j ≤ L → ∀ x < 2 ^ j, treeV r.val (top.val * 2 ^ j + x) = G (top.val * 2 ^ j + x) ⦄ := by
  have um := usize_big
  have pL : 2 * 2 ^ L ≤ 2 ^ 20 := by nlinarith [Nat.zero_le (2 ^ L)]
  unfold merkle.put_part merkle.put_part_loop
  apply loop.spec_decr_nat (fun (p : Slice Dg × Usize) => 2 * 2 ^ L - p.2.val)
    (fun p => p.1.val.length = tree.val.length ∧ (∀ k, treeV tree.val k = G k → treeV p.1.val k = G k) ∧
      ∃ i, 2 ≤ i ∧ i ≤ L + 1 ∧ p.2.val = 2 ^ i ∧
      ∀ j, 2 ≤ j → j < i → ∀ x < 2 ^ j, treeV p.1.val (top.val * 2 ^ j + x) = G (top.val * 2 ^ j + x))
  · rintro ⟨u, w⟩ ⟨a1, a2, i, i1, i2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    unfold merkle.put_part_loop.body
    dsimp only
    split
    · have hw : w.val < 2 * 2 ^ L := by scalar_tac
      have i3 : i ≤ L := by
        by_contra c
        have : i = L + 1 := by omega
        subst this; rw [pow_succ] at a3; omega
      have p1 : w.val ≤ 2 ^ L := a3 ▸ Nat.pow_le_pow_right (by omega) i3
      have p0 : 0 < w.val := by rw [a3]; positivity
      have p2 : (top.val + 1) * w.val ≤ tree.val.length := (Nat.mul_le_mul_left _ p1).trans hN
      have p3 : top.val * w.val + w.val ≤ tree.val.length := by rwa [add_mul, one_mul] at p2
      have p4 : top.val ≤ top.val * w.val := Nat.le_mul_of_pos_right _ p0
      step as ⟨s, hs⟩
      step as ⟨t1, ht1⟩
      step with Usize.mul_spec (x := t1) (y := w) (by rw [ht1]; omega) as ⟨e, he⟩
      rw [ht1, add_mul, one_mul] at he
      step as ⟨s1, back, b1, b2, b3⟩
      step as ⟨w2, hw2⟩
      step as ⟨s2, c1, c2⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s1 s2 (by omega) as ⟨s3, hs3⟩
      step as ⟨w1, hw1⟩
      subst hs3
      have l3 : s3.val.length = w.val := by scalar_tac
      have new : ∀ k, (s.val ≤ k ∧ k < s.val + w.val) → treeV (back s3).val k = G k := fun k hk => by
        obtain ⟨x, rfl⟩ : ∃ x, k = s.val + x := ⟨k - s.val, by omega⟩
        have := ht i i1 i3 x (by omega)
        rw [← a3, ← hs] at this
        rw [← this, b3, Slice.setSlice!_val, treeV, treeV, List.getElem!_setSlice!_middle _ _ _ _ (by omega), c1,
          Nat.add_sub_cancel_left, List.getElem!_slice _ _ _ _ (by omega)]
      have old : ∀ k, treeV u.val k = G k → treeV (back s3).val k = G k := fun k hk => by
        by_cases c : s.val ≤ k ∧ k < s.val + w.val
        · exact new k c
        · rw [← hk, b3, Slice.setSlice!_val, treeV, treeV, List.getElem!_setSlice!_same _ _ _ _ (by omega)]
      refine ⟨by rw [b3, Slice.setSlice!_val, List.length_setSlice!, a1], fun k hk => old k (a2 k hk),
        ⟨i + 1, by omega, by omega, by rw [hw1, a3, pow_succ], fun j j1 j2 x hx => ?_⟩, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 j2 with c | rfl
      · exact old _ (a4 j j1 c x hx)
      · exact new _ (by rw [← a3] at hx ⊢; omega)
    · have hw : ¬ w.val < 2 * 2 ^ L := by scalar_tac
      have : i = L + 1 := by
        by_contra c
        have : 2 ^ i ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
        have : 0 < 2 ^ L := by positivity
        omega
      subst this
      simp only [WP.spec_ok]
      exact ⟨a1, a2, fun j j1 j2 => a4 j j1 (by omega)⟩
  · exact ⟨rfl, fun _ h => h, 2, le_rfl, by omega, rfl, fun j j1 j2 => by omega⟩

end Sylvanite.Impl.Merkle
