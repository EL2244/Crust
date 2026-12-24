import Sylvanite.Proof.Impl.NizkPkFold
/-! The Gram vector and the bit decompositions of the key certificate. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk KeyLayout
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq}

theorem gram_spec (h : Zq.WF z q) {t : ntt.Ntt} {logn : ℕ} {ψ : ZMod q} (ht : Ntt.Does t z q logn ψ)
    (g : params.Group) (xs : Slice VecU) (deg : Usize) {r M} (c : ℕ → ZMod q) (hd : deg.val = 2 ^ logn)
    (hx : IsMat q r deg.val xs.val M) (hg : g.first.val + g.count.val ≤ r) (hc : g.count.val ≤ 2 ^ 15)
    (hv : ∀ i < deg.val, ∑ e ∈ Ico g.first.val (g.first.val + g.count.val), M e i * M e (deg.val - 1 - i) =
      ∑ j ∈ range deg.val, c j * nttPoint logn ψ i ^ j) :
    nizk_pk.gram z t g xs deg ⦃ o => IsVec q deg.val o.val c ⦄ := by
  unfold nizk_pk.gram
  step with AccVec.new_spec q as ⟨acc, ha⟩
  have l2 := hx.len
  have key : nizk_pk.gram_loop z g.first g.count xs acc g.first ⦃ a => AccVec.Rep q a deg.val g.count.val
      fun i => ∑ e ∈ Ico g.first.val (g.first.val + g.count.val), M e i * M e (deg.val - 1 - i) ⦄ := by
    clear hv hd
    unfold nizk_pk.gram_loop
    apply loop.spec_decr_nat (fun (p : zq.AccVec × Usize) => r - p.2.val)
      (fun p => g.first.val ≤ p.2.val ∧ p.2.val ≤ g.first.val + g.count.val ∧
        AccVec.Rep q p.1 deg.val (p.2.val - g.first.val)
          fun i => ∑ e ∈ Ico g.first.val p.2.val, M e i * M e (deg.val - 1 - i))
    · rintro ⟨a, e⟩ ⟨h0, h1, h2⟩
      dsimp only at h0 h1 h2 ⊢
      unfold nizk_pk.gram_loop.body
      have : xs.val.length ≤ Usize.max := xs.property
      step as ⟨i1, hi1⟩
      split
      · have he : e.val < g.first.val + g.count.val := by scalar_tac
        step with idx_spec as ⟨v, hv⟩
        have hr := hx.row e.val (by omega)
        rw [← hv, ← deref_val v] at hr
        step with reversed_spec _ hr as ⟨v1, hv1⟩
        rw [← deref_val v1] at hv1
        step with mac_isVec h h2 (by omega) _ _ hr hv1 as ⟨a1, ha1⟩
        step as ⟨e1, he1⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [he1, show e.val + 1 - g.first.val = e.val - g.first.val + 1 by omega]
        exact ha1.congr fun j _ => by rw [sum_Ico_succ_top h0]
      · simp only [WP.spec_ok]
        have : e.val = g.first.val + g.count.val := by scalar_tac
        rw [this, Nat.add_sub_cancel_left] at h2; exact h2
    · exact ⟨le_rfl, by simp, by simpa using ha⟩
  step with key as ⟨a, ha'⟩
  step with finish_isVec h ha' hc as ⟨b, hb⟩
  step with deref_mut_spec as ⟨s, back, hs, hback⟩
  have inv := ht.inv s 1 (fun _ => c) (by rw [hs, hb.len, hd, mul_one]) (hs ▸ hb.bd) fun i hi l hl => by
    obtain rfl : l = 0 := by omega
    rw [← hd] at hi ⊢
    rw [hs, mul_one, add_zero, hb.val i hi, hv i hi]
  step with inv as ⟨s1, k1, k2, k3⟩
  rw [hback]
  refine ⟨by rw [k1, hs, hb.len], k2, fun i hi => ?_⟩
  simpa using k3 i (hd ▸ hi) 0 one_pos

/-- Bit `u` of `v`. -/
def bitN (q v u : ℕ) : ZMod q := if v.testBit u then 1 else 0

theorem push_bits_spec (v : U64) (nb : Usize) (out : VecU) {n g} (ho : IsVec q n out.val g)
    (hl : n + nb.val ≤ Usize.max) :
    nizk_pk.push_bits v nb out ⦃ x o => x.val = v.val / 2 ^ nb.val ∧
      IsVec q (n + nb.val) o.val (glue n g (bitN q v.val)) ⦄ := by
  unfold nizk_pk.push_bits nizk_pk.push_bits_loop
  have hq := (Fact.out : q.Prime).two_le
  apply loop.spec_decr_nat (fun (p : VecU × U64 × Usize) => nb.val - p.2.2.val)
    (fun p => p.2.2.val ≤ nb.val ∧ p.2.1.val = v.val / 2 ^ p.2.2.val ∧
      IsVec q (n + p.2.2.val) p.1.val (glue n g (bitN q v.val)))
  · rintro ⟨o, x, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold nizk_pk.push_bits_loop.body
    split
    · have hi : i.val < nb.val := by scalar_tac
      step as ⟨b, hb⟩
      have hb' : b.val = x.val % 2 := by rw [hb]; simp [Nat.and_one_is_mod]
      have := h3.len
      step as ⟨o1, ho1⟩
      step as ⟨x1, hx1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hx1, hi1, h2, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ]; rfl
      · rw [ho1, hi1, ← add_assoc]
        refine h3.push (by omega) ?_
        rw [glue_right, bitN, Nat.testBit_eq_decide_div_mod_eq, ← h2, hb']
        rcases Nat.mod_two_eq_zero_or_one x.val with e | e <;> simp [e]
    · simp only [WP.spec_ok]
      have : i.val = nb.val := by scalar_tac
      exact this ▸ ⟨h2, h3⟩
  · exact ⟨by simp, by simp, by simpa using ho.congr fun i hi => (glue_left _ _ hi).symm⟩

theorem or_zero (a b c : U64) (h : c.val = (a ||| b).val) : c.val = 0 ↔ a.val = 0 ∧ b.val = 0 := by
  rw [h]; simp

theorem embedding_bits_spec (h : Zq.WF z q) (cos : Slice VecU) (bd : Slice U64) (nb : Usize) (g : Slice U64)
    (out : VecU) {H n C bf gf f} (hc : IsMat q H H cos.val C) (hb : IsVec q H bd.val bf) (hg : IsVec q H g.val gf)
    (ho : IsVec q n out.val f) (hH : H ≤ 2 ^ 15) (hl : n + H * nb.val ≤ Usize.max) :
    nizk_pk.embedding_bits z cos bd nb g out ⦃ x o =>
      (x.val = 0 ↔ ∀ i < H, (bf i - ∑ j ∈ range H, C i j * gf j).val < 2 ^ nb.val) ∧
      IsVec q (n + H * nb.val) o.val (glue n f fun p =>
        bitN q (bf (p / nb.val) - ∑ j ∈ range H, C (p / nb.val) j * gf j).val (p % nb.val)) ⦄ := by
  unfold nizk_pk.embedding_bits nizk_pk.embedding_bits_loop
  have l1 := hc.len; have l2 := hb.len
  apply loop.spec_decr_nat (fun (p : VecU × U64 × Usize) => H - p.2.2.val)
    (fun p => p.2.2.val ≤ H ∧
      (p.2.1.val = 0 ↔ ∀ i < p.2.2.val, (bf i - ∑ j ∈ range H, C i j * gf j).val < 2 ^ nb.val) ∧
      IsVec q (n + p.2.2.val * nb.val) p.1.val (glue n f fun p =>
        bitN q (bf (p / nb.val) - ∑ j ∈ range H, C (p / nb.val) j * gf j).val (p % nb.val)))
  · rintro ⟨o, x, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold nizk_pk.embedding_bits_loop.body
    dsimp only
    split
    · have hi : i.val < H := by clear h2; scalar_tac
      have hm : (i.val + 1) * nb.val ≤ H * nb.val := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at hm
      step with idx_spec as ⟨b, hb1⟩
      step with idx_spec as ⟨v, hv⟩
      have hr := hc.row _ hi
      rw [← hv, ← deref_val v] at hr
      have hb2 := hb1 ▸ hb.get hi
      step with dot_isVec h _ g hr hg le_rfl hH as ⟨d, hd, hd'⟩
      step with sub_spec h b d hb2.1 hd as ⟨u, hu, hu'⟩
      have hu2 : u.val = (bf i.val - ∑ j ∈ range H, C i.val j * gf j).val := by
        rw [← hb2.2, ← hd', ← hu', ZMod.val_cast_of_lt hu]
      step with push_bits_spec u nb o h3 (by omega) as ⟨y, o1, hy, ho1⟩
      step as ⟨x1, hx1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [or_zero _ _ _ hx1, h2, hy, hi1, Nat.div_eq_zero_iff_lt (by positivity), hu2]
        exact ⟨fun ⟨a, b⟩ j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
          exacts [a j c, b], fun a => ⟨fun j hj => a j (by omega), a _ (by omega)⟩⟩
      · rw [hi1, Nat.succ_mul, ← add_assoc]
        refine ho1.congr fun k hk => ?_
        by_cases c : k < n + i.val * nb.val
        · exact glue_left _ _ c
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
          have hj : j < nb.val := by omega
          rw [glue_right, add_assoc, glue_right, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod,
            Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero, hu2]
    · simp only [WP.spec_ok]
      have : i.val = H := by clear h2; scalar_tac
      rw [this] at h2 h3; exact ⟨h2, h3⟩
  · exact ⟨by simp, by simp, by simpa using ho.congr fun i hi => (glue_left _ _ hi).symm⟩

end Sylvanite.Impl
