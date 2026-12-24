import Refine.Pingo.Proof.Draws.Coins
/-! # of_coins -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Fx
open Rust.Scalar Wd Dr latent.direction
open Refine.Pingo.Fd (low lt64 c64 c128)
open Glaze.Fx (lt128)
open Squares (isqrt isqrt_nonneg isqrt_lt le_isqrt)
variable {s p w} (h : Holds s p w)

/-- Value i of z, as the model names it. -/
def zAt (w : Squares.Words) (j : Fin 129) (l : ℕ) : ℤ := w.scaled j (if l = 0 then w.x j else w.y j)
theorem word_val (x : U64) : (UScalar.hcast .I128 x).val = x.val := by
  have := lt64 x
  rw [s128]; exact bmod_of (k := 127) rfl (by omega) (by omega)
theorem small {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ 200) : |z| < 2 ^ 255 := by rw [abs_lt]; omega
theorem up_by (a : wide.Wide) (n : U32) (k : ℕ) (hn : n.val = k) (hk : k < 256) (h0 : 0 ≤ wv a * 2 ^ k) (h1 : wv a * 2 ^ k < 2 ^ 200) :
    wide.Wide.up a n ⦃ r => wv r = wv a * 2 ^ k ⦄ := hn ▸ up_spec a n (by omega) (hn ▸ small h0 h1)
theorem three (x2 x1 x0 : U64) : (0 ≤ ((x2.val : ℤ) * 2 ^ 64 + x1.val) * 2 ^ 64 ∧ ((x2.val : ℤ) * 2 ^ 64 + x1.val) * 2 ^ 64 < 2 ^ 200) ∧
    |((x2.val : ℤ) * 2 ^ 64 + x1.val) * 2 ^ 64 + x0.val| < 2 ^ 255 ∧
    ((x2.val : ℤ) * 2 ^ 64 + x1.val) * 2 ^ 64 + x0.val = (x0.val + x1.val * 2 ^ 64 + x2.val * 2 ^ 128 : ℕ) := by
  have := lt64 x2; have := lt64 x1; have := lt64 x0
  exact ⟨by omega, small (by omega) (by omega), by omega⟩
theorem within {a : ℤ} (h0 : 0 ≤ a) (h : a < 2 ^ 192) : a < 2 ^ 208 ∧ isqrt a < 2 ^ 96 := ⟨by omega, isqrt_lt h0 (by norm_num) (by omega)⟩
theorem shifted {m n : U128} {M : ℤ} (h : (m.val : ℤ) = M) (M1 : M < 2 ^ 104) (e : n.val = m.val <<< 16 % U128.size) : (n.val : ℤ) = M * 2 ^ 16 := by
  rw [Nat.shiftLeft_eq, size128] at e; omega
include h in
theorem gap_eq (j : Fin 129) (a b g : Long) (ha : (low a.val 3 : ℤ) = w.s j.castSucc) (hb : (low b.val 3 : ℤ) = w.s j.succ % 2 ^ 192 )
    (c : ℕ) (e : low g.val 3 + low a.val 3 = low b.val 3 + 2 ^ 192 * c) (lt : w.s j.succ - w.s j.castSucc < 2 ^ 192) :
    (low g.val 3 : ℤ) = w.s j.succ - w.s j.castSucc := by
  have := h.kept.sorted.1 j.castSucc_lt_succ.le
  have : low g.val 3 < 2 ^ 192 := Fd.low_lt _ 3
  omega
include h in
theorem ends (j : Fin 129) : 0 ≤ w.s j.castSucc ∧ w.s j.castSucc < 2 ^ 192 ∧ w.s j.succ - w.s j.castSucc < 2 ^ 192 ∧
    (j.val < 128 → w.s j.succ % 2 ^ 192 = w.s j.succ) := by
  obtain ⟨m, s0, s1, s2⟩ := h.kept.sorted
  have top : w.s 128 < 2 ^ 192 := by
    have : low (s.val[127]!).val 3 < 2 ^ 192 := Fd.low_lt _ 3
    have := h.sorted 127
    have e : (127 : Fin 128).castSucc.succ = (128 : Fin 130) := rfl
    rw [e] at this; simp only [show (127 : Fin 128).val = 127 from rfl] at this; omega
  have a0 : w.s 0 ≤ w.s j.castSucc := m (Fin.zero_le _)
  have a1 : w.s j.castSucc ≤ w.s 128 := m (by rw [Fin.le_def]; have := j.2; simp; omega)
  have a2 := m j.castSucc_lt_succ.le
  by_cases c : j.val < 128
  · have a3 : w.s j.succ ≤ w.s 128 := m (by rw [Fin.le_def]; simp; omega)
    exact ⟨by omega, by omega, by omega, fun _ => by omega⟩
  · obtain rfl : j = 128 := Fin.ext (by have := j.2; simp; omega)
    have e1 : (128 : Fin 129).succ = (129 : Fin 130) := rfl
    have e2 : (128 : Fin 129).castSucc = (128 : Fin 130) := rfl
    rw [e1, e2]
    exact ⟨by omega, top, by omega, fun d => absurd d c⟩
include h in
theorem pairs_loop (n : Usize) (hn : n.val = 129) (z : Zs) : of_coins_loop0 ⟨0#usize, n⟩ s p z ⦃ z' =>
    ∀ (j : Fin 129) l, l < 2 → (z'.val.val[2 * j.val + l]!).val = zAt w j l ⦄ := by
  unfold of_coins_loop0
  refine index_loop _ (fun k (z : Zs) => ∀ (j : Fin 129) l, l < 2 → j.val < k → (z.val.val[2 * j.val + l]!).val = zAt w j l) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro j it it' z hj e hz
    rw [hn] at hj
    let J : Fin 129 := ⟨j.val, hj⟩
    obtain ⟨g0, g1, g2, g3⟩ := ends h J
    have zero : low (Array.repeat 3#usize 0#u64).val 3 = 0 := Fd.low_zeros _ _
    simp only [of_coins_loop0.body, e, lift, bind_tc_ok]
    refine spec_bind (Pₘ := fun a : Long => (low a.val 3 : ℤ) = w.s J.castSucc) ?_ fun a ha => ?_
    · split
      · step as ⟨i, hi⟩
        step as ⟨a, ha⟩
        rw [ha, bang, h.sorted ⟨i.val, by omega⟩]
        exact congrArg w.s (Fin.ext (by simp [J]; scalar_tac))
      · rw [spec_ok, zero, show J.castSucc = 0 from Fin.ext (by simp [J]; scalar_tac), h.kept.sorted.2.1]; rfl
    step as ⟨i, hi⟩
    step with pairs_spec as ⟨n', hn'⟩
    refine spec_bind (Pₘ := fun b : Long => (low b.val 3 : ℤ) = w.s J.succ % 2 ^ 192) ?_ fun b hb => ?_
    · split
      · have c : j.val < 128 := by scalar_tac
        step as ⟨b, hb⟩
        rw [hb, bang, h.sorted ⟨j.val, c⟩, g3 c]; rfl
      · rw [spec_ok, zero, show J.succ = 129 from Fin.ext (by simp [J]; scalar_tac), h.kept.sorted.2.2.1]; rfl
    step with minus_long as ⟨g, _, c, eg⟩
    have vg := gap_eq h J a b g ha hb c eg g2
    clear eg ha hb g3 zero hi hn'
    step as ⟨x2, e2⟩
    step as ⟨u, hu⟩
    have := lt64 x2
    rw [word_val] at hu
    step with up_by u 64#u32 64 rfl (by omega) (by omega) (by omega) as ⟨u1, hu1⟩
    step as ⟨x1, e1⟩
    step as ⟨v, hv⟩
    have := lt64 x1
    rw [word_val] at hv
    step with plus_spec u1 v (small (by omega) (by omega)) as ⟨u2, hu2⟩
    rw [hu1, hu, hv] at hu2
    step with up_by u2 64#u32 64 rfl (by decide) (hu2 ▸ (three x2 x1 x1).1.1) (hu2 ▸ (three x2 x1 x1).1.2) as ⟨u3, hu3⟩
    step as ⟨x0, e0⟩
    step as ⟨t, ht⟩
    rw [word_val] at ht
    rw [hu2] at hu3
    step with plus_spec u3 t (by rw [hu3, ht]; exact (three x2 x1 x0).2.1) as ⟨G, hG⟩
    have vG : wv G = w.s J.succ - w.s J.castSucc := by
      rw [← vg, low_three, hG, hu3, ht, (three x2 x1 x0).2.2, e0, e1, e2, bang, bang, bang]
    clear hG hu3 hu2 hu1 hu hv ht
    obtain ⟨px, py⟩ := h.points J
    obtain ⟨r1, r2⟩ := h.kept.ring J
    obtain ⟨cx, m1⟩ := coord_le r2
    obtain ⟨cy, -⟩ := coord_le (add_comm (w.x J ^ 2) _ ▸ r2)
    rw [add_comm (w.y J ^ 2)] at cy
    have m0 : 1 ≤ isqrt (w.x J ^ 2 + w.y J ^ 2) := le_isqrt (by omega)
    step as ⟨q, eq⟩
    step as ⟨x, ex⟩
    step as ⟨q', eq'⟩
    step as ⟨y, ey⟩
    have vx : x.val = w.x J := by rw [ex, eq, bang, bang]; exact px
    have vy : y.val = w.y J := by rw [ey, eq', bang, bang]; exact py
    step with ring_spec x y (by rw [vx]; omega) (by rw [vy]; omega) as ⟨S, _, hS, _⟩
    rw [vx, vy] at hS
    have G0 : 0 ≤ wv G := vG ▸ sub_nonneg.2 (h.kept.sorted.1 J.castSucc_lt_succ.le)
    obtain ⟨G1, G2⟩ := within G0 (vG ▸ g2)
    step with roots_spec G S G0 G1 (by rw [hS]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)) (by rw [hS]; exact r2.trans_lt (by norm_num)) as ⟨o, o0, o1⟩
    step as ⟨r, er⟩
    step as ⟨m, em⟩
    rw [bang] at er em
    rw [← er] at o0
    rw [← em, hS] at o1
    have r96 : (r.val : ℤ) < 2 ^ 96 := o0 ▸ G2
    step as ⟨n1, en⟩
    have vn : (n1.val : ℤ) = isqrt (w.x J ^ 2 + w.y J ^ 2) * 2 ^ 16 := shifted o1 m1 en
    clear en
    let C (l : ℕ) := if l = 0 then w.x J else w.y J
    have hC : ∀ l, |C l| ≤ isqrt (w.x J ^ 2 + w.y J ^ 2) := fun l => by simp only [C]; split_ifs; exacts [cx, cy]
    step with sizes_loop hj (c := C) (fun l hl => ⟨by interval_cases l <;> simp only [C, if_true, one_ne_zero, if_false]; exacts [px, py],
      by have := hC l; omega⟩) r n1 (by omega) (by omega) (by omega)
      as ⟨A, B, hA⟩
    have sl (l) := size_lt (hC l) (by omega) (Int.natCast_nonneg _) r96
    step with quotients_spec A n1 (by omega) (fun l => size (C l) r.val n1.val) (fun l hl => ⟨by rw [bang]; exact (hA l (by simpa using hl)).1,
      by rw [vn]; exact sl l⟩) as ⟨Q, hQ⟩
    have q81 (l : ℕ) (hl : l < 2) : ((Q.val[l]!).val : ℤ) < 2 ^ 81 := by
      rw [hQ l hl, vn]; exact Int.ediv_lt_of_lt_mul (by omega) ((sl l).2.trans_eq (mul_comm _ _))
    step with put_loop hj (c := C) z B Q (fun l hl => (hA l hl).2) (fun l hl => by have := q81 l hl; omega) as ⟨z', hz'⟩
    refine ⟨_, rfl, fun k l hl hk => ?_⟩
    rw [hz']
    by_cases d : k.val = j.val
    · obtain rfl : k = J := Fin.ext d
      rw [if_pos (by omega), show (2 * J.val + l) % 2 = l by omega, hQ l hl, size_div _ _ _ (by omega), vn, o0, vG]; rfl
    · rw [if_neg (by omega)]; exact hz k l hl (by omega)
  · intro it it' z e hz
    simp only [of_coins_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j l hl => hz j l hl (by have := j.2; omega)⟩
include h in
theorem of_coins_spec (hw : Words64) : of_coins s p ⦃ v => IntsAre v.val w.hat ⦄ := by
  have dim : params.DIM.val = 257 := by simp [params.DIM]
  have big := hw.max
  obtain ⟨q1, q2⟩ := Squares.Words.z_mem h.kept
  unfold of_coins
  step as ⟨z0, _⟩
  step with pairs_spec as ⟨n, hn⟩
  step with pairs_loop h n hn as ⟨z, hz⟩
  have vz (t : Fin 257) : (z.val.val[t.val]!).val = w.z t := by
    have := hz ⟨t / 2, by omega⟩ (t.val % 2) (by omega)
    rwa [show 2 * (t.val / 2) + t.val % 2 = t.val by omega] at this
  let Z (i : ℕ) := (z.val.val[i]!).val
  have sum : ∑ i ∈ Finset.range 257, Z i ^ 2 = ∑ t, w.z t ^ 2 := by rw [Finset.sum_range]; exact Finset.sum_congr rfl fun t _ => by rw [← vz]
  have l1 : of_coins_loop1 ⟨0#usize, params.DIM⟩ z wide.Wide.ZERO ⦃ r => wv r = ∑ t, w.z t ^ 2 ⦄ := by
    unfold of_coins_loop1
    refine index_loop _ (fun k r => wv r = ∑ i ∈ Finset.range k, Z i ^ 2) _ _ _ _ (by simp) (by simpa using zero_wv) ?_ ?_
    · intro t it it' r ht e hr
      simp only [of_coins_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨x, ex⟩
      step as ⟨y, ey⟩
      step as ⟨u, eu⟩
      have a : wv r + wv u = ∑ i ∈ Finset.range (t.val + 1), Z i ^ 2 := by rw [Finset.sum_range_succ, hr, eu, ex, ey, bang, sq]
      have b : ∑ i ∈ Finset.range (t.val + 1), Z i ^ 2 ≤ ∑ i ∈ Finset.range 257, Z i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun _ _ _ => sq_nonneg _
      step with plus_spec r u (small (a ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _) (by omega)) as ⟨r', er⟩
      exact ⟨_, rfl, er.trans a⟩
    · intro it it' r e hr
      simp only [of_coins_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hr, dim, sum]⟩
  step with l1 as ⟨S, hS⟩
  step as ⟨one, e1⟩
  have v1 : one.val = 2 ^ 64 := by rw [e1, size128]; decide +kernel
  step with up_by S 32#u32 32 rfl (by omega) (by omega) (by omega) as ⟨U, hU⟩
  rw [hS] at hU
  step with root_spec U (by omega) (by omega) as ⟨R, hR⟩
  have n3 : 2 ^ 94 ≤ R.val := hR ▸ le_isqrt (by omega)
  have vR : ((IScalar.hcast .U128 R).val : ℤ) = R.val := by have := in128 R; rw [h128]; omega
  simp only [lift, bind_tc_ok]
  step with Glaze.wide_div_spec one 0#u128 (IScalar.hcast .U128 R) (by omega) as ⟨I, hI⟩
  have vI : (I.val : ℤ) = 2 ^ 192 / R.val := by rw [hI, v1, ← vR]; push_cast; rfl
  have I1 : (I.val : ℤ) ≤ 2 ^ 98 := vI ▸ Int.ediv_le_of_le_mul (by omega) (by omega)
  have vI' : (UScalar.hcast .I128 I).val = 2 ^ 192 / isqrt ((∑ i, w.z i ^ 2) * 2 ^ 32) := by
    rw [s128, bmod_of (k := 127) rfl (by omega) (by omega), vI, hR, hU]
  generalize UScalar.hcast .I128 I = inv at vI' ⊢
  unfold of_coins_loop2
  refine index_loop _ (fun k (v : alloc.vec.Vec I128) => ints v.val = (List.ofFn w.hat).take k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro t it it' v ht e hv
    rw [dim] at ht
    have lv : v.val.length = t.val := by
      have := congrArg List.length hv
      rw [List.length_take, List.length_ofFn, ints, List.length_map] at this; omega
    have e2 : w.z ⟨t.val, ht⟩ * inv.val / 2 ^ 96 = w.hat ⟨t.val, ht⟩ := by rw [vI']; rfl
    have b := (Squares.Words.hat_mem h.kept).2 ⟨t.val, ht⟩
    simp only [of_coins_loop2.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨x, ex⟩
    step as ⟨u, eu⟩
    rw [ex, bang, vz ⟨t.val, ht⟩] at eu
    step with down_spec u 96#u32 (by decide) (by decide) (by rw [eu, show (96#u32).val = 96 from rfl, e2]; omega) as ⟨y, ey⟩
    step as ⟨v', ev⟩
    refine ⟨_, rfl, ?_⟩
    rw [ev, List.take_succ_eq_append_getElem (by rw [List.length_ofFn]; exact ht), ← hv, List.getElem_ofFn, ← e2, ← eu]
    simp [ints, ey]
  · intro it it' v e hv
    simp only [of_coins_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by rw [List.length_ofFn, dim])] at hv⟩
end Fx

end Refine.Pingo
