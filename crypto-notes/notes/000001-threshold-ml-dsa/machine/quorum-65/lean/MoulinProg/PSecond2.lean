import MoulinProg.PSecond1
/-! The loop over the second list of products. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem sum_lsum (g : Nat → FP) : ∀ n, Sig.sumTo n g = lsum (List.range n) g
  | 0 => rfl
  | n + 1 => by rw [Sig.sumTo_succ, lsum_range_succ, sum_lsum g n]
theorem slot1N {y x t : Vec} {f : Nat → FP} (hy : y.size = 648) (hx : IsV x 256 f) (ht : IsSlot t) : j_slot1.Does O [] [y, x, t] fun _ out =>
    IsV (out 0) 648 fun k => lsum (List.range 256) fun j => om ^ (k * j) * f j :=
  (slot1_spec O hx hy ht).mono fun _ _ h => h.congr fun k _ => sum_lsum _ 256
theorem plogu_gen {sx z : Vec} {K o N c u v w : Nat} {b X Y : Nat → FP} {nc : Nat → Nat → Nat → FP} (bs : Bnd sx 256) (ss : sx.size < 2 ^ 40)
    (sz : z.size = 64) (bz : Bnd z (2 ^ 41)) (g3 : rd z 3 = K) (hK : K ≤ 32) (p36 : rd z 36 = o) (g28 : rd z 28 = c) (p42 : rd z 42 = u)
    (p43 : rd z 43 = v) (hv : v = u + 57024 * K) (hw : w = v + 57024 * K) (hs : w ≤ sx.size) (hb : W8 sx o N b) (hc : c + 2816 ≤ N)
    (hx : ∀ s, But (Ico u w) sx s → ∀ a i (x : Vec), a < K → i < 11 → x.size = 256 →
      j_ppolyx.Does O [11 * a + i] [x, s, z] fun _ out => IsV (out 0) 256 (nc a i))
    (he : ∀ a k i, a < K → k < 648 → i < 11 →
      X (11 * (648 * a + k) + i) = (lsum (List.range 256) fun j => om ^ (k * j) * nc a i j) ∧
      Y (11 * (648 * a + k) + i) = lsum (List.range 256) fun j => om ^ ((648 - k) % 648 * j) * b (c + (256 * i + j))) :
    j_plogu.Does O [] [sx, z] fun _ out => But (Ico u w) sx (out 0) ∧ W8 (out 0) u (7128 * K) X ∧ W8 (out 0) v (7128 * K) Y := by
  have b1 := hb.1
  have b3 : rd z 3 ≤ 32 := by omega
  vc_start
  vc_call slottab_spec O size_zeros
  vc_for x.size = 256 ∧ s.size = 7128 ∧ ∀ n, n < 648 * i →
    rd s n = (lsum (List.range 256) fun j => om ^ (n % 648 * j) * b (c + (256 * (n / 648) + j))).val
  · exact ⟨size_zeros, size_zeros, fun n hn => absurd hn (by omega)⟩
  · obtain ⟨sx1, si, iv⟩ := inv
    vc_call args (ldN O Md.P b 256 _ _ (c + 256 * i) sx _ (slice sx (o + 8 * (c + 256 * i)) 2048) sx1 hb bs (by omega) rfl (by decide)) rfl
    vc_call slot1N O (size_slice (by omega)) h_j_ld h_j_slottab
    vc
    have sj := h_j_slot1.size
    refine ⟨h_j_ld.size, by rw [size_splice]; exact si, fun n hn => ?_⟩
    rw [rd_splice]
    split
    · rw [h_j_slot1.get (by omega), show n / 648 = i by omega, show n % 648 = n - 648 * i by omega]
      simp only [Nat.add_assoc]
    · exact iv n (by omega)
    all_goals omega
  have hs' := inv.2
  have sx0 := inv.1
  clear inv
  vc_for (x.size = 256 ∧ y.size = 648) ∧ But (Ico u w) sx₀ sx ∧
    Cells sx u (fun t => (X t).val) (fun n => n / 7128 < a) ∧
    Cells sx v (fun t => (Y t).val) (fun n => n / 7128 < a)
  · exact ⟨⟨sx0, size_zeros⟩, but_refl bs, fun n hn => absurd hn (by omega), fun n hn => absurd hn (by omega)⟩
  · have ba : a < 32 := by omega
    vc_for (x.size = 256 ∧ y.size = 648) ∧ But (Ico u w) sx_0 sx ∧
      Cells sx u (fun t => (X t).val) (fun n => n / 7128 < a ∨ n / 7128 = a ∧ n % 11 < i) ∧
      Cells sx v (fun t => (Y t).val) (fun n => n / 7128 < a ∨ n / 7128 = a ∧ n % 11 < i)
    · exact ⟨inv.1, inv.2.1, inv.2.2.1.mono fun n hn => by omega, inv.2.2.2.mono fun n hn => by omega⟩
    · obtain ⟨⟨zx, zy⟩, inv⟩ := inv
      vc_call hx _ inv.1 a i _ (by omega) hi_i zx
      vc_call slot1N O zy h_j_ppolyx h_j_slottab
      have zx' := h_j_ppolyx.size
      vc_for But (Ico u w) sx_0 sx ∧
        Cells sx u (fun t => (X t).val)
          (fun n => n / 7128 < a ∨ n / 7128 = a ∧ (n % 11 < i ∨ n % 11 = i ∧ n % 7128 / 11 < k)) ∧
        Cells sx v (fun t => (Y t).val)
          (fun n => n / 7128 < a ∨ n / 7128 = a ∧ (n % 11 < i ∨ n % 11 = i ∧ n % 7128 / 11 < k))
      · exact ⟨inv.1, inv.2.1.mono fun n hn => by omega, inv.2.2.mono fun n hn => by omega⟩
      · have e1 := he a k i (by omega) hi_k hi_i
        have sx1 := h_j_slot1.size
        have sx2 := hs'.1
        have sx3 : (if k = 0 then 0 else 648 - k) < 648 := by split <;> omega
        vc_call putN O (o := u) (k := 11 * (648 * a + k) + i) (X (11 * (648 * a + k) + i)) inv.1.bnd
          (by omega) (by omega) _ _ _ (by omega) rfl (by rw [e1.1]; exact h_j_slot1.get hi_k)
        have k1 := h_j_pput
        have k0 := k1.1.size
        vc_call putN O (o := v) (k := 11 * (648 * a + k) + i) (Y (11 * (648 * a + k) + i)) k1.1.bnd
          (by omega) (by omega) _ _ _ (by omega) rfl (by
            rw [e1.2, hs'.2 _ (by omega), show (648 * i + if k = 0 then 0 else 648 - k) % 648 = (648 - k) % 648 by split <;> omega,
              show (648 * i + if k = 0 then 0 else 648 - k) / 648 = i by omega])
        vc
        refine ⟨but_trans (but_trans inv.1 k1.1 (q'' := Ico u w) fun y hy => ?_) h_j_pput.1 fun y hy => ?_,
          (cells_step inv.2.1 k1.1 k1.2 fun n hn => by omega).but h_j_pput.1 fun n j hn hj => ?_,
          cells_step (inv.2.2.but k1.1 fun n j hn hj => ?_) h_j_pput.1 h_j_pput.2 fun n hn => by omega⟩
        all_goals first | omega | (unfold Ico at *; omega)
      · vc
        exact ⟨⟨zx', h_j_slot1.size⟩, inv.1, inv.2.1.mono fun n hn => by omega, inv.2.2.mono fun n hn => by omega⟩
      all_goals omega
    · vc
      exact ⟨inv.1, inv.2.1, inv.2.2.1.mono fun n hn => by omega, inv.2.2.2.mono fun n hn => by omega⟩
  · vc
    obtain ⟨-, inv⟩ := inv
    have := inv.1.size
    exact ⟨inv.1, ⟨by omega, fun n hn => inv.2.1 n (by omega)⟩, ⟨by omega, fun n hn => inv.2.2 n (by omega)⟩⟩
end Threshold.JPf.Pk
