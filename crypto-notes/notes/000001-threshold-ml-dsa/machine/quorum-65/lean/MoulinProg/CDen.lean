import MoulinProg.CFacts
import MoulinProg.CDenA
/-! Weights at a coin for the points of the two folds. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
variable (O : Oracle)
theorem dn_bang {n k : Nat} (h : k < n) : (List.range n)[k]! = k := by simp [h]
theorem dn_nats {n : Nat} (hn : n ≤ 10240) : Distinct (nat : Nat → FP) (List.range n) :=
  distinct_nat List.nodup_range fun k hk => by have := List.mem_range.1 hk; show k < 16291530649; omega
theorem deni_spec {d t : Vec} {n : Nat} (hd : d.size = n) (ht : t.size = n) (hn : n ≤ 10240) : j_deni.Does O [] [d, t] fun _ out =>
    IsV (out 0) n (fun k => sc Fields.P * den nat (List.range n) k) ∧ (out 1).size = n := by
  have iP : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  have mP : Md 16291530649 := Md.P
  have key : ∀ k, k < n → (lp_off n k fun j => (nat k : FP) - nat j) =
      if (n - 1 - k) % 2 = 1 then 0 - dn_fac k * dn_fac (n - 1 - k) else dn_fac k * dn_fac (n - 1 - k) := fun k hk => by
    rw [← dn_ints, show k + 1 + (n - 1 - k) = n by omega]
  vc_start
  vc_step 1
  vc_for r = (dn_fac k).val ∧ Fill t t₀ (fun k => (dn_fac k).val) k
  · exact ⟨by rw [dn_fac, Zp.val_one], Fill.start⟩
  · have br : r < Fields.P := by rw [inv.1]; exact val_lt _
    vc_step 1
    vc_call j_mul.spec O (p := Fields.P) r (k + 1) Md.P br (by show k + 1 < 16291530649; omega)
    vc
    exact ⟨eq_val h_j_mul.1 (by rw [h_j_mul.2, inv.1, nat_val, dn_fac]), inv.2.wr (by omega) inv.1⟩
  have T : IsV t n dn_fac := ht ▸ inv.2.is (by omega)
  have bt := T.bnd
  vc_for Fill d d₀ (fun k => (lp_off n k fun j => (nat k : FP) - nat j).val) k
  · exact Fill.start
  · have kn : k < n := by omega
    have e1 := T.lp_at kn
    have e2 := T.lp_at (i := n - 1 - k) (by omega)
    have sd : d.size = n := by omega
    vc_call j_mul.spec O (p := Fields.P) _ _ Md.P (bt _) (bt _)
    have m := h_j_mul
    rw [e1, e2] at m
    vc_cut v = (lp_off n k fun j => (nat k : FP) - nat j).val
    · vc_split
      · have c : (n - 1 - k) % 2 = 1 := by first | omega | simpa using hc
        vc_call j_sub.spec O (p := Fields.P) 0 _ Md.P (by decide) m.1
        vc
        exact eq_val h_j_sub.1 (by rw [h_j_sub.2, m.2, key k kn, if_pos c]; rfl)
      · have c : ¬ (n - 1 - k) % 2 = 1 := by first | omega | simpa using hc
        vc
        exact eq_val m.1 (by rw [m.2, key k kn, if_neg c])
    · vc
      exact inv.wr (by omega) hcut
  have D : IsV d n fun k => lp_off n k fun j => (nat k : FP) - nat j := hd ▸ inv.is (by omega)
  vc_call binv_spec O Md.P D (t := t) (by omega) (fun k hk => (dn_den (dn_nats hn) hk).2) (by omega)
  vc
  exact ⟨h_j_binv.1.congr fun k hk => by rw [(dn_den (dn_nats hn) hk).1], h_j_binv.2.1⟩
theorem dn_pts {x : Vec} {n : Nat} {pt : Nat → FP} (hn : n ≤ 10240) (hx : x.size = 10240) (hp : ∀ k, k < n → rd x k = (pt k).val) :
    IsPts (slice x 0 n) pt (List.range n) := by
  have ln : (List.range n).length = n := List.length_range
  refine ⟨by rw [ln]; exact size_slice (by omega), fun k hk => ?_⟩
  rw [ln] at hk
  show _ = (pt (List.range n)[k]!).val
  rw [rd_slice_lt hk, Nat.zero_add, hp k hk, dn_bang hk]
theorem dn_numse {l d x y : Vec} {n : Nat} {pt : Nat → FP} {z : EP} (hl : l.size = 12 * n) (hn : n ≤ 10240) (px : IsPts x pt (List.range n))
    (hd : Distinct pt (List.range n)) (D : IsV d n fun k => sc Fields.P * den pt (List.range n) k) (hy : IsE XP y z) :
    j_numse.Does O [] [l, d, x, y] fun _ out => IsEs (out 0) n fun k => scE * lag (fun j => XP.emb (pt j)) (List.range n) k z := by
  have ln : (List.range n).length = n := List.length_range
  refine (numse_spec O px hd (by omega) (by rw [ln]; exact D.congr fun k hk => by rw [dn_bang hk]) hy (by omega)).mono fun _ out h => ?_
  rw [ln] at h
  exact h.congr fun k hk => by show _ * lag _ _ (List.range n)[k]! _ = _; rw [dn_bang hk]; rfl
theorem lagi_spec {l x y : Vec} {n : Nat} {z : EP} (hl : l.size = 12 * n) (hn : n ≤ 10240) (hx : x.size = 10240 ∧ ∀ j, j < 10240 → rd x j = j)
    (hy : IsE XP y z) : j_lagi.Does O [] [l, x, y] fun _ out => IsEs (out 0) n fun k => scE * lag natE (List.range n) k z := by
  have sy : y.size = 12 := hy.1
  have sx := hx.1
  have hm := hn
  have px := dn_pts (pt := nat) hn hx.1 fun k hk => by rw [hx.2 k (by omega), val_nat (show k < 16291530649 by omega)]
  vc_start
  vc
  obtain rfl : n = n_0 := by omega
  vc_call deni_spec O (n := n) (by first | exact size_zeros | exact size_slice (by rw [size_zeros]; omega))
    (by first | exact size_zeros | exact size_slice (by rw [size_zeros]; omega)) hm
  vc_call dn_numse O hl hm px (dn_nats hm) h_j_deni.1 hy
  vc
  exact h_j_numse
theorem dn_apart {n : Nat} (hn : n ≤ 1944) : Distinct ptF (List.range n) :=
  Distinct.of_inj List.nodup_range fun a ha b hb e => by
    have ha := List.mem_range.1 ha
    have hb := List.mem_range.1 hb
    unfold ptF at e
    have := zetaL_pow_inj _ _ (by split <;> omega) (by split <;> omega) e
    split at this <;> split at this <;> omega
theorem dn_ptF {n full k : Nat} (hf : full = 0 ∧ n = 972 ∨ full = 1 ∧ n = 1943) (hk : k < n) :
    den ptF (List.range n) k = (if full = 1 then ptF k * (ptF k - ptF n) else ptF k) * (nat (if full = 1 then n + 1 else n))⁻¹ := by
  have o := zetaL_pow
  obtain ⟨e, ne⟩ := dn_den (dn_apart (n := n) (by omega)) hk
  rw [e]
  rcases hf with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · have r := dn_roots hk (dn_apart (by omega)) fun j hj => by
      rw [ptF, if_pos (by omega), ← pw_mul, show 2 * j * n = 1944 * j by rw [hn]; omega, pw_mul, o, one_pw]
    have z : (nat n : FP) ≠ 0 := nat_ne_zero (by omega) (by show _ < 16291530649; omega)
    rw [if_neg (by decide), if_neg (by decide)]
    rw [← nat_cast] at r
    have a := Lean.Grind.Field.mul_inv_cancel z
    have b := Lean.Grind.Field.mul_inv_cancel ne
    clear hn o e hk
    generalize lp_off n k (fun j => ptF k - ptF j) = L at *
    generalize ptF k = u at *
    generalize (nat n : FP) = N at *
    grind
  · have en : n + 1 = 1944 := by omega
    have r := dn_roots (n := n + 1) (k := k) (by omega) (dn_apart (by omega)) fun j _ => by
      rw [ptF, ← pw_mul, en, Nat.mul_comm, pw_mul, o, one_pw]
    have z : (nat (n + 1) : FP) ≠ 0 := nat_ne_zero (by omega) (by show _ < 16291530649; omega)
    rw [lp_off_succ, if_neg (by omega), ← nat_cast] at r
    rw [if_pos rfl, if_pos rfl]
    have a := Lean.Grind.Field.mul_inv_cancel z
    have b := Lean.Grind.Field.mul_inv_cancel ne
    clear hn o e hk en
    generalize lp_off n k (fun j => ptF k - ptF j) = L at *
    generalize ptF k = u at *
    generalize ptF n = w at *
    generalize (nat (n + 1) : FP) = N at *
    grind
theorem lagr_spec {l x y : Vec} {n full : Nat} {z : EP} (hl : l.size = 12 * n) (hf : full = 0 ∧ n = 972 ∨ full = 1 ∧ n = 1943)
    (hx : x.size = 10240 ∧ ∀ j, j < 1944 → rd x j = (ptF j).val) (hy : IsE XP y z) :
    j_lagr.Does O [full] [l, x, y] fun _ out => IsEs (out 0) n fun k => scE * lag (fun j => XP.emb (ptF j)) (List.range n) k z := by
  have sy : y.size = 12 := hy.1
  have sx := hx.1
  have nn : n < 1944 := by omega
  have hm : n ≤ 10240 := by omega
  have px := dn_pts (pt := ptF) hm hx.1 fun k hk => hx.2 k (by omega)
  have ns := sc_ne Md.P
  have ec' : (nat (if full = 1 then 11670040294 else 7048549939) : FP) = sc Fields.P * (sc Fields.P * (nat (if full = 1 then n + 1 else n))⁻¹) := by
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [sc_P] <;> decide +kernel
  vc_start
  vc_step 1
  obtain rfl : n = n_0 := by omega
  vc_step 1
  have ce : c = if full = 1 then 11670040294 else 7048549939 := by rw [hc]; try (split <;> simp_all)
  have bc : c < 16291530649 := by rw [ce]; split <;> omega
  have ec : (nat c : FP) = sc Fields.P * (sc Fields.P * (nat (if full = 1 then n + 1 else n))⁻¹) := ce ▸ ec'
  clear ec' ce hc
  vc_for Fill d d₀ (fun k => (sc Fields.P * den ptF (List.range n) k).val) k
  · exact Fill.start
  · have kn : k < n := by omega
    have x1 := hx.2 k (by omega)
    have x2 := hx.2 n nn
    vc_step 1
    have ev : v = (ptF k).val := hv.trans x1
    vc_cut v = (if full = 1 then ptF k * (ptF k - ptF n) else ptF k).val
    · vc_split
      · have c1 : full = 1 := by simpa using hc
        vc_call j_sub.spec O (p := Fields.P) v _ Md.P (ev ▸ val_lt _) (x2 ▸ val_lt _)
        have s1 := h_j_sub
        vc_call j_mul.spec O (p := Fields.P) v _ Md.P (ev ▸ val_lt _) s1.1
        vc
        exact eq_val h_j_mul.1 (by rw [h_j_mul.2, s1.2, if_pos c1, ev, x2, nat_val, nat_val])
      · have c1 : ¬ full = 1 := by simpa using hc
        vc
        rw [if_neg c1]; exact ev
    · have bv : v < 16291530649 := hcut ▸ val_lt _
      vc_call j_montp.spec O v c (by omega) bc
      vc
      refine inv.wr (by omega) (eq_val h_j_montp.1 (cancel_sc Md.P ?_))
      rw [h_j_montp.2, ec, hcut, nat_val, dn_ptF hf kn]; grind
  have D : IsV (slice d 0 n) n fun k => sc Fields.P * den ptF (List.range n) k :=
    ⟨size_slice (by omega), fun k hk => by rw [rd_slice_lt hk, Nat.zero_add]; exact inv.on hk⟩
  vc_call dn_numse O hl hm px (dn_apart (by omega)) D hy
  vc
  exact h_j_numse
end Threshold.JPf
