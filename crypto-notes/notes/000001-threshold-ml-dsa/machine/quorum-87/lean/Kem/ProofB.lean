import Kem.ProofA
import Kem.Math
import Prog.Proof.Expand
/-! Contracts of the transforms, the inner product and the sampler of the matrix. -/
namespace Threshold.KCode
open Threshold.Lang Threshold.Kem Threshold.Code
open Sig.Encode (simpleBitUnpack)
variable (O : Oracle)

theorem kem_zetas.size : kem_zetas.data.size = 128 := by decide +kernel
theorem kem_zetas.eq : ∀ k, k < 128 → rd kem_zetas.data k = zeta k := by decide +kernel
theorem kem_zetas.bnd : Bnd kem_zetas.data 3329 := Bnd.of_all (by decide) (by decide +kernel)
theorem kem_gammas.size : kem_gammas.data.size = 128 := by decide +kernel
theorem kem_gammas.eq : ∀ k, k < 128 → rd kem_gammas.data k = gamma k % 3329 := by decide +kernel
theorem kem_gammas.bnd : Bnd kem_gammas.data 3329 := Bnd.of_all (by decide) (by decide +kernel)

section
variable {a : Vec} {F W : Nat → Nat} {s h j x y : Nat}
theorem fly_hi_lo (sz : a.size = 256) (hb : Bnd a 3329) (e : Pm.Mid (rd a) F W s h j) (h1 : s ≤ j) (h2 : j < s + h)
    (h3 : s + 2 * h ≤ 256) (hx : x = F (j + h)) (hy : y = F j) (bx : x < 3329) (by' : y < 3329) :
    Bnd (wr (wr a (j + h) x) j y) 3329 ∧ Pm.Mid (rd (wr (wr a (j + h) x) j y)) F W s h (j + 1) :=
  ⟨(hb.wr bx).wr by', e.step h1 h2 (by rw [rd_wr_same (by rw [size_wr]; omega), hy])
    (by rw [rd_wr_ne (by omega), rd_wr_same (by omega), hx]) fun i c1 c2 => by rw [rd_wr_ne c1, rd_wr_ne c2]⟩
theorem fly_lo_hi (sz : a.size = 256) (hb : Bnd a 3329) (e : Pm.Mid (rd a) F W s h j) (h1 : s ≤ j) (h2 : j < s + h)
    (h3 : s + 2 * h ≤ 256) (hx : x = F (j + h)) (hy : y = F j) (bx : x < 3329) (by' : y < 3329) :
    Bnd (wr (wr a j y) (j + h) x) 3329 ∧ Pm.Mid (rd (wr (wr a j y) (j + h) x)) F W s h (j + 1) :=
  ⟨(hb.wr by').wr bx, e.step h1 h2 (by rw [rd_wr_ne (by omega), rd_wr_same (by omega), hy])
    (by rw [rd_wr_same (by rw [size_wr]; omega), hx]) fun i c1 c2 => by rw [rd_wr_ne c2, rd_wr_ne c1]⟩
end
theorem same_poly {a b : Vec} (h : ∃ f, b = poly f) (sa : a.size = 256) (e : ∀ i, i < 256 → rd a i = rd b i) : a = b :=
  vec_ext (by rw [sa, (of_poly h).1]) fun i hi => e i (sa ▸ hi)

theorem ntt_does (w : Vec) (sa : w.size = 256) (ba : Bnd w 3329) : kem_ntt.Does O [] [w] fun _ out => out 0 = ntt w := by
  vc_start
  vc_for Bnd a 3329 ∧ ∀ i, i < 256 → rd a i = rd (fwdTo w l) i
  · exact ⟨ba, fun _ _ => rfl⟩
  · vc
    vc_for Bnd a 3329 ∧ Pm.Upto (rd a) (rd (fwdTo w (l + 1))) (rd (fwdTo w l)) (2 * h * b)
    · exact ⟨inv.1, Pm.Upto.start inv.2 (Nat.mul_zero _)⟩
    · have sh := fwd_shape hi_l (hnb ▸ hi_b)
      rw [← hh, ← hnb] at sh
      vc
      rw [← hs] at sh
      vc_for Bnd a 3329 ∧ Pm.Mid (rd a) (rd (fwdTo w (l + 1))) (rd (fwdTo w l)) s h j
      · exact ⟨inv.1, (hs ▸ inv.2).mid⟩
      · have old := inv.2.old lo_j hi_j sh.1
        have at' := fwd_at (j := j) hi_l (hnb ▸ hi_b) (fwdTo w l) (by rw [← hh, ← hs]; exact lo_j) (by rw [← hh, ← hs]; exact hi_j)
        rw [← hh, ← hnb, ← kem_zetas.eq _ sh.2, ← hz] at at'
        vc
        refine fly_hi_lo sz_a inv.1 inv.2 lo_j hi_j sh.1 ?_ ?_ (by omega) (by omega)
        · rw [h_kem_csub_0, h_kem_red, hu, old.1, old.2, fwdTo, ← hh, at'.2]
        · rw [h_kem_csub, h_kem_red, hu, old.1, old.2, fwdTo, ← hh, at'.1]
      · vc
        exact ⟨inv.1, inv.2.upto (by rw [hs, Nat.mul_succ])⟩
    · vc
      exact ⟨inv.1, inv.2.done (by rw [hh, hnb]; exact fwd_all hi_l)⟩
  · vc; rw [ntt_eq]; exact same_poly (fwdTo_poly w 6) sz_a inv.2

theorem intt_does (w : Vec) (sa : w.size = 256) (ba : Bnd w 3329) : kem_intt.Does O [] [w] fun _ out => out 0 = nttInv w := by
  vc_start
  vc_for Bnd a 3329 ∧ ∀ i, i < 256 → rd a i = rd (bwdTo w l) i
  · exact ⟨ba, fun _ _ => rfl⟩
  · have al := bwd_all hi_l
    vc
    vc_for Bnd a 3329 ∧ Pm.Upto (rd a) (rd (bwdTo w (l + 1))) (rd (bwdTo w l)) (2 * h * b)
    · exact ⟨inv.1, Pm.Upto.start inv.2 (Nat.mul_zero _)⟩
    · have sh := bwd_shape hi_l hi_b
      rw [← htop, ← hh] at sh
      vc
      rw [← hs] at sh
      vc_for Bnd a 3329 ∧ Pm.Mid (rd a) (rd (bwdTo w (l + 1))) (rd (bwdTo w l)) s h j
      · exact ⟨inv.1, (hs ▸ inv.2).mid⟩
      · have old := inv.2.old lo_j hi_j sh.1
        have at' := bwd_at (j := j) hi_l hi_b (bwdTo w l) (old.1 ▸ inv.1 j) (by rw [← hh, ← hs]; exact lo_j)
          (by rw [← hh, ← hs]; exact hi_j)
        rw [← htop, ← kem_zetas.eq _ sh.2.2, ← hz] at at'
        have b1 := inv.1 j
        have b2 := inv.1 (j + h)
        have b3 : z * (rd a (j + h) + 3329 - rd a j) ≤ 3329 * 6658 := Nat.mul_le_mul (by omega) (by omega)
        vc
        refine fly_lo_hi sz_a inv.1 inv.2 lo_j hi_j sh.1 ?_ ?_ (by omega) (by omega)
        · rw [h_kem_red, ht, hv, old.1, old.2, bwdTo, hh, at'.2]
        · rw [h_kem_csub, ht, hv, old.1, old.2, bwdTo, hh, at'.1]
      · vc
        exact ⟨inv.1, inv.2.upto (by rw [hs, Nat.mul_succ])⟩
    · vc
      exact ⟨inv.1, inv.2.done (by rw [hh]; exact al.1)⟩
    all_goals exact Nat.zero_le _
  · have last := inv.2
    have B := inv.1
    vc_for Fill a a₀ (fun j => 3303 * rd a₀ j % 3329) j
    · exact Fill.start
    · have e := inv.here
      have b := B j
      vc
      exact inv.wr (by omega) (by rw [h_kem_red, e])
    · vc; rw [nttInv_eq]; exact eq_poly sz_a fun j hj => by rw [inv.on hj, get_eq, last j hj]

theorem dot_does (w u v : Vec) (sw : w.size = 256) (su : u.size = 1024) (sv : v.size = 1024) (bu : Bnd u 3329) (bv : Bnd v 3329) :
    kem_dot.Does O [] [w, u, v] fun _ out => out 0 = dot (part u) (part v) := by
  vc_start
  vc_for Fill w w₀ (rd (dot (part u) (part v))) (2 * i)
  · exact Fill.start
  · vc
    subst hj
    refine Fill.cast (k := 2 * i + 1 + 1) ((inv.wr (by omega) ?_).wr (by rw [size_wr]; omega) ?_) (by omega)
    · rw [dot_even _ _ hi_i, ← kem_gammas.eq _ hi_i, h_kem_red_1, h_kem_red_0]
    · rw [dot_odd _ _ hi_i, h_kem_red]
  · vc; exact same_poly (dot_poly _ _) sz_w fun i hi => inv.on hi

/-- The values below 3329 among the first t. -/
def kept (f : Nat → Nat) (t : Nat) : List Nat := ((List.range t).map f).filter (· < Kem.q)
theorem sample_eq (s : Bytes) : sampleNTT s = poly ((kept (simpleBitUnpack 12 (XOF s)) 560).getD · 0) := by rw [sampleNTT, kept]
theorem kept_succ (f : Nat → Nat) (t : Nat) : kept f (t + 1) = if f t < 3329 then kept f t ++ [f t] else kept f t := by
  rw [kept, List.range_succ, List.map_append, List.filter_append, List.map_singleton, List.filter_cons]
  by_cases c : f t < 3329 <;> simp [c, Kem.q, kept]
theorem kept_lt (f : Nat → Nat) (t k : Nat) : (kept f t).getD k 0 < 3329 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : (kept f t)[k]? with
  | none => decide
  | some x => exact of_decide_eq_true (List.mem_filter.1 (List.mem_of_getElem? e)).2
theorem sample_does (x y : Nat) (a rho : Vec) (sa : a.size = 256) (sr : rho.size = 32) (hx : x < 256) (hy : y < 256) :
    kem_sample.Does O [x, y] [a, rho] fun _ out => out 0 = sampleNTT (rho.toList ++ [x, y]) := by
  vc_start
  vc
  have e : s.toList = XOF (rho.toList ++ [x, y]) := by
    rw [h_kem_sha.1, size_zeros, two_toList size_zeros]; rfl
  have u : ∀ t, t < 560 → rd v t = simpleBitUnpack 12 (XOF (rho.toList ++ [x, y])) t := fun t ht => by
    rw [h_unpack.1.2 t (by rw [size_zeros]; exact ht), e, Spec.unpack_bits]; rfl
  generalize hF : simpleBitUnpack 12 (XOF (rho.toList ++ [x, y])) = F at u
  vc_for n ≤ 256 ∧ n ≤ (kept F t).length ∧ (n = 256 ∨ n = (kept F t).length) ∧ ∀ k, k < n → rd a k = (kept F t).getD k 0
  · simp [kept, *]
  · have ut := u t hi_t
    vc
    · obtain ⟨i1, i2, i3, i4⟩ := inv
      rw [kept_succ, ← ut, if_pos hc.1, List.length_append, List.length_singleton]
      refine ⟨by omega, by omega, by omega, fun k hk => ?_⟩
      rw [getD_snoc, rd_wr]
      by_cases e : k = n_0
      · rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]; exact i4 k (by omega)
    · obtain ⟨i1, i2, i3, i4⟩ := inv
      rw [kept_succ, ← ut]
      split
      · rw [List.length_append, List.length_singleton]
        refine ⟨by omega, by omega, by omega, fun k hk => ?_⟩
        rw [getD_snoc, if_neg (by omega)]; exact i4 k hk
      · exact ⟨i1, i2, i3, i4⟩
  · vc
    vc_for (∀ k, k < n → rd a k = rd a₀ k) ∧ ∀ k, n ≤ k → k < j → rd a k = 0
    · exact ⟨fun _ _ => rfl, fun k _ _ => by omega⟩
    · vc
      refine ⟨fun k hk => ?_, fun k h1 h2 => ?_⟩
      · rw [rd_wr_ne (by omega)]; exact inv.1 k hk
      · rw [rd_wr]; split
        · rfl
        · exact inv.2 k h1 (by omega)
    · vc
      obtain ⟨i1, i2, i3, i4⟩ := inv_0
      rw [sample_eq, hF]
      refine eq_poly sz_a fun k hk => ?_
      rw [Nat.mod_eq_of_lt (kept_lt ..)]
      by_cases c : k < n
      · rw [inv.1 k c, i4 k c]
      · rw [inv.2 k (by omega) hk, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-! The same with bounds. -/
theorem bounded {p : Proc} {xs : List Nat} {bs : List Vec} {f : Poly} (h : p.Does O xs bs fun _ out => out 0 = f)
    (e : ∃ g, f = poly g) : p.Does O xs bs fun _ out => out 0 = f ∧ Bnd (out 0) 3329 :=
  h.mono fun _ _ k => ⟨k, k ▸ (of_poly e).2⟩
theorem kem_add.spec (a b : Vec) (sa : a.size = 256) (sb : b.size = 256) (ha : Bnd a 3329) (hb : Bnd b 3329) :
    kem_add.Does O [] [a, b] fun _ out => out 0 = add a b ∧ Bnd (out 0) 3329 := bounded O (add_does O a b sa sb ha hb) (add_poly ..)
theorem kem_sub.spec (a b : Vec) (sa : a.size = 256) (sb : b.size = 256) (ha : Bnd a 3329) (hb : Bnd b 3329) :
    kem_sub.Does O [] [a, b] fun _ out => out 0 = sub a b ∧ Bnd (out 0) 3329 := bounded O (sub_does O a b sa sb ha hb) (sub_poly ..)
theorem kem_noise.spec (b : Nat) (a s : Vec) (sa : a.size = 256) (ss : s.size = 32) (hb : b < 256) :
    kem_noise.Does O [b] [a, s] fun _ out => out 0 = noise s.toList b ∧ Bnd (out 0) 3329 :=
  bounded O (noise_does O b a s sa ss hb) (noise_poly ..)
theorem kem_decompress.spec (d : Nat) (a o : Vec) (sa : a.size = 256) (so : o.size = 32 * d) (hd : d = 1 ∨ d = 5 ∨ d = 11)
    (ho : Bnd o 256) : kem_decompress.Does O [d] [a, o] fun _ out => out 0 = decompress d o.toList ∧ Bnd (out 0) 3329 :=
  bounded O (decompress_does O d a o sa so hd ho) (decompress_poly ..)
theorem kem_ntt.spec (w : Vec) (sa : w.size = 256) (ba : Bnd w 3329) :
    kem_ntt.Does O [] [w] fun _ out => out 0 = ntt w ∧ Bnd (out 0) 3329 := bounded O (ntt_does O w sa ba) (ntt_poly _)
theorem kem_intt.spec (w : Vec) (sa : w.size = 256) (ba : Bnd w 3329) :
    kem_intt.Does O [] [w] fun _ out => out 0 = nttInv w ∧ Bnd (out 0) 3329 := bounded O (intt_does O w sa ba) (nttInv_poly _)
theorem kem_dot.spec (w u v : Vec) (sw : w.size = 256) (su : u.size = 1024) (sv : v.size = 1024) (bu : Bnd u 3329) (bv : Bnd v 3329) :
    kem_dot.Does O [] [w, u, v] fun _ out => out 0 = dot (part u) (part v) ∧ Bnd (out 0) 3329 :=
  bounded O (dot_does O w u v sw su sv bu bv) (dot_poly ..)
theorem kem_sample.spec (x y : Nat) (a rho : Vec) (sa : a.size = 256) (sr : rho.size = 32) (hx : x < 256) (hy : y < 256) :
    kem_sample.Does O [x, y] [a, rho] fun _ out => out 0 = sampleNTT (rho.toList ++ [x, y]) := sample_does O x y a rho sa sr hx hy
end Threshold.KCode
