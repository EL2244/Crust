import MoulinProg.OFormD
import MoulinProg.OTests1
import Prog.Proof.Sample
import Prog.Proof.Tests3
/-! The encrypted shares of the response. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {o : Ops} {U : Setup} {P : SP} {V I : List Nat} {rid : Y} {pub hd sx ks : Vec} {e d x : Nat}

theorem askAll_eval (H : Bytes → Y) (l : List Bytes) : NoCoin (askAll l) ∧ evalH H (askAll l) = l.map H := by
  induction l with
  | nil => exact ⟨trivial, rfl⟩
  | cons x l ih =>
    have nc : ∀ {α β : Type} (T : Skel.Prog Bytes Y α) (f : α → β), NoCoin T → NoCoin (T.map f) := fun T f h => by
      induction T with
      | ret x => trivial
      | ask x g ih => exact fun y => ih y (h y)
      | coin d g ih => exact h.elim
    refine ⟨fun y => nc _ _ ih.1, ?_⟩
    show evalH H ((askAll l).bind fun r => .ret (H x :: r)) = _
    rw [evalH_bind H _ _ ih.1, ih.2]; rfl
theorem encResp_eval (H : Bytes → Y) (key : List FP) (z : List Fq) : evalH H (encRespProg key z) =
    List.zipWith (· ^^^ ·) (List.replicate 32 0 ++ encQ z) ((tab 61 fun c => H (encRespPt key c)).flatMap bytesOf) := by
  show evalH H ((askAll (tab 61 (encRespPt key))).bind fun ys => .ret (List.zipWith (· ^^^ ·) (encRespText z) (ys.flatMap bytesOf))) = _
  rw [evalH_bind H _ _ (askAll_eval H _).1, (askAll_eval H _).2, tab, tab, List.map_map]; rfl
theorem flat_get (g : Nat → Y) (n k : Nat) (hk : k < 64 * n) :
    ((tab n g).flatMap bytesOf).getD k 0 = (bytesOf (g (k / 64))).getD (k % 64) 0 := by
  have l : ∀ m, ((tab m g).flatMap bytesOf).length = 64 * m := fun m => by
    rw [length_rows bytesOf 64 fun _ => by simp [bytesOf], tab_len]
  induction n with
  | zero => omega
  | succ n ih =>
    have e : tab (n + 1) g = tab n g ++ [g n] := by simp [tab, List.range_succ]
    rw [e, List.flatMap_append, List.flatMap_singleton, List.getD_eq_getElem?_getD]
    by_cases c : k < 64 * n
    · rw [List.getElem?_append_left (by rw [l]; exact c), ← List.getD_eq_getElem?_getD, ih c]
    · rw [List.getElem?_append_right (by rw [l]; omega), l, ← List.getD_eq_getElem?_getD, show k / 64 = n by omega,
        show k - 64 * n = k % 64 by omega]
theorem encResp_spec (T : Tied O o) {s u k : Vec} {key : List FP} {z : List Fq} (hs : s.size = 3872) (hz : z.length = 1280 ∧ IsV u 1280 (z.getD · 0))
    (hk : key.length = 10 ∧ IsV k 10 (key.getD · 0)) :
    j_encResp.Does O [] [s, u, k] fun _ out => (out 0).toList = evalH o.H (encRespProg key z) ∧ (out 0).size = 3872 ∧ Bnd (out 0) 256 := by
  have su := hz.2.size
  have sk := hk.2.size
  obtain ⟨F, hF⟩ : ∃ F : Nat → Nat, F = fun n => (bytesOf (o.H (encRespPt key (n / 64)))).getD (n % 64) 0 := ⟨_, rfl⟩
  have tz : tab 1280 (z.getD · 0) = z := by
    rw [← hz.1]; exact List.ext_getElem (by simp [tab]) fun i h1 h2 => by simp [tab, List.getElem?_eq_getElem h2]
  have l6 : (six key).length = 50 := by rw [six, length_rows _ 5 fun _ => tab_len .., hk.1]
  vc_start
  vc_step 1
  vc_call pack_spec O Md.q hz.2 (by rw [size_slice (by simp; omega), lenZ_Q]) (by decide)
  vc_call six_spec O (b := zeros 52) (c := 254) ⟨size_zeros, Bnd.zeros (by decide)⟩ (by decide) hk.1 hk.2
  rw [tz, encZ_Q, size_slice (show 0 + 32 ≤ s.size by omega)] at *
  obtain ⟨s1, e1⟩ : ∃ s1, splice (splice s 0 (zeros 32)) 32 s' = s1 := ⟨_, rfl⟩
  have z1 : s1.size = 3872 := by rw [← e1, size_splice, size_splice, hs]
  have t1 : s1.toList = List.replicate 32 0 ++ encQ z := toList_of_rd (by rw [z1, List.length_append, length_encQ, hz.1]; rfl) fun i hi => by
    rw [← e1, List.getD_eq_getElem?_getD]
    by_cases c : i < 32
    · rw [rd_splice_out (.inl c), rd_splice_in (Nat.zero_le _) (by first | omega | (simp; omega) | simp) (by first | omega | (simp; omega) | simp), rd_zeros,
        List.getElem?_append_left (by simpa using c), List.getElem?_replicate, if_pos c]; rfl
    · rw [rd_splice_in (by omega) (by omega) (by rw [size_splice]; omega), rd_of_toList h_j_pack, List.getElem?_append_right (by simp; omega),
        List.length_replicate, List.getD_eq_getElem?_getD]
  have b1 : Bnd s1 256 := Pf.bnd_of_bytes t1 fun x hx => (List.mem_append.1 hx).elim (fun h => by rw [List.eq_of_mem_replicate h]; decide)
    (encZ_Q z ▸ encZ_bytes z x)
  rw [e1]
  clear e1
  vc_for Bnd b 256 ∧ (∀ n, n < 256 → (wr b 51 n).toList = 254 :: six key ++ [n]) ∧ Bnd s 256 ∧
    ∀ n, n < 3872 → rd s n = if n < 64 * c then rd s1 n ^^^ F n else rd s1 n
  · exact ⟨h_j_six.2.1, h_j_six.2.2, b1, fun n _ => by rw [if_neg (by omega)]⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    vc
    have ey : ∀ t, t < 64 → rd y t = F (64 * c + t) := fun t ht => by
      rw [i2 c (by omega), Pf.stream_64, T.H _ (by simp [l6])] at xof_y
      rw [rd_of_toList xof_y, hF]
      dsimp only
      rw [show (64 * c + t) / 64 = c by omega, show (64 * c + t) % 64 = t by omega]; rfl
    obtain ⟨m, em⟩ : ∃ m, (if c < 60 then 64 else 32) = m := ⟨_, rfl⟩
    have m1 : m = min 64 (3872 - 64 * c) := by rw [← em]; split <;> omega
    vc_for Bnd s 256 ∧ ∀ n, rd s n = if 64 * c ≤ n ∧ n < 64 * c + i then rd s₀ n ^^^ rd y (n - 64 * c) else rd s₀ n
    · exact ⟨i3, fun n => by rw [if_neg (by omega)]⟩
    · obtain ⟨j1, j2⟩ := inv
      have b3 : rd s (64 * c + i) ^^^ rd y i < 256 := Nat.xor_lt_two_pow (n := 8) (j1 _) (bnd_y i)
      rw [em] at hi_i
      vc
      refine ⟨j1.wr b3, fun n => ?_⟩
      rw [rd_wr]
      by_cases d : n = 64 * c + i
      · rw [if_pos ⟨d, by omega⟩, if_pos (by omega), j2, if_neg (by omega), d, Nat.add_sub_cancel_left]
      · rw [if_neg (fun g => d g.1), j2]
        by_cases g : 64 * c ≤ n ∧ n < 64 * c + i
        · rw [if_pos g, if_pos (by omega)]
        · rw [if_neg g, if_neg (by omega)]
    · vc
      rw [em] at inv
      refine ⟨i1.wr (by omega), fun n hn => by rw [wr_wr]; exact i2 n hn, inv.1, fun n hn => ?_⟩
      rw [inv.2, i4 n hn]
      by_cases g : 64 * c ≤ n ∧ n < 64 * c + m
      · rw [if_pos g, if_neg (by omega), if_pos (by omega), ey _ (by omega), show 64 * c + (n - 64 * c) = n by omega]
      · rw [if_neg g]
        by_cases e : n < 64 * c
        · rw [if_pos e, if_pos (by omega)]
        · rw [if_neg e, if_neg (by omega)]
  · vc
    obtain ⟨-, -, i3, i4⟩ := inv
    have lf : ((tab 61 fun c => o.H (encRespPt key c)).flatMap bytesOf).length = 3904 := by
      rw [length_rows bytesOf 64 fun _ => by simp [bytesOf], tab_len]
    have lt : s1.toList.length = 3872 := length_toList'.trans z1
    refine ⟨?_, by omega, i3⟩
    rw [encResp_eval, ← t1]
    refine toList_of_rd (by rw [List.length_zipWith, lt, lf]; omega) fun n hn => ?_
    have hn' : n < 3872 := by omega
    have g := flat_get (fun c => o.H (encRespPt key c)) 61 n (by omega)
    rw [i4 n hn', if_pos (by omega), hF, ← getD_toList, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      List.getElem?_eq_getElem (show n < s1.toList.length by omega), List.getElem?_eq_getElem (l := List.flatMap _ _) (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at g
    exact congrArg _ g.symm
noncomputable def lkAt (o : Ops) (P : SP) (I : List Nat) (y : Sig.NP Int × Nat) : Bytes :=
  evalH o.H (encRespProg (keyOf P.out (phNo I) y.2) (zShare P.out P.share.sec ((nonces I).getD (y.2 / 2) 0) y.1))
noncomputable def lkList (o : Ops) (P : SP) (I : List Nat) (L : List (Sig.NP Int)) (f pos m k : Nat) : Bytes :=
  (((L.zipIdx.take k).filter fun x => (pos + (m - 1) * ((6 * phNo I + x.2) * (f + 1))) % m ≤ f).map (lkAt o P I)).flatten
theorem lkList_succ {L : List (Sig.NP Int)} {f pos m k : Nat} (h : k < L.length) : lkList o P I L f pos m (k + 1) =
    lkList o P I L f pos m k ++ if (pos + (m - 1) * ((6 * phNo I + k) * (f + 1))) % m ≤ f then lkAt o P I (L[k], k) else [] := by
  rw [lkList, List.take_succ_eq_append_getElem (by simpa using h), List.filter_append, List.map_append, List.flatten_append, List.getElem_zipIdx]
  split <;> simp [lkList, *]
theorem lkList_end {L : List (Sig.NP Int)} {f pos m k : Nat} (h : L.length ≤ k) : lkList o P I L f pos m (k + 1) = lkList o P I L f pos m k := by
  rw [lkList, lkList, List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
theorem encResps_spec (T : Tied O o) {xi : Vec} {L : List (Sig.NP Int)} {at0 : Nat} (c : FCtx o U P rid hd sx ks x) (h : Ent U P V I pub e)
    (hL : L.length = 2 * (nonces I).length ∧ Has pub d (L.flatMap encChal) ∧ (∀ z ∈ L, Tern z.coeff) ∧ pub.size < 2 ^ 41)
    (ha : ∀ a ∈ nonces I, Att P a sx 0) (h2 : IsV xi 60 fun n => P.out.p (pv + 8192 * phNo I + 7680 + n)) (hy : x ≤ at0 ∧ at0 ≤ x + 36000) :
    j_encResps.Does O [e, d, at0] [sx, xi, pub, hd, ks] fun r out => let m := (encRespsOf o U P I L).flatten
      r = at0 + m.length ∧ m.length ≤ 23232 ∧ Keeps sx (out 0) at0 (at0 + m.length) ∧ Bnd (out 0) 256 ∧ Has (out 0) at0 m := by
  obtain ⟨r1, r2, bs⟩ := c.room
  obtain ⟨sk, bk⟩ := c.ks_ok
  obtain ⟨f1, f2⟩ := c.free
  obtain ⟨n2, n3, n5, n7, n10, m1, m2, m3, m4, m5, -, eG, -⟩ := c.toHCtx.nums
  obtain ⟨hK, -, t1, t2, t3, -, t4⟩ := batch_places c.ok c.batch.1
  have hK' : P.hd.K ≤ 32 := hK
  have t5 : 30720 + 38976 * P.hd.K ≤ outEnd (U.par P.hd) := by
    have : (U.par P.hd).K = P.hd.K := rfl
    omega
  obtain ⟨a1, a2, a3, bp⟩ := h.at'
  obtain ⟨s2, s3, -, s24, -⟩ := h.set
  obtain ⟨sh, l1, l4, -, -⟩ := h.shape
  have p32 : phNo I < 32 := sh.2.2.2.2.1
  obtain ⟨L1, L2, L3, L4⟩ := hL
  have sh' := c.par.size
  have bh := c.par.bnd
  have sxi := h2.size
  have g1 := (w4_iff.1 c.share.2.2).cut (Nat.le_refl _)
  obtain ⟨F, hF⟩ : ∃ F, F = lkList o P I L (rd hd 3) (rd hd 10) (rd hd 7) := ⟨_, rfl⟩
  vc_start
  vc_call ldq_spec O size_zeros g1 bk.slice (by decide)
  have hs : Coefs s 5 (polyQ P.share.sec.q 0) := coefs_of (k := 5) (h_j_ldq.congr fun n _ => by rw [Nat.zero_add])
  vc_call ntts.spec O _ 5 _ hs (by decide)
  vc
  vc_for l = at0 + (F k).length ∧ (F k).length ≤ 3872 * k ∧ Keeps sx₀ sx at0 (at0 + (F k).length) ∧ Bnd sx 256 ∧ Has sx at0 (F k)
  · have z : F 0 = [] := by rw [hF]; rfl
    rw [z]
    exact ⟨rfl, Nat.le_refl _, (put_start (by omega)).1, bs, (put_start (by omega)).2⟩
  · obtain ⟨i0, i2, k1, b1, i1⟩ := inv
    vc_split
    · have lk : k < L.length := by omega
      have ln : k / 2 ^ 1 < (nonces I).length := by omega
      have pn : rd pub (e + 24 + k / 2 ^ 1) = (nonces I)[k / 2 ^ 1] := has_at s24 ln
      have ak := h.small.1 _ (List.getElem_mem ln)
      have aa := ha _ (List.getElem_mem ln)
      rw [← pn] at ak aa
      obtain ⟨p2, p3⟩ := chal_at L2 lk
      have p5 := L3 _ (List.getElem_mem lk)
      have q1 : (6 * rd pub (e + 3) + k) * (rd hd 3 + 1) ≤ 256 * 64 := Nat.mul_le_mul (by omega) (by omega)
      have q2 : (rd hd 7 - 1) * ((6 * rd pub (e + 3) + k) * (rd hd 3 + 1)) ≤ 128 * (256 * 64) := Nat.mul_le_mul (by omega) q1
      have su := lkList_succ (o := o) (P := P) (I := I) (f := rd hd 3) (pos := rd hd 10) (m := rd hd 7) lk
      rw [← hF, ← s3] at su
      rw [su]
      vc_split
      · rw [if_pos hc]
        have a4 := ((w4_iff.1 aa.2).keep k1.1 fun n _ _ => k1.2 n (.inl (by omega))).cut (m := 1280) (Nat.le_refl _)
        rw [Nat.zero_add, ← n5] at a4
        have c8 : IsC8 (slice pub (d + 256 * k) 256) L[k].coeff := Is.of_toList p3
        vc_call Code.widen.spec O _ _ _ sz_c c8 p5
        vc_call ntt.spec O _ _ (coefs_toq h_widen)
        vc_call cmul.spec O _ _ _ 5 _ L[k] h_ntts h_ntt sz_v (by decide)
        vc_call ldq_spec O sz_y a4 b1.slice (by decide)
        have b2 := h_cmul.bnd
        have b3 := h_j_ldq.bnd
        have hy' := coefs_of (k := 5) h_j_ldq
        vc_step 1
        have hv := isV_of (coefs_add h_cmul hy' h_vadd (by omega))
        have sv := hv.size
        vc_step 1
        have e1 : ∀ y n, (polyQ P.out.q y (n / 256)).coeff (n % 256) = P.out.q (y + n) := fun y n => by
          rw [polyQ, Sig.NP.coeff_ofCoeffs _ (Nat.mod_lt _ (by decide)), Nat.add_assoc, Nat.div_add_mod]
        have gd : (nonces I).getD (k / 2) 0 = rd pub (e + 24 + k / 2 ^ 1) := by
          rw [show k / 2 = k / 2 ^ 1 from rfl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ln]; exact pn.symm
        have hz : IsV v 1280 ((zShare P.out P.share.sec ((nonces I).getD (k / 2) 0) L[k]).getD · 0) := hv.congr fun n hn => by
          rw [zShare, tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, gd, Option.map_some, Option.getD_some, ← e1]
          exact Lean.Grind.AddCommMonoid.add_comm _ _
        have hk : IsV (slice xi (10 * k) 10) 10 ((keyOf P.out (phNo I) k).getD · 0) := (h2.slice (by omega)).congr fun n hn => by
          rw [keyOf, tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some, Option.getD_some]
          simp only [Nat.add_assoc]
        vc_call encResp_spec O T (s := slice sx l 3872) (size_slice (by omega)) ⟨tab_len .., hz⟩ ⟨tab_len .., hk⟩
        obtain ⟨u1, u2, u3⟩ := h_j_encResp
        vc
        replace u1 : sx'.toList = lkAt o P I (L[k], k) := u1
        have l3 : (lkAt o P I (L[k], k)).length = 3872 := by rw [← u1, length_toList', u2]
        refine ⟨by rw [List.length_append]; omega, by rw [List.length_append]; omega,
          put_more k1 b1 i1 u1 (fun x hx => u3.mem (u1 ▸ hx)) (by omega) (by omega)⟩
      · rw [if_neg hc, List.append_nil]
        vc
        exact ⟨i0, by omega, k1, b1, i1⟩
    · vc
      have su := lkList_end (o := o) (P := P) (I := I) (L := L) (f := rd hd 3) (pos := rd hd 10) (m := rd hd 7) (k := k) (by omega)
      rw [← hF] at su
      rw [su]
      exact ⟨i0, by omega, k1, b1, i1⟩
  · vc
    have e4 : F 6 = (encRespsOf o U P I L).flatten := by
      rw [hF, lkList, List.take_of_length_le (by simp; omega), encRespsOf, locked, eG, ← n10, ← n7, ← n3]; rfl
    rw [← e4]
    exact ⟨inv.1, by have := inv.2.1; omega, inv.2.2⟩
end Threshold.JPf
