import MoulinProg.OFormD
import MoulinProg.OShut
import MoulinProg.OLate
import Prog.Proof.Sample
import Prog.Proof.Tests3
/-! The encrypted shares of the response. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {o : Ops} {U : Setup} {P : SP} {V I : List Nat} {rid : Y} {pub hd sx ks : Vec} {e d x : Nat}

theorem encRespsOf_succ {L : List (Sig.NP Int)} {lk n k : Nat} (h : k < L.length) : encRespsOf o P I (L.take (k + 1)) lk n = encRespsOf o P I (L.take k) lk n ++
    if lk.testBit k then shutOf o P I (.encResp k L[k]) else (shutOf o P I (.encResp k L[k])).take n := by
  rw [encRespsOf, encRespsOf, List.take_succ_eq_append_getElem h, List.zipIdx_append, List.flatMap_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt h)]
  simp
theorem encResp_is (g : Nat) (c : Sig.NP Int) : shutOf o P I (.encResp g c) = xorS o.H (254 - g) (keyOf P.out (phNo I) g)
    (List.replicate 64 0 ++ encQ (zShare P.out P.share.sec ((nonces I).getD (g / 2) 0) c)) := encResp_eval _ _ _ (tab_len ..)
theorem encResp_len (g : Nat) (c : Sig.NP Int) : (shutOf o P I (.encResp g c)).length = 5440 := by
  rw [encResp_is, (xorS_facts ..).1, List.length_append, length_encQ, zShare, tab_len]; rfl
/-- The choice of one challenge without heads gives its encrypted share of the response. -/
theorem encResps_one {L : List (Sig.NP Int)} {g : Nat} (h : g < L.length) : encRespsOf o P I L (2 ^ g) 0 = shutOf o P I (.encResp g (L.getD g 0)) := by
  have k : ∀ k, k ≤ L.length → encRespsOf o P I (L.take k) (2 ^ g) 0 = if g < k then shutOf o P I (.encResp g L[g]) else [] := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [encRespsOf_succ (by omega), ih (by omega), Nat.testBit_two_pow]
      by_cases c : g = k
      · subst c; simp
      · by_cases d : g < k
        · simp [c, d, show g < k + 1 by omega]
        · simp [c, d, show ¬ g < k + 1 by omega]
  have := k _ (Nat.le_refl _)
  rw [List.take_length, if_pos h] at this
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem encResp_text {s : Vec} {l m : Nat} {b : Bytes} (hb : b.length = 5376) (hs : l + 5440 ≤ s.size) (hm : m ≤ 64 ∨ (m = 5440 ∧ Has s (l + 64) b)) :
    (slice (splice s l (zeros 64)) l m).toList = (List.replicate 64 0 ++ b).take m := by
  have z : (slice (splice s l (zeros 64)) l m).size = m := size_slice (by rw [size_splice]; omega)
  have ll : ((List.replicate 64 0 ++ b).take m).length = m := by rw [List.length_take, List.length_append, List.length_replicate]; omega
  refine toList_of_rd (z.trans ll.symm) fun i hi => ?_
  have hi' : i < m := by omega
  rw [rd_slice_lt hi', List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi']
  by_cases c : i < 64
  · rw [rd_splice_in (by omega) (by rw [size_zeros]; omega) (by first | omega | (rw [size_zeros]; omega)), rd_zeros,
      List.getElem?_append_left (by simpa using c), List.getElem?_replicate, if_pos c]; rfl
  · have h := (hm.resolve_left (by omega)).2.get (k := i - 64) (by omega)
    rw [rd_splice_out (by rw [size_zeros]; omega), List.getElem?_append_right (by simp; omega), List.length_replicate, ← List.getD_eq_getElem?_getD, ← h]
    congr 1; omega
theorem encResps_spec (T : Tied O o) {xi : Vec} {L : List (Sig.NP Int)} {at0 lk heads : Nat} (c : FCtx o U P rid hd sx ks x) (h : Ent U P V I pub e)
    (hL : L.length = 2 * (nonces I).length ∧ Has pub d (L.flatMap encChal) ∧ (∀ z ∈ L, Tern z.coeff) ∧ pub.size < 2 ^ 41)
    (ha : ∀ a ∈ nonces I, Att P a sx 0) (h2 : IsV xi 60 (xiAt P.out (phNo I))) (hy : x ≤ at0 ∧ at0 ≤ x + 52000) (hl : lk < 256 ∧ heads ≤ 1) :
    j_encResps.Does O [e, d, at0, lk, heads] [sx, xi, pub, hd, ks] fun r out => let m := encRespsOf o P I L lk (64 * heads)
      r = at0 + m.length ∧ m.length ≤ 32640 ∧ Keeps sx (out 0) at0 (at0 + 32640) ∧ Bnd (out 0) 256 ∧ Has (out 0) at0 m := by
  obtain ⟨r1, r2, bs⟩ := c.room
  obtain ⟨sk, bk⟩ := c.ks_ok
  obtain ⟨f1, f2⟩ := c.free
  obtain ⟨n2, n3, n5, n7, n10, m1, m2, m3, m4, m5, -, eG, -⟩ := c.toHCtx.nums
  obtain ⟨hK, -, t1, t2, t3, -, t4⟩ := batch_places c.ok c.batch.1
  have hK' : P.hd.K ≤ 32 := hK
  have t5 : 38912 + 51264 * P.hd.K ≤ outEnd (U.par P.hd) := by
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
  obtain ⟨q1, q2⟩ := hl
  obtain ⟨F, hF⟩ : ∃ F : Nat → Bytes, F = fun k => encRespsOf o P I (L.take k) lk (64 * heads) := ⟨_, rfl⟩
  vc_start
  vc_call ldq_spec O size_zeros g1 bk.slice (by decide)
  have hs : Coefs s 7 (polyQ P.share.sec.q 0) := coefs_of (k := 7) (h_j_ldq.congr fun n _ => by rw [Nat.zero_add])
  vc_call ntts.spec O _ 7 _ hs (by decide)
  vc
  vc_for l = at0 + (F k).length ∧ (F k).length ≤ 5440 * k ∧ Keeps sx₀ sx at0 (at0 + 32640) ∧ Bnd sx 256 ∧ Has sx at0 (F k)
  · have z : F 0 = [] := by rw [hF]; rfl
    rw [z]
    exact ⟨rfl, Nat.le_refl _, ⟨rfl, fun _ _ => rfl⟩, bs, (put_start (by omega)).2⟩
  · obtain ⟨i0, i2, k1, b1, i1⟩ := inv
    vc_split
    · have lk' : k < L.length := by omega
      have ln : k / 2 ^ 1 < (nonces I).length := by omega
      have pn : rd pub (e + 24 + k / 2 ^ 1) = (nonces I)[k / 2 ^ 1] := has_at s24 ln
      have ak := h.small.1 _ (List.getElem_mem ln)
      have aa := ha _ (List.getElem_mem ln)
      rw [← pn] at ak aa
      obtain ⟨p2, p3⟩ := chal_at L2 lk'
      have p5 := L3 _ (List.getElem_mem lk')
      have su : F (k + 1) = F k ++ if lk.testBit k then shutOf o P I (.encResp k L[k]) else (shutOf o P I (.encResp k L[k])).take (64 * heads) := by
        rw [hF]; exact encRespsOf_succ lk'
      have tb : lk.testBit k = true ↔ lk / 2 ^ k % 2 ^ 1 = 1 := by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
      generalize L[k] = ck at p3 p5 su
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = zShare P.out P.share.sec ((nonces I).getD (k / 2) 0) ck := ⟨_, rfl⟩
      have lZ : Z.length = 1792 := by rw [hZ, zShare, tab_len]
      have lQ : (encQ Z).length = 5376 := by rw [length_encQ, lZ]
      obtain ⟨s0, e0⟩ : ∃ s0, s0 = sx := ⟨_, rfl⟩
      have k0 := k1.1
      vc_step 1
      vc_cut Keeps s0 sx (l + 64) (l + 5440) ∧ Bnd sx 256 ∧ if lk.testBit k then m = 5440 ∧ Has sx (l + 64) (encQ Z) else m = 64 * heads
      · vc_split
        · have a4 := ((w4_iff.1 aa.2).keep k1.1 fun n _ _ => k1.2 n (.inl (by omega))).cut (m := 1792) (Nat.le_refl _)
          rw [Nat.zero_add, ← n5] at a4
          have c8 : IsC8 (slice pub (d + 256 * k) 256) ck.coeff := Is.of_toList p3
          vc_call Code.widen.spec O _ _ _ sz_c c8 p5
          vc_call ntt.spec O _ _ (coefs_toq h_widen)
          vc_call cmul.spec O _ _ _ 7 _ ck h_ntts h_ntt sz_v (by decide)
          vc_call ldq_spec O sz_y a4 b1.slice (by decide)
          have b2 := h_cmul.bnd
          have b3 := h_j_ldq.bnd
          have hy' := coefs_of (k := 7) h_j_ldq
          vc_step 1
          have hv := isV_of (coefs_add h_cmul hy' h_vadd (by omega))
          have sv := hv.size
          vc_step 1
          have e1 : ∀ y n, (polyQ P.out.q y (n / 256)).coeff (n % 256) = P.out.q (y + n) := fun y n => by
            rw [polyQ, Sig.NP.coeff_ofCoeffs _ (Nat.mod_lt _ (by decide)), Nat.add_assoc, Nat.div_add_mod]
          have gd : (nonces I).getD (k / 2) 0 = rd pub (e + 24 + k / 2 ^ 1) := by
            rw [show k / 2 = k / 2 ^ 1 from rfl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ln]; exact pn.symm
          have hz : IsV v 1792 ((zShare P.out P.share.sec ((nonces I).getD (k / 2) 0) ck).getD · 0) := hv.congr fun n hn => by
            rw [zShare, tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, gd, Option.map_some, Option.getD_some, ← e1]
            exact Lean.Grind.AddCommMonoid.add_comm _ _
          rw [← hZ] at hz
          have tz : tab 1792 (Z.getD · 0) = Z := by
            rw [← lZ]; exact List.ext_getElem (by simp [tab]) fun i h1 h2 => by simp [tab, List.getElem?_eq_getElem h2]
          vc_call pack_spec O Md.q (s := slice sx (l + 64) 5376) hz (by rw [size_slice (by omega), lenZ_Q]) (by decide)
          rw [tz, encZ_Q] at h_j_pack
          have w1 := size_of_toList h_j_pack
          vc
          rw [if_pos (tb.2 hc), e0]
          refine ⟨⟨size_splice, fun n hn => rd_splice_out (by omega)⟩, b1.splice (Pf.bnd_of_bytes h_j_pack (encZ_Q Z ▸ encZ_bytes Z)), by first | rfl | omega, ?_⟩
          rw [← h_j_pack]; exact Has.splice (by omega)
        · vc
          rw [if_neg fun z => hc (tb.1 z), e0]
          exact ⟨⟨rfl, fun _ _ => rfl⟩, b1, by first | rfl | omega⟩
      obtain ⟨c1, c2, c3⟩ := hcut
      rw [← e0] at k1 i1 k0
      have c0 := c1.1
      have mm : m ≤ 64 ∨ (m = 5440 ∧ Has sx (l + 64) (encQ Z)) := by split at c3; exact .inr c3; exact .inl (by omega)
      have m9 : m ≤ 5440 := by omega
      have tx := encResp_text lQ (by omega) mm
      have eq : (if lk.testBit k then shutOf o P I (.encResp k ck) else (shutOf o P I (.encResp k ck)).take (64 * heads)) =
          xorS o.H (254 - k) (keyOf P.out (phNo I) k) ((List.replicate 64 0 ++ encQ Z).take m) := by
        rw [xorS_take, hZ, ← encResp_is]
        split at c3
        · next z => rw [if_pos z, List.take_of_length_le (by rw [encResp_len]; omega)]
        · next z => rw [if_neg z, c3]
      rw [eq, ← tx] at su
      vc_step 1
      vc_call key_spec O (j := k / 2 ^ 1) (s := k % 2 ^ 1) sz_key h2 (by omega) (by omega)
      have hk : IsV key 10 ((keyOf P.out (phNo I) k).getD · 0) := by
        have g := h_j_key
        rw [keyOf]
        by_cases z : k % 2 = 0
        · rw [if_pos z]; rw [if_pos (show k % 2 ^ 1 = 0 from z)] at g; exact g
        · rw [if_neg z]; rw [if_neg (show ¬ k % 2 ^ 1 = 0 from z), if_pos (show k % 2 ^ 1 = 1 by omega)] at g; exact g
      have sy := hk.size
      have z32 : (slice sx l 64).size = 64 := size_slice (by omega)
      try rw [z32]
      obtain ⟨s1, e1⟩ : ∃ s1, splice sx l (zeros 64) = s1 := ⟨_, rfl⟩
      have y1 : s1.size = sx.size := by rw [← e1, size_splice]
      have y2 : Bnd s1 256 := by rw [← e1]; exact c2.splice (Bnd.zeros (by decide))
      have y3 : ∀ n, n < l ∨ l + 64 ≤ n → rd s1 n = rd sx n := fun n hn => by rw [← e1]; exact rd_splice_out (by rw [size_zeros]; exact hn)
      rw [e1] at su ⊢
      have y4 : (slice s1 l m).size = m := size_slice (by omega)
      vc_call shut_spec O T (s := slice s1 l m) (a := 254 - k) (key := keyOf P.out (phNo I) k) ⟨by omega, y2.slice⟩ ⟨tab_len .., hk⟩ ⟨by omega, by omega⟩
      obtain ⟨u1, u2, u3⟩ := h_j_shut
      rw [xorS, show (slice s1 l m).toList.length = (slice s1 l m).size from length_toList', ← u3] at su
      have u4 := size_of_toList (u3.trans u3.symm)
      vc
      rw [su, List.length_append]
      refine ⟨by omega, by omega, ⟨by rw [size_splice]; omega, fun n hn => ?_⟩, y2.splice u2, has_append.2 ⟨?_, ?_⟩⟩
      · rw [rd_splice_out (by omega), y3 n (by omega), c1.2 n (by omega), k1.2 n hn]
      · exact i1.keep (by rw [size_splice]; omega) fun n _ _ => by rw [rd_splice_out (by omega), y3 n (by omega), c1.2 n (by omega)]
      · rw [← i0]; exact Has.splice (by omega)
    · vc
      have su : F (k + 1) = F k := by rw [hF]; dsimp only; rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [su]
      exact ⟨i0, by omega, k1, b1, i1⟩
  · vc
    have e4 : F 6 = encRespsOf o P I L lk (64 * heads) := by rw [hF]; dsimp only; rw [List.take_of_length_le (by omega)]
    rw [← e4]
    exact ⟨inv.1, by have := inv.2.1; omega, inv.2.2⟩
end Threshold.JPf
