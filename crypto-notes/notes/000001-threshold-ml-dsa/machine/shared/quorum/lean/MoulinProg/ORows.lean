import MoulinProg.OLate
import MoulinProg.OShut
import MoulinProg.OForm2
import MoulinProg.ORowsC
/-! The parts of message 3. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle) {o : Ops} {U : Setup} {P : SP} {rid : Y} {pub sec hd sx ks : Vec} {V I : List Nat} {e x t : Nat}

theorem parts3_spec (T : Tied O o) {xi a : Vec} {vs : List FP} (c : FCtx o U P rid hd sx ks x) (h : Ent U P V I pub e) (hx : xi.size = 60)
    (ht : ∀ u ∈ kitsOf V I, NonceKit U P u sx 0) (ha : a.size = 10 ∧ vs.length = 2 * (nonces I).length ∧ ∀ z, z < vs.length → rd a z = (vs.getD z 0).val) :
    j_pieces.Does O [e, x] [sx, xi, pub, hd, ks, a] fun r out => let b := partsOf o U P I (opensOf V I vs)
      r = x + b.length ∧ b.length ≤ 51308 ∧ Has (out 0) x b ∧ Keeps sx (out 0) x (x + b.length) ∧ Bnd (out 0) 256 ∧ IsV (out 1) 60 (xiAt P.out (phNo I)) := by
  obtain ⟨os, rfl⟩ : ∃ os, os = o := ⟨_, rfl⟩
  obtain ⟨at0, rfl⟩ : ∃ y, y = x := ⟨_, rfl⟩
  obtain ⟨zz, rfl⟩ : ∃ y, y = a := ⟨_, rfl⟩
  have cx := c
  have sxi := hx
  clear c hx
  obtain ⟨r1, r2, bs⟩ := cx.room
  obtain ⟨sk, bk⟩ := cx.ks_ok
  obtain ⟨f1, f2⟩ := cx.free
  obtain ⟨n2, -, -, n7, -, -, m2, m3, m4, m5, -⟩ := cx.toHCtx.nums
  obtain ⟨hK, eT, t1, t2, t3, -⟩ := batch_places cx.ok cx.batch.1
  have tp : ∀ u ∈ kitsOf V I, 0 + kitAt (U.par P.hd) + 1968 * u + 8 * 246 ≤ at0 := fun u hu => by have := h.small.2.1 u hu; omega
  obtain ⟨a1, a2, a3, bp⟩ := h.at'
  obtain ⟨s2, s3, -⟩ := h.set
  obtain ⟨-, l1, l4, -⟩ := h.shape
  have p24 := h.small.2.2
  have sh := cx.par.size
  have bh := cx.par.bnd
  have sz := ha.1
  have e3 : rd hd 3 = (partySlotOf U P).f := cx.par.par.2.2.1
  have e7 : (partySlotOf U P).peers.length + 1 = rd hd 7 := (mates_len cx.toHCtx).trans n7.symm
  have f7 : 2 * rd hd 3 + 1 ≤ rd hd 7 := by have := cx.ok.S_len; have := cx.par.par.2.2.1; omega
  have pG : (partySlotOf U P).peers.Nodup ∧ ∀ k ∈ (partySlotOf U P).peers, k.val < 128 :=
    ⟨(cx.ok.S_sorted.imp fun h => Fin.ne_of_lt h).filter _, fun k hk => cx.ok.S_old k (List.mem_filter.1 hk).1⟩
  have pi : (partySlotOf U P).i.val < 128 ∧ rd hd 2 + 1 = (partySlotOf U P).i.val + 1 := ⟨cx.ok.S_old _ cx.batch.2, congrArg (· + 1) n2⟩
  obtain ⟨F, F0, F1, F2, F3⟩ := pieces_fold (fun j => if j = 0 then encP (partOf (partySlotOf U P) P.out I (opensOf V I vs) j)
    else shutOf os P I (.part (partySlotOf U P) (opensOf V I vs) j)) ⟨l1, l4⟩
  replace F3 : F 3 = partsOf os U P I (opensOf V I vs) := F3.trans (by simp [partsOf])
  have ow := owns_spec O T cx (a := Lang.zeros 7680) (y := Lang.zeros 128) ⟨size_zeros, Bnd.zeros (by decide)⟩ size_zeros p24
  have fa := fars_spec O T cx (a := Lang.zeros 7680) ⟨size_zeros, Bnd.zeros (by decide)⟩ p24
  rw [← F3]
  clear t1 t2 t3 hK eT r1 f1 F3 n7
  generalize partySlotOf U P = G at *
  vc_start
  vc_step 3
  have ec : c = 11 + 30 * (g - f) := hc
  have eg : g = G.peers.length := by omega
  have ef : f = G.f := hf.trans e3
  have fg : 1 ≤ f ∧ 2 * f ≤ g ∧ g ≤ 127 := by omega
  have lc : c ≤ 3791 := by omega
  vc_call j_bytes.spec O c Fields.P (by omega)
  have em := h_j_bytes.1
  have lm : m ≤ 17060 := by rw [em, lenZ_P]; unfold lenP; omega
  vc_call Does.args' O ow _ (by rw [s3])
  obtain ⟨ba, x1, x2, x3, x4⟩ := h_j_owns
  vc_call Does.args' O fa _ (by rw [s3])
  obtain ⟨⟨sb, bb⟩, b3⟩ := h_j_fars
  have sa := ba.1
  have XI : IsV (slice a 0 60) 60 (xiAt P.out (phNo I)) := ⟨size_slice (by omega), fun k hk => by rw [rd_slice_lt hk, Nat.zero_add]; exact x3 k hk⟩
  have O0 : ∀ s, s ≤ 10 → Owns G P.out (phNo I) s (rd pub (e + 2)) a := fun s hs z q =>
    have l : z < 60 := by unfold Col at q; omega
    ⟨x3 z l, fun u k eu => (x4 u k eu).2 z l⟩
  have X := fun u k eu => (x4 u k eu).1
  clear x3 x4 ow fa
  vc_step 1
  vc_call partySlot_rests O (g := g) (d := f) (m := slice b (60 * g) 60) pG pi ⟨eg, by omega, by omega⟩ (by decide) (by omega) ⟨x1, x2, X⟩ ba
    ⟨size_slice (by omega), bb.slice⟩ (O0 0 (by decide))
  have R1 := h_j_rests
  have z1 := R1.bm.1
  vc_call partySlot_rests O (g := g) (d := 2 * f) pG pi ⟨eg, by omega, by omega⟩ (by decide) (by omega) ⟨x1, x2, X⟩ R1.ba R1.bm
    (R1.owns (by omega) (by omega) (O0 10 (by decide)))
  have R2 := h_j_rests
  have bb2 := (bb.splice (o := 60 * g) R1.bm.2).splice (o := 60 * g) R2.bm.2
  have ba2 := R2.ba
  rw [ef] at R1 R2
  have ld := fun j (hj : j < rd pub (e + 2)) => laid_of R1 R2 ⟨eg, by omega⟩ ⟨hj, by omega⟩ sb b3
  clear R1 R2 O0 X b3
  vc
  vc_for y = at0 + (F j).length ∧ (F j).length ≤ 17124 * j - 64 ∧ Keeps sx₀ sx at0 (at0 + (F j).length) ∧ Bnd sx 256 ∧ Has sx at0 (F j)
  · rw [F0]
    exact ⟨rfl, Nat.le_refl _, (put_start (by omega)).1, bs, (put_start (by omega)).2⟩
  · obtain ⟨i0, i2, k1, b1, i1⟩ := inv
    vc_split
    · have jn : j < rd pub (e + 2) := hc
      vc_call share_spec O (k := j) (cx.toHCtx.keep ⟨k1.1, b1⟩) h
        (fun u hu => W8.keep (ht u hu) k1.1 fun z _ q => k1.2 z (.inl (by have := tp u hu; omega))) ha (by omega)
      vc_call Does.args' O (part_spec O (y := bOf ((opensOf V I vs).map (bShare P.out)) j) (ld j jn) sz_v ba2
        ⟨by rw [size_splice, size_splice]; exact sb, bb2⟩ ⟨eg, ef⟩ fg hi_j) _ (by rw [h_j_share])
      obtain ⟨v1, v2⟩ := h_j_part
      have lp : (partOf G P.out I (opensOf V I vs) j).length = c := (length_part (by omega) ..).trans (by omega)
      have PV : IsV (slice v 0 c) c ((partOf G P.out I (opensOf V I vs) j).getD · 0) :=
        ⟨size_slice (by omega), fun k hk => by rw [rd_slice_lt hk, Nat.zero_add]; exact v2 k (by omega)⟩
      have su := F1 j (by omega)
      have ev : shutOf os P I (.part G (opensOf V I vs) j) = _ := part_eval os.H j (keyO P.out (phNo I) (j - 1) 0) (partOf G P.out I (opensOf V I vs) j)
      rw [ev] at su
      clear ev v2
      generalize partOf G P.out I (opensOf V I vs) j = Lp at *
      have et : encZ (tab c (Lp.getD · 0)) = encP Lp := by rw [← lp, tab_own, encZ_P]
      have le : (encP Lp).length = m := by rw [← encZ_P, length_encZ, lp, em]
      have be : IsBytes (encP Lp) := encZ_P Lp ▸ encZ_bytes Lp
      have pk := fun (s : Vec) (q : s.size = m) => pack_spec O Md.P PV (q.trans em) (by omega)
      rw [et] at pk
      vc_split
      · vc_call pk
        have u1 := h_j_pack
        vc
        rw [su, if_pos hc]
        exact ⟨by rw [List.length_append]; omega, by rw [List.length_append]; omega, put_more k1 b1 i1 u1 be i0 (by omega)⟩
      · rw [if_neg hc] at su
        vc_step 1
        vc_call pk
        have u1 := h_j_pack
        have u2 := (size_of_toList u1).trans le
        have u3 := Pf.bnd_of_bytes u1 be
        vc_call key_spec O (j := j - 1) (s := 2) sz_key XI (by omega) (by decide)
        have kv : IsV key 10 ((keyO P.out (phNo I) (j - 1) 0).getD · 0) := h_j_key
        obtain ⟨w1, w2⟩ := under_head (a := sx) (y := y) (by omega) u2 (size_slice (a := sx) (o := y) (n := 64) (by omega))
        have w3 := (size_of_toList w1)
        have w4 : (List.replicate 64 0 ++ encP Lp).length = 64 + m := by rw [List.length_append, List.length_replicate, le]
        rw [u1] at w1 w3
        vc_call shut_spec O T (a := 250 - 2 * j) (key := keyO P.out (phNo I) (j - 1) 0) ⟨Nat.le_trans (Nat.le_of_eq w3) (by omega), ((b1.splice (Bnd.zeros (by decide))).splice u3).slice⟩
          ⟨tab_len .., kv⟩ ⟨by omega, by omega⟩
        obtain ⟨y1, y2, y3⟩ := h_j_shut
        rw [w3] at y1 y3
        rw [w1] at y3
        dsimp only at su
        rw [← y3] at su
        replace y1 := y1.trans w4
        have y4 := length_toList'.trans y1
        clear y3 w1 w3 w4
        vc
        rw [su, w2 _ y1]
        exact ⟨by rw [List.length_append, y4]; omega, by rw [List.length_append, y4]; omega,
          put_more k1 b1 i1 rfl (fun _ q => y2.mem q) i0 (by rw [y4]; omega)⟩
    · vc
      rw [F2 j (by omega)]
      exact ⟨i0, by omega, k1, b1, i1⟩
  · vc
    exact ⟨inv.1, by have := inv.2.1; omega, inv.2.2.2.2, inv.2.2.1, inv.2.2.2.1, XI⟩
end Threshold.JPf
