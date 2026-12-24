import CoordinatorProg.REcho
/-! The entry call. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
theorem cl_ex {p : Lang.Proc} {xs : List Nat} {bs : List Vec} {Q : Nat → (Nat → Vec) → Prop} (h : p.Does O xs bs Q) : ∃ r z, Q r z := by
  have g := h []
  unfold wp at g
  split at g
  · obtain ⟨-, r, -, q⟩ := g; exact ⟨_, _, q⟩
  · exact g.elim
theorem cl_blank : Blank (Lang.zeros 12288) 0 := ⟨size_zeros, Bnd.zeros (by decide), fun _ _ => rd_zeros⟩
theorem cl_head {p e r : Nat} (hp : p < 256) (he : e < 256) (hr : r < 256) :
    Put (Lang.zeros 12288) (wr (wr (wr (Lang.zeros 12288) 1 p) 0 e) 2 r) 0 [e, p, r] 3 := by
  have p1 := cl_blank.wr (by decide) he
  have p2 := (cl_blank.put p1).wr (by decide) hp
  have p3 := ((cl_blank.put p1).put p2).wr (by decide) hr
  have c : wr (wr (Lang.zeros 12288) 1 p) 0 e = wr (wr (Lang.zeros 12288) 0 e) 1 p := vec_ext (by simp only [size_wr]) fun z _ => by
    simp only [rd_wr, size_wr]; split <;> split <;> omega
  rw [c]
  exact (p1.trans p2).trans p3
theorem cl_end {e : Nat} {p q : Bytes} (P : Put (Lang.zeros 12288) a 0 p e) (h : p = q) : e ≤ 12288 ∧ Bnd a 256 ∧ (slice a 0 e).toList = q := by
  have a1 := P.has.1.1
  have a2 := P.has.2
  rw [P.size, size_zeros] at a1
  exact ⟨by omega, P.bnd, h ▸ P.whole⟩
theorem cl_sum {v : Place} (g : Sat s v h a) : (slice a 2048 64).toList = h.sum.getD (Out.zeros 64) := by
  rw [show (slice a 2048 64).toList = _ from g.data.sum.slab (c := 0) (e := 64) (by decide) (by rw [g.data.size]; decide)]
  cases e : h.sum with
  | none => decide
  | some t =>
    have := g.ok.sum t e
    exact List.ext_getElem (by rw [ec_slab]; exact this.symm) fun z a b => by simp [slab, tab, List.getD_eq_getElem?_getD] at a b ⊢; simp [b]
theorem echo_sum (v : Place) (t : Bytes) : echo s D k v t = echo s D k v [] ++ t := by
  simp only [echo, Plan.wire, flatY, List.flatMap_nil, List.append_nil]
theorem dial_spec (H : Hd o s hd) (S : PartySlots s D sec) (L : Lists s D cb) (hi : i < s.S.length) {lk : Nat} (e : l = lk % 4 ^ s.n) (hg : k = D.chalIx ∧ k ≤ 8)
    (z : out = Lang.zeros 12288) : r_dial.Does O [i, l, k] [out, sec, cb, hd] fun r z =>
      r ≤ 12288 ∧ Bnd (z 0) 256 ∧ (slice (z 0) 0 r).toList = (dial s D (s.at i) lk).2 := by
  have sh := H.size
  have bh := H.bnd
  have sc := L.1
  have ss := S.1
  have bs := S.2.1
  have w := H.ok
  have n6 := H.nums.2.2.2.2.2.2
  have g := S.2.2 i hi
  obtain ⟨-, f1, -, -, f4, f11⟩ := g.flags.nums
  rw [← partySlot_rd (by omega)] at f1 f4 f11
  have l64 : l < 64 := by
    have : 4 ^ s.n ≤ 4 ^ 3 := Nat.pow_le_pow_right (by decide) w.2.2.2.2
    have : lk % 4 ^ s.n < 4 ^ s.n := Nat.mod_lt _ (Nat.pow_pos (by decide))
    omega
  obtain ⟨rfl, g8⟩ := hg
  subst z
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  vc_start
  vc_step 4
  subst hy
  have ek : (D.partySlot (s.at i)).out = k := by omega
  have p6 : phNo s.I < 256 := n6 ▸ bh 6
  rw [n6]
  vc_split
  · vc_step 2
    have p0 := cl_head p6 (show 8 < 256 by decide) (show k - 2 < 256 by omega)
    have B := cl_blank.put p0
    vc_split
    · vc_call slots_spec O H B S hi (c := 118784) (n := 64) (d := 0) (t := fun v => vtag s D v (s.at i)) (by omega) (fun u hu ne => by
        have := H.slot hi hu ne.symm
        exact (S.2.2 u hu).data.m1.slab (by split at this <;> omega) (by rw [(S.2.2 u hu).data.size]; omega))
      vc
      refine cl_end (p0.trans h_r_slots.2) ?_
      simp only [dial, ek, hc]; rfl
    vc_split
    · vc_call echo_spec O H B S hi L (show 0 < 2 by decide) (by decide)
      obtain ⟨p1, l1⟩ := h_r_echo
      have e3 := cl_sum g
      rw [← partySlot_slice (by decide)] at e3
      have s3 : (slice sec (262144 * i + 2048) 64).size = 64 := size_slice (by omega)
      have s4 : (slice out l 64).size = 64 := size_slice (by omega)
      vc
      rw [hl]
      refine cl_end ((p0.trans p1).trans ((B.put p1).splice s3 (by omega) bs.slice)) ?_
      simp only [dial, ek, hc, e3]; rw [echo_sum _ (Option.getD _ _)]; rfl
    vc_split
    · vc_step 1
      have p1 := B.wr (v := l) (by decide) (by omega)
      vc_call echo_spec O H (B.put p1) S hi L (show 1 < 2 by decide) (by decide)
      vc
      refine cl_end ((p0.trans p1).trans h_r_echo.1) ?_
      simp only [dial, ek, hc, e]; rfl
    vc_split
    · have c3 := g.ok.chk (.inr (by omega))
      vc_step 1
      have p1 := B.wr (v := rd sec (262144 * i + 4)) (by decide) (bs _)
      vc_call terms_spec O H (B.put p1) S hi L (show rd sec (262144 * i + 4) < 3 by omega) rfl
      vc
      refine cl_end ((p0.trans p1).trans h_r_terms.2) ?_
      simp only [dial, ek, hc, f4]; rfl
    · omega
  vc_step 1
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  · have k3 := g.ok.keys.1
    obtain ⟨k1, k2⟩ := g.key
    rw [← partySlot_slice (by omega), ← f11, ← Nat.add_assoc] at k1
    have p0 := cl_head p6 (show 11 < 256 by decide) (show D.chalIx < 256 by omega)
    have p1 := (cl_blank.put p0).wr (v := 7 - k) (by decide) (by omega)
    vc_step 3
    vc_call ld_spec O Md.P (a := Lang.zeros 10) size_zeros k1 bs.slice (by decide)
    vc_call fun z (h : Array.size z = 45) => pack_spec O Md.P (s := z) h_j_ld (h.trans (by decide +kernel)) (by decide)
    vc
    rw [encZ_P, ← eq_tab k2] at h_j_pack
    refine cl_end ((p0.trans p1).trans (((cl_blank.put p0).put p1).splice sz_out' (by decide) (Pf.bnd_of_bytes h_j_pack (encZ_P _ ▸ encZ_bytes _)))) ?_
    rcases hc with hc | hc <;> simp only [dial, ek, hc, h_j_pack] <;> rfl
  vc_split
  · vc
    have p0 := cl_head p6 (show 11 < 256 by decide) (show 6 < 256 by decide)
    refine cl_end (p0.trans ((cl_blank.put p0).zeros (n := 46) (by decide))) ?_
    simp only [dial, ek, hc]; rfl
  · vc
    refine ⟨by decide, (Bnd.zeros (by decide)).wr p6, ?_⟩
    rw [slice_zero]
    simp only [dial, ek]
    split <;> first | omega | rfl
theorem dial_bytes (W : Whole o s D pub sec) {v : Place} (hv : v ∈ s.S) (lk : Nat) : IsBytes (dial s D v lk).2 := by
  obtain ⟨u, hu, rfl⟩ := W.fix.hd.pos hv
  obtain ⟨r, z, -, b, e⟩ := cl_ex _ (dial_spec (fun _ _ => 0) W.fix.hd W.partySlots W.cb hu (lk := lk) rfl ⟨rfl, W.st.chalIx.1⟩ rfl)
  exact e ▸ fun _ m => b.slice.mem m
theorem call_gives {y : Option (Sheet × PhaseCoord)} (K : Keep o y pub sec) {lk : Nat} (ha : a.toList = [k, lk]) (hk : k < 128 ∧ lk < 256)
    (hy : ∀ z, y = some z → k < z.1.S.length) (c d e : Vec) : r_call.Gives O [pub, sec, a, c, d, e]
      (Ran (y.elim [] fun y => (dial y.1 y.2 (y.1.at k) lk).2) (Keep o (y.map fun y => (y.1, (dial y.1 y.2 (y.1.at k) lk).1)))) := by
  have sa : a.size = 2 := size_of_toList ha
  have a0 : rd a 0 = k := rd_of_toList ha
  have a1 : rd a 1 = lk := rd_of_toList ha
  cases y with
  | none =>
    obtain ⟨sp, p0⟩ := K
    vc_start
    vc_step 2
    vc_split
    · omega
    · vc
      exact ⟨_, _, rfl, sp, p0⟩
  | some y =>
    obtain ⟨s, D⟩ := y
    have W : Whole o s D pub sec := K
    have hi : k < s.S.length := hy _ rfl
    have H := W.fix.hd
    have sp := W.fix.size
    have ss := W.partySlots.1
    have bs := W.partySlots.2.1
    have w := H.ok
    obtain ⟨n0, -, -, -, n4, n5, -⟩ := H.nums
    rw [← W.fix.rd (by decide)] at n0 n4 n5
    have gt : rd pub 512 = D.chalIx := (rd_slice_lt (n := 16) (j := 0) (by decide)).symm.trans W.st.nums.1
    vc_start
    vc_step 2
    vc_split
    · vc_step 1
      rw [Nat.and_two_pow_sub_one_eq_mod, n5, Nat.pow_mul, show 2 ^ 2 = 4 from rfl] at hlk
      vc_call dial_spec O H W.partySlots W.cb hi (lk := lk_0) hlk ⟨gt, gt ▸ W.st.chalIx.1⟩ rfl
      obtain ⟨a1, a2, a3⟩ := h_r_dial
      have g := W.partySlots.2.2 k hi
      have f1 := g.flags.nums.2.1
      rw [← partySlot_rd (by omega)] at f1
      have fin : ∀ z : Vec, z.size = sec.size → Bnd z 256 → rd z (262144 * k + 1) = 0 →
          rd z (262144 * k + 3) = (if (D.partySlot (s.at k)).out = 4 then lk else (D.partySlot (s.at k)).lk) →
          (∀ n, n ≠ 262144 * k + 1 → n ≠ 262144 * k + 3 → rd z n = rd sec n) → Whole o s (dial s D (s.at k) lk_0).1 pub z := fun z z1 z2 z3 z4 z5 => by
        have r : ∀ t, t ≠ 1 → t ≠ 3 → rd (partySlotOf z k) t = rd (partySlotOf sec k) t := fun t t1 t3 => by
          unfold partySlotOf; rw [rd_slice, rd_slice, z5 _ (by omega) (by omega)]
        have d := g.data.low H g.ok.keys.1 (b := partySlotOf z k) (by unfold partySlotOf; rw [size_slice_eq, size_slice_eq, z1]) fun t ht => r t (by omega) (by omega)
        obtain ⟨⟨m0, -, m2, -, m4, m11⟩, ⟨m5, m6, m7, m8⟩, ⟨m9, m10, m12⟩, me⟩ := g.flags
        rw [partySlot_rd (by decide)] at z3 z4
        rw [← r _ (by decide) (by decide)] at m0 m2 m4 m11 m5 m6 m7 m8 m9 m10 m12
        have q := g.ok
        refine ⟨W.fix, ⟨W.st.1, W.st.2, W.st.3, W.st.4, W.st.5⟩, W.pc, W.ks, W.sig, W.cb, W.partySlots.put H hi ⟨z1, fun n hn => z5 n (by omega) (by omega)⟩
          ⟨z2.slice, ⟨⟨m0, z3, m2, hlk ▸ z4, m4, m11⟩, ⟨m5, m6, m7, m8⟩, ⟨m9, m10, m12⟩, fun t ht => (r _ (by omega) (by omega)).trans (me t ht)⟩,
            ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8, d.9, d.10, d.11, d.12⟩,
            ⟨?_, fun c => q.chk (.inl (c.resolve_right nofun)), q.four, q.own, q.m1, q.sum, q.keys, q.ent, q.z⟩⟩⟩
        have := q.lk
        dsimp only
        split <;> omega
      vc_split
      · vc
        refine ⟨_, _, by rw [a3]; rfl, fin _ (by simp only [size_wr]) ((bs.wr (by omega)).wr (by decide)) (rd_wr_same (by rw [size_wr]; omega)) ?_
          fun n n1 n3 => by rw [rd_wr_ne n1, rd_wr_ne n3]⟩
        rw [rd_wr_ne (by omega), rd_wr_same (by omega), if_pos (by omega)]
      · vc
        refine ⟨_, _, by rw [a3]; rfl, fin _ size_wr (bs.wr (by decide)) (rd_wr_same (by omega)) ?_ fun n n1 _ => rd_wr_ne n1⟩
        rw [rd_wr_ne (by omega), if_neg (by omega), partySlot_rd (by decide)]
        exact g.flags.nums.2.2.2.1
    · omega
end Threshold.RPf
