import MoulinProg.KRoundA
/-! The rounding message. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
open KR

theorem wholeV {p : Nat} [FermatPrime p] {v : Vec} {n m : Nat} {f : Nat → Zp p} (h : IsV v n f) (e : m = n) : IsV v m fun k => f (0 + k) := by
  subst e; simpa only [Nat.zero_add] using h
theorem KR.rounding {R : Par} {me : Place} {o : Ops} {rid : Y} {vw : View} {key : E2E.Vec} {a hd ks salt : Vec}
    (hO : Tied O o) (hb : R.kind = .batch) (ok : R.Ok) (hh : Params R me hd) (hk : Keys o R me rid vw.s key hd ks) (hi : me ∈ R.D)
    (hs : Octs 64 salt.toList) (hdi : Dithers o R me rid ks vw.blk (.salt salt.toList)) (ba : Bnd a 256) (sa : a.size < 2 ^ 40)
    {ox oy ot np t : Nat} {s : Val → FP} {uq : Nat → Fq} (hn : np = nPairs R) (hn' : np ≤ 64) (hx : W8 a ox (2048 * np) fun n => s (.inr n))
    (hy : W4 a oy (2048 * np) uq) (h1 : ox + 16384 * np ≤ ot ∧ oy + 8192 * np ≤ ot) (h2 : ot + 16384 * np ≤ t) (h3 : t + 6144 * np ≤ a.size) :
    j_rounding.Does O [ox, oy, ot, np, t] [a, hd, ks, salt] fun _ out => Only a (out 0) [(ot, ot + 16384 * np), (t, t + 6144 * np)] ∧
      Has (out 0) t (encQ (tab (2048 * np) fun n => R.rounded vw me s n - R.wt ptQ me * uq n + padAt vw.s.q .round R.D me n)) := by
  obtain ⟨eD, lD, l256, nd, ndD, oldD, subD⟩ := batch_facts hb ok
  have hf : rd hd 3 = R.f := hh.par.2.2.1
  have f63 := ok.f_le
  have shd := hh.size
  have bhd := hh.bnd
  have sks := hk.size
  have ssalt : salt.size = 64 := by have := hs.1; rwa [length_toList'] at this
  have pads := hk.pads (G := R.D) (l := .round) (fun j hj ne => by
    rw [partners, if_pos (.inl hi)]; exact List.mem_filter.2 ⟨subD j hj, by simpa using ne⟩) (by simp [padLabels])
  have wP := wt_spec O Md.P hh lD l256 nd (eD ▸ distinct_pt Md.P ndD (.inl oldD))
  have wQ := wt_spec O Md.q hh lD l256 nd (eD ▸ distinct_pt Md.q ndD (.inl oldD))
  have pP : ∀ (x : Vec) (f : Nat → FP) (b : Nat), IsV x 512 f → b < 8192 → j_pad.Does O [36, 2 * R.f + 1, 16291530649, b] [x, hd, ks]
      fun _ out => IsV (out 0) 512 fun t => f t + padAt vw.s.p .round R.D me (512 * b + t) := fun x f b c1 c2 => by
    have := pad_spec O hO Md.P hh hk.rid_at sks hk.bnd lD (by omega) (eD ▸ pads.1) c1 c2
    rw [eD] at this; exact this
  have pQ : ∀ (x : Vec) (f : Nat → Fq) (b : Nat), IsV x 512 f → b < 8192 → j_pad.Does O [36, 2 * R.f + 1, 8380417, b] [x, hd, ks]
      fun _ out => IsV (out 0) 512 fun t => f t + padAt vw.s.q .round R.D me (512 * b + t) := fun x f b c1 c2 => by
    have := pad_spec O hO Md.q hh hk.rid_at sks hk.bnd lD (by omega) (eD ▸ pads.2) c1 c2
    rw [eD] at this; exact this
  rw [eD] at wP wQ
  rw [← hf] at wP wQ pP pQ
  vc_start
  vc_step 2
  rw [← hg] at wP wQ pP pQ
  vc_call wP
  vc_call wQ
  vc_for Only a₀ a [(ot, ot + 16384 * np)] ∧ Wd 8 a ot (min (512 * b) (2048 * np)) (R.addShare vw me s) ∧ Bnd v Fields.P
  · exact ⟨Only.refl ba _, ⟨by simp; omega, fun k hk => by simp at hk⟩, Bnd.zeros (by decide)⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    vc_split
    · vc_step 1
      have em : m = min 512 (2048 * np - 512 * b) := by rw [hm]; split <;> omega
      have m0 : 512 * b + m ≤ 2048 * np := by omega
      have x1 := chunk (x := ox + 4096 * b) (i1.w (w8_iff.1 hx) (by simp; omega)) m0 (by omega)
      vc_call (fun (z : Vec) (hz : z.size = m) => ld_spec O Md.P hz x1 i1.2.1.slice (by omega))
      have q1 := front sz_v i3 h_j_ld (by omega)
      vc_call vscale_spec O Md.P q1 h_j_wt_0
      vc_call pP _ _ b h_j_vscale (by omega)
      vc_call (fun (z : Vec) (hz : z.size = 8 * m) => st_spec O Md.P (wholeV (m := m) h_j_pad (by omega)) hz (by omega))
      vc
      refine ⟨only_grow i1 h_j_st.2.1 ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩, ?_, h_j_pad.bnd⟩
      rw [show min (512 * (b + 1)) (2048 * np) = 512 * b + m by omega]
      rw [show min (512 * b) (2048 * np) = 512 * b by omega] at i2
      refine grow i2 h_j_st.2.2 h_j_st.1 (fun k hk => ?_) (by omega) (by omega)
      simp only [Nat.zero_add, if_pos hk]; rfl
    · vc
      exact ⟨i1, by rw [show min (512 * (b + 1)) (2048 * np) = min (512 * b) (2048 * np) by omega]; exact i2, i3⟩
  obtain ⟨i1, i2, -⟩ := inv
  rw [show min (512 * 256) (2048 * np) = 2048 * np by omega] at i2
  generalize hA : a_0 = a1 at *
  vc_for Only a1 a [(ot, ot + 16384 * np)] ∧ Wd 8 a ot (2048 * min c np) (R.rounded vw me s) ∧
    Wd 8 a (ot + 8 * (2048 * min c np)) (2048 * np - 2048 * min c np) fun k => R.addShare vw me s (2048 * min c np + k)
  · exact ⟨i1, ⟨by have := i2.1; simp; omega, fun k hk => by simp at hk⟩, by simpa using i2⟩
  · vc_split
    · rw [show min c np = c by omega] at inv
      vc_for Only a1 a [(ot, ot + 16384 * np)] ∧ Wd 8 a ot (2048 * c + 256 * i) (R.rounded vw me s) ∧
        Wd 8 a (ot + 8 * (2048 * c + 256 * i)) (2048 * np - (2048 * c + 256 * i)) fun k => R.addShare vw me s (2048 * c + 256 * i + k)
      · exact inv
      · obtain ⟨j1, j2, j3⟩ := inv
        have m0 : 2048 * c + 2048 ≤ 2048 * np := by omega
        have sd : (slice ks (34080 + 64 * c) 64).toList = seedAt ks c := toList_slice
        vc_call (fun (z : Vec) (hz : z.size = 256) => dither_spec O hO hz (seed := slice ks (34080 + 64 * c) 64) (c := c) (k := i) (blk := vw.blk c) hh
          ⟨ok.f_pos, f63⟩ hk.rid_at ⟨by rw [length_toList', size_slice (by omega)], fun x hx => hk.bnd.slice.mem hx⟩ hs (by omega) hi_i
          (by rw [sd]; exact hdi _ rfl hb hi c (by omega)))
        have x1 := chunk (x := ot + 16384 * c + 2048 * i) (c := 0) (m := 256) j3 (by omega) (by omega)
        vc_call (fun (z : Vec) (hz : z.size = 256) => ld_spec O Md.P hz x1 j1.2.1.slice (by omega))
        vc_call round_spec O (lam := if i < 4 then 108 else 54) h_j_ld h_j_dither (by split <;> decide)
        vc_call (fun (z : Vec) (hz : z.size = 8 * 256) => st_spec O Md.q h_j_round hz (by decide))
        vc
        have e1 : 2048 * c + 256 * (i + 1) = 2048 * c + 256 * i + 256 := by omega
        refine ⟨only_grow j1 h_j_st.2.1 ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩, ?_, ?_⟩
        · rw [e1]
          refine grow j2 h_j_st.2.2 h_j_st.1 (fun k hk => ?_) (by omega) (by omega)
          rw [Par.rounded, Par.dither, Nat.zero_add, show (2048 * c + 256 * i + k) % 2048 = 256 * i + k by omega,
            show (2048 * c + 256 * i + k) / 2048 = c by omega, roundL, lamL]
          by_cases c5 : i < 4
          · rw [if_pos c5, if_pos (show 256 * i + k < 1024 by omega)]; rfl
          · rw [if_neg c5, if_neg (show ¬ 256 * i + k < 1024 by omega)]; rfl
        · have := (j3.sub (k := 256) (m := 2048 * np - (2048 * c + 256 * (i + 1))) (by omega)).keep (b := splice a (ot + 16384 * c + 2048 * i) a')
            size_splice fun n h _ => rd_splice_out (.inr (by omega))
          exact (moved this (by clear this j1 j2 j3; rw [e1, Nat.mul_add 8 (2048 * c + 256 * i) 256, Nat.add_assoc ot])).congr fun k _ => by rw [e1, Nat.add_assoc (2048 * c + 256 * i)]
      · vc
        rw [show min (c + 1) np = c + 1 by omega, show 2048 * (c + 1) = 2048 * c + 256 * 8 by omega]; exact inv
    · vc
      rw [show min (c + 1) np = min c np by omega]; exact inv
  obtain ⟨j1, j2, -⟩ := inv
  rw [show min 64 np = np by omega] at j2
  vc_step 1
  vc_for Only a1 a [(ot, ot + 16384 * np), (t, t + 6144 * np)] ∧ Wd 8 a ot (2048 * np) (R.rounded vw me s) ∧
    Has a t (encZ (tab (min (512 * b) (2048 * np)) fun n => R.rounded vw me s n - R.wt ptQ me * uq n + padAt vw.s.q .round R.D me n)) ∧
    Bnd v Fields.q ∧ Bnd u Fields.q
  · exact ⟨⟨j1.1, j1.2.1, fun n hn => j1.2.2 n fun r hr => hn r (by simp at hr; simp [hr])⟩, j2, by simp [Has, tab, encZ, encN, cut]; have := j1.1; omega,
      Bnd.zeros (by decide), Bnd.zeros (by decide)⟩
  · obtain ⟨k1, k2, k3, k4, k5⟩ := inv
    vc_split
    · vc_step 1
      have em : m_2 = min 512 (2048 * np - 512 * b) := by rw [hm_2]; split <;> omega
      have m0 : 512 * b + m_2 ≤ 2048 * np := by omega
      have x1 := chunk (x := ot + 4096 * b) k2 m0 (by omega)
      have x2 := chunk (x := oy + 2048 * b) (k1.w (w4_iff.1 hy) (by simp; omega)) m0 (by omega)
      vc_call (fun (z : Vec) (hz : z.size = m_2) => ld_spec O Md.q hz x1 k1.2.1.slice (by omega))
      vc_call (fun (z : Vec) (hz : z.size = m_2) => ld4_spec O Md.q hz x2 k1.2.1.slice (by omega))
      have q1 := front (sz_v.trans sz_v_1) k4 h_j_ld (by omega)
      have q2 := front sz_u k5 h_j_ld4 (by omega)
      vc_call vscale_spec O Md.q q2 h_j_wt
      vc_call vsub_spec O Md.q q1 h_j_vscale
      vc_call pQ _ _ b h_j_vsub (by omega)
      vc_call (fun (z : Vec) (hz : z.size = 3 * m_2) => pack_spec O Md.q (wholeV (m := m_2) h_j_pad (by omega)) (hz.trans (lenZ_Q m_2).symm) (by omega))
      vc
      have bb : Bnd a' 256 := Bnd.of_lt (by decide) fun n hn => encZ_bytes _ _ (by rw [← h_j_pack, rd_of_lt hn]; simp)
      refine ⟨only_grow k1 bb ⟨(t, t + 6144 * np), by simp, by dsimp only; omega, by dsimp only; omega⟩,
        k2.keep size_splice fun n _ h => rd_splice_out (.inl (by omega)), ?_, h_j_pad.bnd, h_j_vscale.bnd⟩
      rw [show min (512 * (b + 1)) (2048 * np) = 512 * b + m_2 by omega]
      rw [show min (512 * b) (2048 * np) = 512 * b by omega] at k3
      refine growHas k3 h_j_pack (by omega) (fun k hk => ?_) (by rw [lenZ_Q]; omega) (by omega)
      simp only [Nat.zero_add, if_pos hk]; rfl
    · vc
      exact ⟨k1, k2, by rw [show min (512 * (b + 1)) (2048 * np) = min (512 * b) (2048 * np) by omega]; exact k3, k4, k5⟩
  · vc
    rw [← encZ_Q, show 2048 * np = min (512 * 256) (2048 * np) by omega]
    exact ⟨inv.1, inv.2.2.1⟩
end Threshold.JPf
