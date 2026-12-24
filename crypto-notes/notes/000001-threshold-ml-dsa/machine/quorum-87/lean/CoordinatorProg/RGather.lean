import CoordinatorProg.RAsm
import CoordinatorProg.RListA
/-! The contents of the encrypted shares of the response. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

/-- The holders with a content. -/
noncomputable def zs (s : Sheet) (D : PhaseCoord) : List Place := s.S.filter fun i => ¬ (D.partySlot i).named ∧ (D.partySlot i).z.isSome
theorem gz_take {α : Type} (F : List α) (v : α) (k : Nat) : ((F.take k).length < k → (F ++ [v]).take k = F.take k ++ [v]) ∧
    (¬ (F.take k).length < k → (F ++ [v]).take k = F.take k) := by
  rw [List.length_take]
  exact ⟨fun c => by rw [List.take_of_length_le (l := F) (by omega), List.take_of_length_le (by simp; omega)],
    fun c => List.take_append_of_le_length (by omega)⟩
theorem gz_bool {v : Bool} {r : Nat} (e : r = v.toNat) : (r = 0 ↔ ¬ v = true) ∧ (r = 1 ↔ v = true) := by subst e; cases v <;> simp
theorem gz_flags (S : PartySlots s D sec) (hu : u < s.S.length) : (rd sec (262144 * u + 5) = 0 ↔ ¬ (D.partySlot (s.at u)).named) ∧
    (rd sec (262144 * u + 12) = 1 ↔ (D.partySlot (s.at u)).z.isSome) := by
  rw [partySlot_rd (by omega), partySlot_rd (by omega)]
  exact ⟨(gz_bool (S.2.2 u hu).flags.bits.1).1, (gz_bool (S.2.2 u hu).flags.have'.2.2).2⟩
theorem zrows_spec (H : Hd o s hd) (S : PartySlots s D sec) (ha : a.size = 229376) (hx : x.size = 128) : r_zrows.Does O [k] [a, x, sec, hd] fun r out =>
    r = ((zs s D).take k).length ∧ Grid (slice (out 0) 0 (r * 1792)) ((zs s D).take k) 1792 (fun i => (D.partySlot i).z.getD []) ∧
      IsPts (slice (out 1) 0 r) ptQ ((zs s D).take k) := by
  obtain ⟨-, -, -, -, p4, -⟩ := H.nums
  have ok := H.ok
  have ss := S.1
  have bs := S.2.1
  have sh := H.size
  have bh := H.bnd
  vc_start
  vc
  vc_for c ≤ u ∧ c = (((s.S.take u).filter fun i => ¬ (D.partySlot i).named ∧ (D.partySlot i).z.isSome).take k).length ∧
    Heap a x ptQ (((s.S.take u).filter fun i => ¬ (D.partySlot i).named ∧ (D.partySlot i).z.isSome).take k) 1792 fun i => (D.partySlot i).z.getD []
  · exact ⟨Nat.le_refl _, by simp, fun v hv => by simp at hv⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have hu : u < s.S.length := by omega
    have fl := gz_flags S hu
    rw [lw_filter H hu]
    vc_split
    · have g := (S.2.2 u hu).data
      have w1 := g.z.slice (u := 131584) (l := 14336) (by omega) (by omega) (by rw [g.size]; omega)
      rw [← partySlot_slice (by omega)] at w1
      vc_call fun (b : Vec) (h1 : b.size = 1792) => ld_spec O Md.q h1 w1 bs.slice (by omega)
      vc
      rw [if_pos (decide_eq_true ⟨fl.1.1 hc_0.1.1, fl.2.1 hc_0.1.2⟩), (gz_take _ _ k).1 (i2 ▸ hc_0.2)]
      exact ⟨by omega, by rw [List.length_append, ← i2]; exact hc, i3.snoc i2 h_j_ld (by omega) (by omega) (H.pt hu).2.1.symm⟩
    · vc
      split
      · next z =>
        have z := of_decide_eq_true z
        rw [(gz_take _ _ k).2 fun y => hc ⟨⟨fl.1.2 z.1, fl.2.2 z.2⟩, i2 ▸ y⟩]
        exact ⟨by omega, i2, i3⟩
      · rw [List.append_nil]; exact ⟨by omega, i2, i3⟩
  · vc
    obtain ⟨i1, i2, i3⟩ := inv
    rw [List.take_of_length_le (l := s.S) (by omega)] at i2 i3
    exact ⟨i2, i3.grid i2 (by omega) (by omega)⟩
theorem zname_spec (H : Hd o s hd) (S : PartySlots s D sec) {P : Place → Prop} (hx : ∀ i ∈ zs s D, (¬ P i ↔ ∃ t, t < x.size ∧ rd x t = (ptQ i).val)) :
    r_zname.Does O [] [sec, hd, x] fun _ out => PartySlots s (D.brand (zs s D) P) (out 0) := by
  obtain ⟨-, -, -, -, p4, -⟩ := H.nums
  have ok := H.ok
  have ss := S.1
  have sh := H.size
  have bh := H.bnd
  vc_start
  vc_for PartySlots s (D.brand (s.S.take u) fun i => (D.partySlot i).z.isSome ∧ ¬ ∃ t, t < x.size ∧ rd x t = (ptQ i).val) sec
  · exact lw_start S _
  · have hu : u < s.S.length := by omega
    have fl := (gz_flags inv hu).2
    rw [lw_partySlot H hu] at fl
    vc_step 1
    rw [← (H.pt hu).2.1] at h_r_in
    vc_split
    · vc
      exact lw_yes H hu inv ⟨fl.1 hc.1, bit_eq_zero.1 (h_r_in ▸ hc.2)⟩
    · vc
      exact lw_no H hu inv fun z => hc ⟨fl.2 z.1, h_r_in.trans (bit_neg z.2)⟩
  · vc
    rw [List.take_of_length_le (by omega)] at inv
    refine inv.congr fun u hu => ?_
    by_cases c : (D.partySlot (s.at u)).named = true
    · have e : (D.partySlot (s.at u)).name = D.partySlot (s.at u) := by rw [PartySlot.name, ← c]
      simp only [PhaseCoord.brand, e, ite_self]
    · refine lw_brand ⟨fun z => ⟨(H.mem hu).1, (of_decide_eq_true (List.mem_filter.1 z.1).2).2, fun y => (hx _ z.1).2 y z.2⟩, fun z => ?_⟩
      have m : s.at u ∈ zs s D := List.mem_filter.2 ⟨z.1, decide_eq_true ⟨c, z.2.1⟩⟩
      exact ⟨m, Classical.byContradiction fun y => z.2.2 ((hx _ m).1 y)⟩
theorem St.ends (G : St s D st) {σ : Bytes} {d r : Bool} {g : Place → PartySlot} (sz : b.size = 16) (bb : Bnd b 256) (e1 : rd b 1 = d.toNat) (e3 : rd b 3 = r.toNat)
    (e5 : rd b 5 = bit (σ ≠ [])) (e : ∀ t, t ≠ 1 → t ≠ 3 → t ≠ 5 → rd b t = rd st t) :
    St s { D with partySlot := g, sig := σ, done := d, refused := r } b := by
  obtain ⟨a0, -, a2, -, a4, -, a6⟩ := G.nums
  refine ⟨sz, bb, ⟨?_, e1, ?_, e3, ?_, e5, ?_⟩, G.chalIx, fun k hk => ?_, G.known.2⟩
  · rw [e _ (by omega) (by omega) (by omega)]; exact a0
  · rw [e _ (by omega) (by omega) (by omega)]; exact a2
  · rw [e _ (by omega) (by omega) (by omega)]; exact a4
  · rw [e _ (by omega) (by omega) (by omega), e _ (by omega) (by omega) (by omega)]; exact a6
  · rw [e _ (by omega) (by omega) (by omega)]; exact G.known.1 k hk
theorem gz_at {d : Nat} {g : Fq → List Fq} (h : Found ptQ d 1792 g a x) (hd : d < 128) (hb : b.size = 1792) :
    r_at.Does O [d, 0, 8380417] [b, a, x] fun _ out => IsV (out 0) 1792 ((g 0).getD · 0) := by
  have := at_spec O Md.q h hb hd (by omega) (0 : Fq)
  rwa [show Zp.val (0 : Fq) = 0 from Zp.val_zero] at this
attribute [local irreducible] asm in
theorem gather_spec (T : Tied O o) (F : Fix o s pub) (S : PartySlots s D sec) (Z : Sg D sig) (G : St s D st) (L : Lists s D cb) (P : Picks D pc)
    (K : Offs o s D ks) (c0 : (D.C 0).isSome) (go : ¬ (6 ≤ D.chalIx ∨ D.done ∨ D.void)) : r_gather.Does O [] [sec, sig, st, pub, cb, pc, ks] fun _ out =>
      PartySlots s (gather o s D) (out 0) ∧ Sg (gather o s D) (out 1) ∧ St s (gather o s D) (out 2) := by
  have H := F.hd
  have p2 : rd pub 2 = s.f := (F.rd (by omega)).trans H.nums.2.2.1
  have ok := H.ok
  have ss := S.1
  have sp := F.size
  have sz := Z.1
  have sg := G.size
  have bg := G.bnd
  have sc := L.1
  have s1 := P.1
  have s2 := K.1
  have hg : rd st 0 = D.chalIx ∧ rd st 0 < 2 * s.n := ⟨G.nums.1, G.nums.1 ▸ G.chalIx.2 (by omega)⟩
  have lz : (zs s D).length ≤ 128 := Nat.le_trans (List.length_filter_le ..) ok.2.2.1
  have dz : Distinct ptQ (zs s D) := H.nodup.2.2.filter _
  have mem : ∀ i ∈ zs s D, ptQ i ≠ 0 ∧ ((D.partySlot i).z.getD []).length = 1792 := fun i hi => by
    obtain ⟨u, hu, rfl⟩ := H.pos (List.mem_filter.1 hi).1
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true (List.mem_filter.1 hi).2).2
    exact ⟨(H.pt hu).2.2.2, by rw [he]; exact (S.2.2 u hu).ok.z e he⟩
  unfold gather
  dsimp only
  rw [if_neg go, ← zs]
  vc_start
  vc_step 1
  vc_call zrows_spec O H S (k := 128) size_zeros size_zeros
  rw [List.take_of_length_le lz] at h_r_zrows
  obtain ⟨z1, z2, z3⟩ := h_r_zrows
  vc_call sift_spec O Md.q (d := f) (need := 2 * f + 1) dz (fun i hi => (mem i hi).1) lz (fun i hi => (mem i hi).2) (by omega) (by omega) z3 z2
  obtain ⟨-, -, r2, r0, r1⟩ := h_r_sift
  rw [← p2, ← hf]
  cases hd : decode ptQ f (2 * f + 1) 1792 (zs s D) fun i => (D.partySlot i).z.getD [] with
  | some g =>
    have rn : r ≠ 0 := fun z => by rw [r0.1 z] at hd; cases hd
    vc_split
    · vc_call fun (y : Vec) (e : y = slice x' 0 r) => zname_spec O H S (P := fun i => (D.partySlot i).z.getD [] ≠ g (ptQ i)) (x := y) fun i hi => by
        rw [Classical.not_not, (r1 g hd).2 i hi, e, size_slice (by omega)]
        exact exists_congr fun t => and_congr_right fun ht => by rw [rd_slice_lt ht, Nat.zero_add]
      vc_call gz_at O (r1 g hd).1 (by omega) size_zeros
      vc_call asm_spec O T F L c0 P K sz h_r_at hg
      have := bit_le (p := asm o s D (g 0) ≠ [])
      vc
      refine ⟨h_r_zname.congr fun _ _ => rfl, ⟨sz_sig, h_r_asm.2⟩, G.ends (by simp [sg]) ((bg.wr (by omega)).wr (by omega)) ?_ ?_ ?_ fun t a _ c => ?_⟩
      · exact rd_wr_same (by simp [sg])
      · rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact G.nums.2.2.2.1
      · rw [rd_wr_ne (by omega), rd_wr_same (by omega)]; omega
      · rw [rd_wr_ne a, rd_wr_ne c]
    · exact absurd rn hc
  | none =>
    have := r0.2 hd
    vc_split
    · omega
    · vc_call fun (a x : Vec) h1 h2 => zrows_spec O H S (k := f + 1) (a := a) (x := x) h1 h2
      obtain ⟨y1, y2, y3⟩ := h_r_zrows
      have tk := List.length_take_le' (f + 1) (zs s D)
      clear r0 r1 r2 z2 z3
      vc_call sift_spec O Md.q (d := f) (need := 0) (dz.take _) (fun i hi => (mem i (List.mem_of_mem_take hi)).1) (by omega)
        (fun i hi => (mem i (List.mem_of_mem_take hi)).2) (by omega) (by omega) y3 y2
      obtain ⟨-, -, r2, r0, r1⟩ := h_r_sift
      cases he : decode ptQ f 0 1792 ((zs s D).take (f + 1)) fun i => (D.partySlot i).z.getD [] with
      | none =>
        have := r0.2 he
        vc_split
        · omega
        · vc
          exact ⟨S, Z, G⟩
      | some g =>
        have rn : r ≠ 0 := fun z => by rw [r0.1 z] at he; cases he
        vc_split
        · vc_call gz_at O (r1 g he).1 (by omega) size_zeros
          vc_call asm_spec O T F L c0 P K sz h_r_at hg
          have := bit_le (p := asm o s D (g 0) ≠ [])
          have e : bit (asm o s D (g 0) ≠ []) = (decide (asm o s D (g 0) ≠ [])).toNat := by unfold bit; split <;> simp [*]
          vc
          refine ⟨S.congr fun _ _ => rfl, ⟨sz_sig, h_r_asm.2⟩, G.ends (g := D.partySlot) (by simp [sg])
            (((bg.wr (by omega)).wr (by omega)).wr (by omega)) ?_ ?_ ?_ fun t a b c => ?_⟩
          · rw [rd_wr_ne (by omega), rd_wr_same (by simp [sg])]; omega
          · exact rd_wr_same (by simp [sg])
          · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_same (by omega)]; omega
          · rw [rd_wr_ne b, rd_wr_ne a, rd_wr_ne c]
        · exact absurd rn hc
end Threshold.RPf
