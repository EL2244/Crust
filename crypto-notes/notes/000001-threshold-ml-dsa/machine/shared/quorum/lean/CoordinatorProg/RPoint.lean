import CoordinatorProg.RBase
/-! Points of key polynomials. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
theorem rp_and {p : Prop} {_ : Decidable p} (hk : k ≤ 1) : k &&& bit p = bit (k = 1 ∧ p) := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> by_cases hp : p <;> simp [bit, hp]
theorem rp_len {P : Place → Prop} {_ : DecidablePred P} (X : List Place) (v : Place) :
    ((X ++ [v]).filter (P ·)).length = (X.filter (P ·)).length + bit (P v) := by
  rw [List.filter_append, List.length_append]
  by_cases g : P v
  · rw [List.filter_cons_of_pos (by simpa using g), bit_pos g]; rfl
  · rw [List.filter_cons_of_neg (by simpa using g), bit_neg g]; rfl
theorem rp_tab {α : Type} (f : Nat → α) (z : α) {t n : Nat} (h : t < n) : (tab n f).getD t z = f t := by simp [tab, List.getD_eq_getElem?_getD, h]
variable (H : Hd o s hd) (S : PartySlots s D sec) (hl : l < s.S.length) (hj : j < 3)
include H S
/-- Ten values of part j of position u. -/
theorem rp_ld (hu : u < s.S.length) (hj : j < 3) (c y : Nat) (hc : c + 10 ≤ s.part) (e : y = 262144 * u + 4096 + 30720 * j + 8 * c) (z : Vec) (hz : z.size = 10) :
    j_ld.Does O [] [z, slice sec y 80] fun _ out => IsV (out 0) 10 fun t => (((D.partySlot (s.at u)).ent (2 + j)).getD []).getD (c + t) 0 := by
  have z1 := H.sizes.2.1
  have g := S.2.2 u hu
  have w := g.data.ent (2 + j) (by omega)
  rw [entAt, cap, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left] at w
  have w2 := (w.sub (k := c) (m := 10) hc).slice (u := 4096 + 30720 * j + 8 * c) (l := 80) (Nat.le_refl _) (Nat.le_refl _) (by rw [g.data.size]; omega)
  rw [Nat.sub_self, ← partySlot_slice (by omega), show 262144 * u + (4096 + 30720 * j + 8 * c) = y by omega] at w2
  exact ld_spec O Md.P hz w2 S.2.1.slice (by decide)
include hl hj
theorem points_spec (hm : m.size = 128 ∧ Bnd m 256) (hk : k ≤ 1) : r_points.Does O [l, j, k] [m, sec, hd] fun r out =>
    let L := fun u => u = s.at l ∨ (D.partySlot (s.at l)).pass j u = true ∨ k = 1 ∧ gives D (s.at l) j u
    Bnd (out 0) 256 ∧ Mk s (out 0) 0 L ∧ r = (s.S.filter (L ·)).length := by
  have sh := H.size
  have bh := H.bnd
  have e4 := H.nums.2.2.2.2.1
  have w := H.ok.2.2.1
  have ss := S.1
  have bs := S.2.1
  obtain ⟨sm, bm⟩ := hm
  have ps := (S.2.2 l hl).data.pass j hj
  dsimp only
  generalize hL : (fun u => u = s.at l ∨ (D.partySlot (s.at l)).pass j u = true ∨ k = 1 ∧ gives D (s.at l) j u) = L
  vc_start
  vc
  vc_for Bnd m 256 ∧ (∀ t, t < u → rd m t = bit (L (s.at t))) ∧ c = ((s.S.take u).filter (L ·)).length ∧ c ≤ u
  · exact ⟨bm, nofun, rfl, Nat.le_refl _⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have hu : u < s.S.length := by omega
    vc_call gives_spec O H S hl hj hu
    vc_cut b = bit (L (s.at u))
    · vc
      rw [hb, h_r_gives, rp_and hk, Nat.add_assoc, Nat.add_assoc, partySlot_rd (by omega),
        ← Nat.add_assoc, ps u hu, mk_or, mk_or, ← hL]
      exact bit_same (or_assoc.trans (or_congr_left (H.inj hu hl).symm))
    have b1 : b ≤ 1 := hcut ▸ bit_le
    vc
    refine ⟨i1.wr (by omega), forall_lt_succ'.2 ⟨fun t ht => ?_, ?_⟩, ?_, by omega⟩
    · rw [rd_wr_ne (by omega), i2 t ht]
    · rw [rd_wr_same (by omega), hcut]
    · rw [H.take hu, rp_len, hc, i3, hcut]
  · vc
    rw [e4, List.take_length] at inv
    refine ⟨inv.1, fun t ht => by rw [Nat.zero_add, inv.2.1 t ht], inv.2.2.1.trans (congrArg _ (List.filter_congr fun y _ => ?_))⟩
    subst hL
    exact decide_eq_decide.2 Iff.rfl
theorem point_spec (L : Lists s D cb) (hx : x.size = 10) (hu : u < s.S.length) :
    r_point.Does O [l, j, u] [x, sec, cb, hd] fun _ out => IsV (out 0) 10 ((point s D (s.at l) j (s.at u)).getD · 0) := by
  have sh := H.size
  have bh := H.bnd
  have e4 := H.nums.2.2.2.2.1
  have e2 := H.nums.2.2.1
  obtain ⟨f1, f2, w, -⟩ := H.ok
  have ss := S.1
  have bs := S.2.1
  have sc := L.1
  have bc := L.2.1
  have pt : s.part = 11 + 30 * (s.S.length - 1 - s.f) := rfl
  vc_start
  vc_step 3
  vc_split
  · vc_call fun y e => rp_ld O H S hl hj (1 + 10 * g) y (by omega) e
    vc
    refine h_j_ld.congr fun t ht => ?_
    rw [point, rp_tab _ _ ht, if_pos (by rw [hc]), hg, e4]
  · vc_call slot_spec O H hu hl hc
    obtain ⟨v1, v2⟩ := h_r_slot
    vc_call slot_spec O H hl hu (Ne.symm hc)
    obtain ⟨v3, v4⟩ := h_r_slot
    vc_call fun y e => rp_ld O H S hu hj (1 + 10 * r_slot_r) y (by omega) e
    have y0 := h_j_ld
    have hv := L.head H hj (u := u + 1) hu
    rw [ptAt, if_neg (by omega), Nat.add_sub_cancel] at hv
    generalize hπ : (((D.partySlot (s.at l)).ent (2 + j)).getD []).getD = π
    generalize hb : (val D (2 + j) (ptP (s.at u))).headD 0 = β at hv
    have lt : β.val < 16291530649 := val_lt β
    vc_cut IsV y 10 fun t => (((D.partySlot (s.at u)).ent (2 + j)).getD []).getD (1 + 10 * r_slot_r + t) 0 +
      (if f ≤ v then π (11 + 10 * g + 10 * (v - f) + t) 0 else 0) * β
    · vc_split
      · vc_call fun y e => rp_ld O H S hl hj (11 + 10 * g + 10 * (v - f)) y (by omega) e
        vc_step 1
        vc_call j_up.spec O (p := Fields.P) load64_r Md.P (by rw [h_load64.1, hv]; exact lt)
        vc_call axpy_spec O Md.P (x := β) y0 h_j_ld (eq_val h_j_up.1 (by rw [h_j_up.2, h_load64.1, hv, nat_val]))
        vc
        refine h_j_axpy.congr fun t ht => ?_
        rw [if_pos hc, hπ]
        all_goals grind
      · vc
        refine y0.congr fun t ht => ?_
        rw [if_neg hc]; grind
    have fin : ∀ t, t < 10 → (point s D (s.at l) j (s.at u)).getD t 0 = (((D.partySlot (s.at u)).ent (2 + j)).getD []).getD (1 + 10 * r_slot_r + t) 0 +
        (if f ≤ v then π (11 + 10 * g + 10 * (v - f) + t) 0 else 0) * β +
        if 2 * f ≤ v then π (11 + 10 * g + 10 * (g - f) + 10 * (v - 2 * f) + t) 0 else 0 := fun t ht => by
      rw [point, rp_tab _ _ ht, if_neg (fun z => hc ((H.inj hu hl).1 z)), Out.term, rp_tab _ _ ht, hπ, hb, ← v1, ← v3, hg, hf, e2, e4]
    vc_split
    · vc_call fun y e => rp_ld O H S hl hj (11 + 10 * g + 10 * (g - f) + 10 * (v - 2 * f)) y (by omega) e
      vc_call vadd_spec O Md.P hcut h_j_ld
      vc
      refine h_j_vadd.congr fun t ht => ?_
      rw [fin t ht, if_pos hc, hπ]
    · vc
      refine hcut.congr fun t ht => ?_
      rw [fin t ht, if_neg hc]; grind
theorem cand_spec (L : Lists s D cb) (hx : x.size = 10) {X : List Place} {P : Place → Prop} {lim need : Nat} (hm : m.size = 128) (M : Mk s m 0 P)
    (e : X = (s.S.filter (P ·)).take lim) : r_cand.Does O [l, j, lim, need] [x, sec, cb, hd, m] fun r out =>
      match decode ptP (2 * s.f) need 10 X (point s D (s.at l) j) with
      | none => r = 0
      | some c => r = 1 ∧ IsV (out 0) 10 ((c 0).getD · 0) := by
  have sh := H.size
  have bh := H.bnd
  have e4 := H.nums.2.2.2.2.1
  have e2 := H.nums.2.2.1
  obtain ⟨f1, f2, w, -⟩ := H.ok
  have sc := L.1
  vc_start
  vc
  vc_for c ≤ u ∧ ∀ G, G = ((s.S.take u).filter (P ·)).take lim → c = G.length ∧ ∀ v, v < c → rd x v = (ptP G[v]!).val ∧
    ∀ t, t < 10 → rd a (10 * v + t) = ((point s D (s.at l) j G[v]!).getD t 0).val
  · exact ⟨Nat.le_refl _, fun G h => ⟨by simp [h], nofun⟩⟩
  · obtain ⟨i1, i6⟩ := inv
    obtain ⟨i6, i7⟩ := i6 _ rfl
    have hu : u < s.S.length := by omega
    have mu := M u hu
    rw [Nat.zero_add] at mu
    have pu := (H.pt hu).1
    have := bh (384 + u)
    vc_split
    · vc_call fun z h => point_spec O H S hl hj (x := z) L h hu
      vc
      have g : P (s.at u) := bit_eq_one.1 (mu ▸ hc_0.1)
      have lt := hc_0.2
      refine ⟨by omega, fun G h => ?_⟩
      rw [List.length_take] at i6
      rw [List.take_of_length_le (by omega)] at i7
      rw [H.take hu, List.filter_append, List.filter_cons_of_pos (by simpa using g), List.filter_nil,
        List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega)] at h
      generalize (s.S.take u).filter _ = F at h i6 i7
      subst h
      refine ⟨by rw [List.length_append, List.length_singleton]; omega, fun v hv => ?_⟩
      by_cases q : v = c_0
      · have z : (F ++ [s.at u])[v]! = s.at u := by rw [q, show c_0 = F.length by omega]; simp
        rw [z, q, rd_wr_same (by omega), pu]
        exact ⟨rfl, fun t ht => by rw [rd_splice_add (by omega) (by omega), h_r_point.get ht]⟩
      · rw [sift_snoc _ (by omega), rd_wr_ne q]
        exact ⟨(i7 v (by omega)).1, fun t ht => by rw [rd_splice_out (by omega), (i7 v (by omega)).2 t ht]⟩
    · vc
      refine ⟨by omega, fun G h => ?_⟩
      rw [H.take hu, List.filter_append] at h
      by_cases g : P (s.at u)
      · have : ¬ c < lim := fun z => hc ⟨mu.trans (bit_pos g), z⟩
        rw [List.take_append_of_le_length (by rw [List.length_take] at i6; omega)] at h
        exact h ▸ ⟨i6, i7⟩
      · rw [List.filter_cons_of_neg (by simpa using g), List.filter_nil, List.append_nil] at h
        exact h ▸ ⟨i6, i7⟩
  · obtain ⟨i1, i6⟩ := inv
    rw [e4, List.take_length] at i6
    obtain ⟨i6, i7⟩ := i6 _ e
    have sub : X.Sublist s.S := e ▸ (List.take_sublist ..).trans List.filter_sublist
    have gx : IsPts (slice x 0 c) ptP X := ⟨by rw [size_slice (by omega), i6], fun v hv => by
      rw [rd_slice_lt (by omega), Nat.zero_add, (i7 v (by omega)).1]⟩
    have ga : Grid (slice a 0 (c * 10)) X 10 (point s D (s.at l) j) := ⟨by rw [size_slice (by omega), i6], fun z hz => by
      have := (i7 (z / 10) (by omega)).2 _ (Nat.mod_lt z (by decide))
      rw [Nat.div_add_mod] at this
      rw [rd_slice_lt (by omega), Nat.zero_add, this]⟩
    have ed : d = 2 * s.f := by omega
    vc_call sift_spec O Md.P (d := d) (need := need) (H.nodup.2.1.subset (H.nodup.1.sublist sub) sub.subset)
      (fun v hv => by obtain ⟨u, hu, rfl⟩ := H.pos (sub.subset hv); exact (H.pt hu).2.2.1) (by omega) (fun _ _ => by simp [point, tab]) (by decide) (by omega) gx ga
    obtain ⟨-, -, -, r0, r1⟩ := h_r_sift
    rw [← ed]
    cases hd' : decode ptP d need 10 X (point s D (s.at l) j) with
    | none =>
      have z := r0.2 hd'
      vc_split
      · exact absurd z hc
      · vc
        exact bit_neg hc
    | some γ =>
      have z : r ≠ 0 := fun z => nomatch hd'.symm.trans (r0.1 z)
      have key := at_spec O Md.P (r1 γ hd').1 hx (by omega) (by decide) 0
      rw [Zp.val_zero] at key
      vc_split
      · vc_call key
        vc
        exact ⟨bit_pos hc, h_r_at⟩
      · exact absurd z hc
end Threshold.RPf
