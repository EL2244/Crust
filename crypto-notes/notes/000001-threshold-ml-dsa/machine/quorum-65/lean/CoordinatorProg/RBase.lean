import CoordinatorProg.RBaseA
/-! Frames, and small procedures. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

theorem entat_spec (hk : k < 5) : r_entat.Does O [k] [] fun r _ => r = entAt k := by
  vc_start; vc; vc_split
  · vc; rw [entAt, if_neg (by omega)]; omega
  · vc; rw [entAt, if_pos (by omega)]; omega
theorem nil_spec (ba : Bnd a 256) : r_nil.Does O [] [a] fun r _ => r = bit (a.toList = Out.zeros a.size) := by
  vc_start; vc
  vc_for d < 256 ∧ (d = 0 ↔ ∀ j, j < i → rd a j = 0)
  · exact ⟨by decide, fun _ j hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩
  · vc
    exact ⟨by omega, by rw [hd, or_eq_zero, forall_lt_succ', inv.2]⟩
  · vc
    refine bit_congr (inv.2.trans ⟨fun e => toList_of_rd (by simp [Out.zeros]) fun j hj => by simp [e j hj, Out.zeros, hj], fun e j hj => ?_⟩)
    rw [rd_of_toList e]; simp [Out.zeros, hj]
theorem PartySlots.congr {D' : PhaseCoord} (S : PartySlots s D sec) (e : ∀ u, u < s.S.length → D'.partySlot (s.at u) = D.partySlot (s.at u)) : PartySlots s D' sec := by
  exact ⟨S.1, S.2.1, fun u hu => e u hu ▸ S.2.2 u hu⟩
theorem partySlot_rd {t : Nat} (ht : t < 262144) : rd sec (262144 * u + t) = rd (partySlotOf sec u) t := by
  exact (rd_slice_lt ht).symm
theorem partySlot_slice {t n : Nat} (ht : t + n ≤ 262144) : slice sec (262144 * u + t) n = slice (partySlotOf sec u) t n := by
  exact (slice_slice ht).symm
theorem put_same (D : PhaseCoord) (v : Place) : D.put v (D.partySlot v) = D := by
  have e : upd D.partySlot v (D.partySlot v) = D.partySlot := funext fun y => by unfold upd; split <;> simp [*]
  rw [PhaseCoord.put, e]
theorem Pad.keep {y n : Nat} {t : Bytes} (p : Pad a y n t) (e : ∀ z, y ≤ z → z < y + n → rd b z = rd a z) : Pad b y n t := by
  exact fun z hz => (e _ (by omega) (by omega)).trans (p z hz)
theorem Pad.slab {y n c e : Nat} {t : Bytes} (p : Pad a y n t) (hc : c + e ≤ n) (hs : y + n ≤ a.size) : (slice a (y + c) e).toList = slab t c e := by
  rw [toList_slice_map (by omega), Out.slab, tab]
  exact List.map_congr_left fun z hz => by rw [Nat.add_assoc]; exact p _ (by have := List.mem_range.1 hz; omega)
theorem Mk.keep {y : Nat} {L : Place → Prop} (H : Hd o s hd) (p : Mk s a y L) (e : ∀ z, y ≤ z → z < y + 128 → rd b z = rd a z) : Mk s b y L := by
  exact fun z hz => (e _ (by omega) (by have := H.ok; omega)).trans (p z hz)
theorem Flags.keep (f : Flags h a) (e : ∀ z, z < 32 → rd b z = rd a z) : Flags h b := by
  refine ⟨?_, ?_, ?_, fun k hk => (e _ (by omega)).trans (f.ents k hk)⟩
  · simpa (disch := decide) only [e] using f.nums
  · simpa (disch := decide) only [e] using f.bits
  · simpa (disch := decide) only [e] using f.have'
/-- The last key. -/
theorem Sat.key {v : Place} (g : Sat s v h a) : Wd 8 (slice a (2112 + 80 * h.keys.length) 80) 0 10 (h.key.getD · 0) ∧ h.key.length = 10 := by
  have z := g.data.size
  have k3 := g.ok.keys.1
  have w := (g.data.keys _ (Nat.le_refl _)).slice (u := 2112 + 80 * h.keys.length) (l := 80) (Nat.le_refl _) (by omega) (by omega)
  rw [Nat.sub_self, rb_last] at w
  exact ⟨w.congr fun t ht => by rw [PartySlot.key, sf_get ht], length_tab ..⟩
/-- The data of y stand in b if each field is that of h on unchanged bytes, or is shown anew. P holds of the places that may have changed. -/
theorem Data.change {y : PartySlot} (H : Hd o s hd) (d : Data s h a) (k3 : h.keys.length ≤ 3) (P : Nat → Prop) (sz : b.size = a.size)
    (e : ∀ z, ¬ P z → rd b z = rd a z)
    (gave : (y.gave = h.gave ∧ ∀ z, P z → z < 128 ∨ 256 ≤ z) ∨ Mk s b 128 (y.gave · = true))
    (said : ∀ k, k < 6 → (y.said k = h.said k ∧ ∀ z, P z → z < 256 + 128 * k ∨ 384 + 128 * k ≤ z) ∨ Mk s b (256 + 128 * k) (y.said k · = true))
    (pass : ∀ j, j < 3 → (y.pass j = h.pass j ∧ ∀ z, P z → z < 1024 + 128 * j ∨ 1152 + 128 * j ≤ z) ∨ Mk s b (1024 + 128 * j) (y.pass j · = true))
    (sum : (y.sum = h.sum ∧ ∀ z, P z → z < 2048 ∨ 2112 ≤ z) ∨ Pad b 2048 64 (y.sum.getD []))
    (keys : (y.keys = h.keys ∧ ∀ z, P z → z < 2112 ∨ 2432 ≤ z) ∨ ∃ c, y.keys = h.keys ++ [c] ∧ (∀ z, P z → z < 2112 ∨ 2192 + 80 * h.keys.length ≤ z) ∧
      Wd 8 b (2192 + 80 * h.keys.length) 10 (c.getD · 0))
    (ent : ∀ k, k < 5 → (y.ent k = h.ent k ∧ ∀ z, P z → z < entAt k ∨ entAt (k + 1) ≤ z) ∨ Wd 8 b (entAt k) (cap s k) (((y.ent k).getD []).getD · 0))
    (tags : ∀ k, k < 2 → (y.tags k = h.tags k ∧ ∀ z, P z → z < 98304 + 4096 * k ∨ 102400 + 4096 * k ≤ z) ∨
      Pad b (98304 + 4096 * k) (32 * (s.S.length - 1)) (y.tags k))
    (tick : ∀ j, j < 3 → (y.tick j = h.tick j ∧ ∀ z, P z → z < 106496 + 4096 * j ∨ 110592 + 4096 * j ≤ z) ∨
      ∀ u, u < s.S.length → Pad b (106496 + 4096 * j + 32 * u) 32 (y.tick j (s.at u)))
    (m1 : (y.m1 = h.m1 ∧ ∀ z, P z → z < 118784 ∨ 131584 ≤ z) ∨ Pad b 118784 (96 * (s.S.length - 1) + 109) (y.m1.getD []))
    (z : (y.z = h.z ∧ ∀ z, P z → z < 131584 ∨ 141824 ≤ z) ∨ Wd 8 b 131584 1280 ((y.z.getD []).getD · 0))
    (m3 : (y.m3 = h.m3 ∧ ∀ z, P z → z < 145920) ∨ Pad b 145920 78764 y.m3) : Data s y b := by
  have a := H.ok
  have z0 := d.size
  obtain ⟨-, p1, -, p2, -⟩ := H.sizes
  have kp : ∀ {lo hi}, (∀ z, P z → z < lo ∨ hi ≤ z) → ∀ z, lo ≤ z → z < hi → rd b z = rd _ z := fun c z x y => e z fun p => by have := c z p; omega
  refine ⟨sz.trans z0, gave.elim (fun c => c.1 ▸ d.gave.keep H (kp c.2)) id, fun k hk => (said k hk).elim (fun c => c.1 ▸ (d.said k hk).keep H
      fun z x y => kp c.2 z x (by omega)) id, fun k hk => (pass k hk).elim (fun c => c.1 ▸ (d.pass k hk).keep H fun z x y => kp c.2 z x (by omega)) id,
    sum.elim (fun c => c.1 ▸ d.sum.keep (kp c.2)) id, ?_, fun k hk => (ent k hk).elim (fun c => c.1 ▸ (d.ent k hk).keep sz fun z x y => kp c.2 z x ?_) id,
    fun k hk => (tags k hk).elim (fun c => c.1 ▸ (d.tags k hk).keep fun z x y => kp c.2 z x (by omega)) id,
    fun k hk => (tick k hk).elim (fun c u hu => c.1 ▸ (d.tick k hk u hu).keep fun z x y => kp c.2 z (by omega) (by omega)) id,
    m1.elim (fun c => c.1 ▸ d.m1.keep fun z x y => kp c.2 z x (by omega)) id, z.elim (fun c => c.1 ▸ d.z.keep sz (kp c.2)) id,
    m3.elim (fun c => c.1 ▸ d.m3.keep fun z x _ => e z fun p => by have := c.2 z p; omega) id⟩
  · rcases keys with c | ⟨c, c1, c2, c3⟩
    · rw [c.1]; exact fun n hn => (d.keys n hn).keep sz fun z x y => kp c.2 z (by omega) (by omega)
    · rw [c1, List.length_append, List.length_singleton, ← List.cons_append]
      intro n hn
      by_cases q : n ≤ h.keys.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (Nat.lt_succ_of_le q), ← List.getD_eq_getElem?_getD]
        exact (d.keys n q).keep sz fun z x y => kp c2 z (by omega) (by omega)
      · rw [show n = ([] :: h.keys).length by rw [List.length_cons]; omega, List.getD_eq_getElem?_getD, List.getElem?_concat_length]
        rwa [List.length_cons, show 2112 + 80 * (h.keys.length + 1) = 2192 + 80 * h.keys.length by omega]
  · have := p2 k
    unfold entAt cap at *
    split at y <;> split <;> omega
/-- Only the first 32 bytes change. -/
theorem Data.low (H : Hd o s hd) (d : Data s h a) (k3 : h.keys.length ≤ 3) (sz : b.size = a.size) (e : ∀ z, 32 ≤ z → rd b z = rd a z) : Data s h b := by
  exact d.change H k3 (· < 32) sz (fun z c => e z (by omega)) (.inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩)
    (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩) (fun k _ => .inl ⟨rfl, fun z c => .inl (by unfold entAt; split <;> omega)⟩) (fun _ _ => .inl ⟨rfl, by omega⟩)
    (fun _ _ => .inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩)
theorem Sat.name {v : Place} (H : Hd o s hd) (g : Sat s v h a) : Sat s v h.name (wr a 5 1) := by
  have z := g.data.size
  have d := g.data.low H g.ok.keys.1 (b := wr a 5 1) size_wr fun _ c => rd_wr_ne (by omega)
  have f := g.flags
  refine ⟨g.bnd.wr (by decide), ⟨?_, ⟨rd_wr_same (by omega), ?_⟩, ?_, fun k hk => (rd_wr_ne (by omega)).trans (f.ents k hk)⟩, { d with }, { g.ok with }⟩
  · simpa (disch := decide) only [rd_wr_ne, PartySlot.name] using f.nums
  · simpa (disch := decide) only [rd_wr_ne, PartySlot.name] using f.bits.2
  · simpa (disch := decide) only [rd_wr_ne, PartySlot.name] using f.have'
/-- The values of list k at 0 (u = 0) and at position u - 1, as a slice. -/
theorem Lists.row (H : Hd o s hd) (L : Lists s D cb) (hk : k < 5) (hu : u ≤ s.S.length) :
    Wd 8 (slice cb (10320 * k + 8 * s.len k * u) (8 * s.len k)) 0 (s.len k) ((val D k (ptAt s u)).getD · 0) ∧
      10320 * k + 8 * s.len k * u + 8 * s.len k ≤ 10320 * k + 10320 := by
  have a := H.ok
  have z := L.1
  have p := H.sizes.2.2.2.1 k
  have m := Nat.mul_le_mul (show 8 * s.len k ≤ 80 by omega) (show u ≤ 128 by omega)
  have w := ((L.2.2 k hk).2 u hu).slice (l := 8 * s.len k) (Nat.le_refl _) (Nat.le_refl _) (by omega)
  rw [Nat.sub_self] at w
  exact ⟨w, by omega⟩
theorem Lists.head (H : Hd o s hd) (L : Lists s D cb) (hj : j < 3) (hu : u ≤ s.S.length) :
    Num.le (slice cb (10320 * (2 + j) + 8 * u) 8).toList 0 8 = ((val D (2 + j) (ptAt s u)).headD 0).val := by
  have w := (L.row H (k := 2 + j) (by omega) hu).1
  rw [show s.len (2 + j) = 1 by rw [Sheet.len, if_neg (by omega), if_neg (by omega)]] at w
  rw [show (val D (2 + j) (ptAt s u)).headD 0 = (val D (2 + j) (ptAt s u)).getD 0 0 by cases val D (2 + j) (ptAt s u) <;> rfl]
  exact w.2 0 (by decide)
theorem Fix.rd (F : Fix o s pub) {t : Nat} (ht : t < 512) : Lang.rd pub t = Lang.rd (slice pub 0 512) t := by
  rw [rd_slice_lt ht, Nat.zero_add]
section
variable (H : Hd o s hd)
include H
/-- Position u changes to y. -/
theorem PartySlots.put {sec' : Vec} {y : PartySlot} (S : PartySlots s D sec) (hu : u < s.S.length) (k : Keeps sec sec' (262144 * u) (262144 * u + 262144))
    (g : Sat s (s.at u) y (partySlotOf sec' u)) : PartySlots s (D.put (s.at u) y) sec' := by
  have a := H.ok
  refine ⟨k.1.trans S.1, fun n => ?_, fun v hv => ?_⟩
  · by_cases c : n < 262144 * u ∨ 262144 * u + 262144 ≤ n
    · rw [k.2 n c]; exact S.2.1 n
    · rw [show n = 262144 * u + (n - 262144 * u) by omega, partySlot_rd (by omega)]; exact g.bnd _
  · by_cases c : v = u
    · subst c; simpa only [PhaseCoord.put, upd, if_true] using g
    · have e : partySlotOf sec' v = partySlotOf sec v := slice_congr k.1 fun z hz => k.2 _ (by omega)
      simpa only [PhaseCoord.put, upd, H.inj hv hu, c, if_false, e] using S.2.2 v hv
theorem PartySlots.splice {y : PartySlot} (S : PartySlots s D sec) (hu : u < s.S.length) (g : Sat s (s.at u) y b) :
    PartySlots s (D.put (s.at u) y) (splice sec (262144 * u) b) := by
  have a := H.ok
  have z := g.data.size
  have y := S.1
  exact S.put H hu ⟨size_splice, fun _ c => rd_splice_out (by omega)⟩ (by rwa [partySlotOf, slice_splice_same z (by omega)])
theorem PartySlots.name (S : PartySlots s D sec) (hu : u < s.S.length) : PartySlots s (D.put (s.at u) (D.partySlot (s.at u)).name) (wr sec (262144 * u + 5) 1) := by
  refine S.put H hu ⟨size_wr, fun n c => rd_wr_ne (by omega)⟩ ?_
  rw [partySlotOf, slice_wr_in (by omega) (by omega), Nat.add_sub_cancel_left]
  exact (S.2.2 u hu).name H
theorem has_spec (S : PartySlots s D sec) (hk : k < 5) (hu : u < s.S.length) : r_has.Does O [k, u] [sec] fun r _ => r = bit (has D k (s.at u)) := by
  have a := H.ok
  have z := S.1
  have g := (S.2.2 u hu).flags
  have e1 := (partySlot_rd (t := 5) (by omega)).trans g.bits.1
  have e2 := (partySlot_rd (t := 16 + k) (by omega)).trans (g.ents k hk)
  vc_start; vc
  rw [Nat.add_assoc, e1, e2]
  exact bit_same (by rw [has]; cases (D.partySlot (s.at u)).named <;> cases ((D.partySlot (s.at u)).ent k).isSome <;> simp)
theorem gives_spec (S : PartySlots s D sec) (hl : l < s.S.length) (hj : j < 3) (hu : u < s.S.length) :
    r_gives.Does O [l, j, u] [sec] fun r _ => r = bit (gives D (s.at l) j (s.at u)) := by
  have a := H.ok
  have z := S.1
  have e := (partySlot_rd (t := 256 + 128 * (3 + j) + u) (by omega)).trans ((S.2.2 l hl).data.said (3 + j) (by omega) u hu)
  vc_start
  vc_call has_spec O H S (k := 2 + j) (by omega) hu
  vc
  rw [show 262144 * l + 640 + 128 * j + u = 262144 * l + (256 + 128 * (3 + j) + u) by omega, e, h_r_has]
  have q := H.inj hu hl
  by_cases c1 : u = l <;> by_cases c2 : has D (2 + j) (s.at u) <;> by_cases c3 : (D.partySlot (s.at l)).said (3 + j) (s.at u) = true <;>
    simp [bit, gives, q, c1, c2, c3]
end
end Threshold.RPf
