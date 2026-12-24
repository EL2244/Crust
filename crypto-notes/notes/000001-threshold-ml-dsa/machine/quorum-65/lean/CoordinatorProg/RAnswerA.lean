import CoordinatorProg.RBase
/-! One field of a position changes. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable {o : Ops} {s : Sheet} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
variable {v : Place}

theorem ta_at (k : Nat) : 2560 ≤ entAt k ∧ entAt k < entAt (k + 1) ∧ (k < 5 → entAt (k + 1) ≤ 96256) ∧ ∀ j, j < k → entAt (j + 1) ≤ entAt k := by
  unfold entAt
  refine ⟨by split <;> omega, by split <;> split <;> omega, fun _ => by split <;> omega, fun j _ => by split <;> split <;> omega⟩
theorem ta_read {n : Nat} {t : Bytes} (e : ∃ l : List FP, l.length = n ∧ encZ l = t) : ∃ y, valsRead n t = some y ∧ y.length = n ∧ encZ y = t := by
  have c : ∃ x : List FP, x.length = n ∧ encP x = t := let ⟨l, p, r⟩ := e; ⟨l, p, encZ_P l ▸ r⟩
  exact ⟨_, dif_pos c, (choose_spec c).1, (encZ_P _).trans (choose_spec c).2⟩
theorem ta_none {n : Nat} {t : Bytes} (e : ¬ ∃ l : List FP, l.length = n ∧ encZ l = t) : valsRead n t = none :=
  dif_neg fun ⟨l, p, r⟩ => e ⟨l, p, (encZ_P l).trans r⟩
theorem ta_pad {y n : Nat} (hy : y + b.size ≤ a.size) (z : ∀ t, b.size ≤ t → t < n → rd a (y + t) = 0) : Pad (splice a y b) y n b.toList := fun t ht => by
  rw [getD_toList]
  by_cases c : t < b.size
  · exact rd_splice_add c hy
  · rw [rd_splice_out (by omega), z t (by omega) ht, rd_of_le (by omega)]
variable (H : Hd o s hd) (g : Sat s v h a)
include H g
theorem ta_cap (hk : k < 5) : entAt k + 8 * cap s k ≤ entAt (k + 1) := by
  have z := H.sizes
  have := (z.2.2.2.1 k).2.1
  unfold entAt cap; split <;> split <;> omega
theorem ta_ent {e : List FP} (hk : k < 5) (le : e.length = cap s k) (op : k = 2 → h.opn ≠ 4) (sb : b.size = 8 * cap s k) (bb : Bnd b 256)
    (w : Wd 8 b 0 (cap s k) (e.getD · 0)) : Sat s v { h with ent := upd h.ent k (some e) } (wr (splice a (entAt k) b) (16 + k) 1) := by
  have sa := g.data.size
  have c := ta_cap H g hk
  obtain ⟨a1, a2, a3, a4⟩ := ta_at k
  have a3 := a3 hk
  have kp : ∀ z, ¬ (z = 16 + k ∨ entAt k ≤ z ∧ z < entAt (k + 1)) → rd (wr (splice a (entAt k) b) (16 + k) 1) z = rd a z := fun z hz => by
    rw [rd_wr_ne (by omega), rd_splice_out (by omega)]
  have f := g.flags
  have r : ∀ z, z < 16 → rd (wr (splice a (entAt k) b) (16 + k) 1) z = rd a z := fun z _ => kp z (by omega)
  refine ⟨(g.bnd.splice bb).wr (by decide), ⟨?_, ?_, ?_, fun j hj => ?_⟩, g.data.change H g.ok.keys.1 _ (by simp) kp (.inl ⟨rfl, fun z c => by omega⟩)
    (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩) (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩) (.inl ⟨rfl, fun z c => by omega⟩)
    (.inl ⟨rfl, fun z c => by omega⟩) (fun j hj => ?_) (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩) (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩)
    (.inl ⟨rfl, fun z c => by omega⟩) (.inl ⟨rfl, fun z c => by omega⟩) (.inl ⟨rfl, fun z c => by omega⟩),
    ⟨g.ok.lk, g.ok.chk, ⟨fun c => ?_, fun c => ?_⟩, g.ok.own, g.ok.m1, g.ok.sum, g.ok.keys, fun j y c => ?_, g.ok.z⟩⟩
  · simp only [r, Nat.reduceLT]; exact f.nums
  · simp only [r, Nat.reduceLT]; exact f.bits
  · simp only [r, Nat.reduceLT]; exact f.have'
  · by_cases c : j = k
    · subst c; rw [rd_wr_same (by simp; omega)]; simp [upd]
    · rw [kp _ (by omega), f.ents j hj]; simp [upd, c]
  · by_cases c : j = k
    · subst c
      have y := (w.splice (a := a) (u := entAt j) (by omega)).keep (b := wr (splice a (entAt j) b) (16 + j) 1) (by simp) fun z _ _ => rd_wr_ne (by omega)
      exact .inr (by simpa only [upd, if_true, Option.getD_some, Nat.add_zero] using y)
    · have := ta_at j
      have p := this.2.2.2 k; have r := a4 j
      exact .inl ⟨if_neg c, fun z _ => by omega⟩
  · exact (if_neg fun e : 2 = k => op e.symm c).trans (g.ok.four.1 c)
  · refine g.ok.four.2 ?_
    by_cases e : 2 = k
    · simp [upd, e] at c
    · exact (if_neg e).symm.trans c
  · by_cases e : j = k
    · subst e; simp only [upd, if_true, Option.some.injEq] at c; exact ⟨hk, c ▸ le⟩
    · exact g.ok.ent j y ((if_neg e).symm.trans c)
theorem ta_tags (hk : k < 2) (sb : b.size = 32 * (s.S.length - 1)) (bb : Bnd b 256) :
    Sat s v { h with tags := upd h.tags k b.toList } (splice a (98304 + 4096 * k) b) := by
  have sa := g.data.size
  have w := H.ok
  have kp : ∀ z, ¬ (98304 + 4096 * k ≤ z ∧ z < 102400 + 4096 * k) → rd (splice a (98304 + 4096 * k) b) z = rd a z := fun z hz => rd_splice_out (by omega)
  have f := g.flags.keep fun z _ => kp z (by omega)
  refine ⟨g.bnd.splice bb, ⟨f.nums, f.bits, f.have', f.ents⟩, g.data.change H g.ok.keys.1 _ size_splice kp (.inl ⟨rfl, fun z c => by omega⟩)
    (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩) (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩) (.inl ⟨rfl, fun z c => by omega⟩)
    (.inl ⟨rfl, fun z c => by omega⟩) (fun j hj => .inl ⟨rfl, fun z c => by have := (ta_at j).2.2.1 hj; omega⟩) (fun j hj => ?_)
    (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩) (.inl ⟨rfl, fun z c => by omega⟩) (.inl ⟨rfl, fun z c => by omega⟩) (.inl ⟨rfl, fun z c => by omega⟩),
    ⟨g.ok.lk, g.ok.chk, g.ok.four, g.ok.own, g.ok.m1, g.ok.sum, g.ok.keys, g.ok.ent, g.ok.z⟩⟩
  by_cases c : j = k
  · subst c
    exact .inr (by simp only [upd, if_true]; exact ta_pad (by omega) fun t _ _ => by omega)
  · exact .inl ⟨if_neg c, fun z _ => by omega⟩
theorem ta_m3 (e : h.m3 = [] ∧ h.ent 2 ≠ none) (sb : b.size ≤ 78764) (bb : Bnd b 256) : Sat s v { h with m3 := b.toList } (splice a 145920 b) := by
  have sa := g.data.size
  have kp : ∀ z, ¬ 145920 ≤ z → rd (splice a 145920 b) z = rd a z := fun z hz => rd_splice_out (by omega)
  have f := g.flags.keep fun z _ => kp z (by omega)
  exact ⟨g.bnd.splice bb, ⟨f.nums, f.bits, f.have', f.ents⟩, g.data.change H g.ok.keys.1 _ size_splice kp (.inl ⟨rfl, fun z c => by omega⟩)
    (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩) (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩) (.inl ⟨rfl, fun z c => by omega⟩)
    (.inl ⟨rfl, fun z c => by omega⟩) (fun j hj => .inl ⟨rfl, fun z c => by have := (ta_at j).2.2.1 hj; omega⟩) (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩)
    (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩) (.inl ⟨rfl, fun z c => by omega⟩) (.inl ⟨rfl, fun z c => by omega⟩)
    (.inr (ta_pad (by omega) fun t _ ht => by rw [g.data.m3 t ht, e.1]; rfl)),
    ⟨g.ok.lk, g.ok.chk, ⟨g.ok.four.1, fun c => absurd c e.2⟩, g.ok.own, g.ok.m1, g.ok.sum, g.ok.keys, g.ok.ent, g.ok.z⟩⟩
theorem ta_m1 (sb : b.size = 96 * (s.S.length - 1) + 109) (bb : Bnd b 256) : Sat s v { h with m1 := some b.toList } (wr (splice a 118784 b) 9 1) := by
  have sa := g.data.size
  have w := H.ok
  have kp : ∀ z, ¬ (z = 9 ∨ 118784 ≤ z ∧ z < 131584) → rd (wr (splice a 118784 b) 9 1) z = rd a z := fun z hz => by
    rw [rd_wr_ne (by omega), rd_splice_out (by omega)]
  have f := g.flags
  have r : ∀ z, z < 32 → z ≠ 9 → rd (wr (splice a 118784 b) 9 1) z = rd a z := fun z _ _ => kp z (by omega)
  refine ⟨(g.bnd.splice bb).wr (by decide), ⟨?_, ?_, ⟨rd_wr_same (by simp; omega), ?_⟩, fun j hj => (r _ (by omega) (by omega)).trans (f.ents j hj)⟩,
    g.data.change H g.ok.keys.1 _ (by simp) kp (.inl ⟨rfl, fun z c => by omega⟩)
    (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩) (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩) (.inl ⟨rfl, fun z c => by omega⟩)
    (.inl ⟨rfl, fun z c => by omega⟩) (fun j hj => .inl ⟨rfl, fun z c => by have := ta_at j; have := this.2.2.1 hj; omega⟩)
    (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩) (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩)
    (.inr ((ta_pad (a := a) (by omega) fun t _ _ => by omega).keep fun z _ _ => rd_wr_ne (by omega))) (.inl ⟨rfl, fun z c => by omega⟩)
    (.inl ⟨rfl, fun z c => by omega⟩),
    ⟨g.ok.lk, g.ok.chk, g.ok.four, g.ok.own, fun y c => by cases c; rw [length_toList', sb], g.ok.sum, g.ok.keys, g.ok.ent, g.ok.z⟩⟩
  · simp only [r, Nat.reduceLT, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; exact f.nums
  · simp only [r, Nat.reduceLT, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; exact f.bits
  · simp only [r, Nat.reduceLT, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; exact f.have'.2
/-- Marks and tickets change. -/
theorem ta_marks {sd ps : Nat → Place → Bool} {tk : Nat → Place → Bytes} (sb : b.size = a.size) (bb : Bnd b 256)
    (kp : ∀ z, ¬ (256 ≤ z ∧ z < 1408 ∨ 106496 ≤ z ∧ z < 118784) → rd b z = rd a z) (e1 : ∀ k, k < 6 → Mk s b (256 + 128 * k) (sd k · = true))
    (e2 : ∀ j, j < 3 → Mk s b (1024 + 128 * j) (ps j · = true))
    (e3 : ∀ j, j < 3 → ∀ u, u < s.S.length → Pad b (106496 + 4096 * j + 32 * u) 32 (tk j (s.at u))) :
    Sat s v { h with said := sd, pass := ps, tick := tk } b := by
  have f := g.flags.keep fun z _ => kp z (by omega)
  exact ⟨bb, ⟨f.nums, f.bits, f.have', f.ents⟩, g.data.change H g.ok.keys.1 _ sb kp (.inl ⟨rfl, fun z c => by omega⟩)
    (fun k hk => .inr (e1 k hk)) (fun k hk => .inr (e2 k hk)) (.inl ⟨rfl, fun z c => by omega⟩)
    (.inl ⟨rfl, fun z c => by omega⟩) (fun j hj => .inl ⟨rfl, fun z c => by have := ta_at j; have := this.2.2.1 hj; omega⟩)
    (fun _ _ => .inl ⟨rfl, fun z c => by omega⟩) (fun k hk => .inr (e3 k hk)) (.inl ⟨rfl, fun z c => by omega⟩) (.inl ⟨rfl, fun z c => by omega⟩)
    (.inl ⟨rfl, fun z c => by omega⟩), ⟨g.ok.lk, g.ok.chk, g.ok.four, g.ok.own, g.ok.m1, g.ok.sum, g.ok.keys, g.ok.ent, g.ok.z⟩⟩
theorem ta_low {t y : Nat} (ht : t < 32) : Data s h (wr a t y) := g.data.low H g.ok.keys.1 (by simp) fun z _ => rd_wr_ne (by omega)
theorem ta_opn : Sat s v { h with opn := 0 } (wr a 0 0) := by
  have sa := g.data.size
  have d := ta_low H g (t := 0) (y := 0) (by decide)
  have f := g.flags
  have r : ∀ z, z ≠ 0 → rd (wr a 0 0) z = rd a z := fun z => rd_wr_ne
  refine ⟨g.bnd.wr (by decide), ⟨⟨rd_wr_same (by omega), ?_⟩, ?_, ?_, fun j hj => (r _ (by omega)).trans (f.ents j hj)⟩,
    ⟨d.size, d.gave, d.said, d.pass, d.sum, d.keys, d.ent, d.tags, d.tick, d.m1, d.z, d.m3⟩,
    ⟨g.ok.lk, fun c => g.ok.chk (.inr (c.resolve_left nofun)), ⟨nofun, g.ok.four.2⟩, g.ok.own, g.ok.m1, g.ok.sum, g.ok.keys, g.ok.ent, g.ok.z⟩⟩
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; exact f.nums.2
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; exact f.bits
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; exact f.have'
theorem ta_late : Sat s v { h with late := true } (wr a 6 1) := by
  have sa := g.data.size
  have d := ta_low H g (t := 6) (y := 1) (by decide)
  have f := g.flags
  have r : ∀ z, z ≠ 6 → rd (wr a 6 1) z = rd a z := fun z => rd_wr_ne
  refine ⟨g.bnd.wr (by decide), ⟨?_, ⟨(r _ (by decide)).trans f.bits.1, rd_wr_same (by omega), ?_⟩, ?_, fun j hj => (r _ (by omega)).trans (f.ents j hj)⟩,
    ⟨d.size, d.gave, d.said, d.pass, d.sum, d.keys, d.ent, d.tags, d.tick, d.m1, d.z, d.m3⟩,
    ⟨g.ok.lk, g.ok.chk, g.ok.four, g.ok.own, g.ok.m1, g.ok.sum, g.ok.keys, g.ok.ent, g.ok.z⟩⟩
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; exact f.nums
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; exact f.bits.2.2
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; exact f.have'
theorem ta_ended : Sat s v { h with ended := true } (wr a 7 1) := by
  have sa := g.data.size
  have d := ta_low H g (t := 7) (y := 1) (by decide)
  have f := g.flags
  have r : ∀ z, z ≠ 7 → rd (wr a 7 1) z = rd a z := fun z => rd_wr_ne
  refine ⟨g.bnd.wr (by decide), ⟨?_, ⟨(r _ (by decide)).trans f.bits.1, (r _ (by decide)).trans f.bits.2.1, rd_wr_same (by omega),
    (r _ (by decide)).trans f.bits.2.2.2⟩, ?_, fun j hj => (r _ (by omega)).trans (f.ents j hj)⟩,
    ⟨d.size, d.gave, d.said, d.pass, d.sum, d.keys, d.ent, d.tags, d.tick, d.m1, d.z, d.m3⟩,
    ⟨g.ok.lk, g.ok.chk, g.ok.four, g.ok.own, g.ok.m1, g.ok.sum, g.ok.keys, g.ok.ent, g.ok.z⟩⟩
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; exact f.nums
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; exact f.have'
end Threshold.RPf
