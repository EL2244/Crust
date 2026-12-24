import CoordinatorProg.RBase
/-! Loops over the positions. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

theorem rw_bit (c : Bool) : c.toNat = bit (c = true) := by cases c <;> rfl
theorem rw_nil (c : Bool) : c.toNat = 0 ↔ ¬ c = true := by cases c <;> simp
theorem rw_one (c : Bool) : c.toNat = 1 ↔ c = true := by cases c <;> simp
theorem rw_not {p : Prop} {_ : Decidable p} : bit p ^^^ 1 = bit (¬ p) := by by_cases k : p <;> simp [bit, k]
theorem rw_and {p q : Prop} {_ : Decidable p} {_ : Decidable q} : bit p &&& bit q = bit (p ∧ q) := mk_and
theorem rw_same {p q : Prop} {_ : Decidable p} [Decidable q] (h : p ↔ q) : bit p = bit q := bit_same h
theorem rw_mk {y : Nat} {L : Place → Prop} (H : Hd o s hd) (M : Mk s (partySlotOf sec i) y L) (hy : y ≤ 2048) (hu : u < s.S.length) {z : Nat}
    (e : z = 262144 * i + (y + u)) : rd sec z = bit (L (s.at u)) := by
  have := H.ok
  rw [e, partySlot_rd (by omega)]; exact M u hu
theorem rw_zero : rd sec (262144 * u) = rd (partySlotOf sec u) 0 := partySlot_rd (t := 0) (by decide)
theorem rw_low (H : Hd o s hd) (S : PartySlots s D sec) (hu : u < s.S.length) :
    (slice sec (262144 * u) 32).size = 32 ∧ Flags (D.partySlot (s.at u)) (slice sec (262144 * u) 32) := by
  have := H.ok; have := S.1
  exact ⟨size_slice (by omega), (S.2.2 u hu).flags.keep fun z hz => by rw [rd_slice_lt hz, partySlot_rd (by omega)]⟩
theorem rw_cnt (H : Hd o s hd) (p : Place → Bool) (hu : u < s.S.length) :
    ((s.S.take (u + 1)).filter p).length = ((s.S.take u).filter p).length + bit (p (s.at u) = true) := by
  rw [H.take hu, List.filter_append, List.length_append]
  cases e : p (s.at u) <;> simp [e, bit]
theorem rw_pos (p : Place → Bool) : (s.S.filter p).length ≠ 0 ↔ ∃ i ∈ s.S, p i = true := by
  rw [← Nat.pos_iff_ne_zero, List.length_pos_iff_exists_mem]
  simp only [List.mem_filter]
/-- The positions below k are as in E, the others as in D. -/
def Upto (s : Sheet) (D E : PhaseCoord) (sec : Vec) (k : Nat) : Prop := sec.size = 33554432 ∧ Bnd sec 256 ∧
  ∀ u, u < s.S.length → Sat s (s.at u) (if u < k then E.partySlot (s.at u) else D.partySlot (s.at u)) (partySlotOf sec u)
theorem Upto.start (S : PartySlots s D sec) (E : PhaseCoord) : Upto s D E sec 0 := S
theorem Upto.fin {E : PhaseCoord} (U : Upto s D E sec s.S.length) : PartySlots s E sec := ⟨U.1, U.2.1, fun u hu => by have := U.2.2 u hu; rwa [if_pos hu] at this⟩
theorem Upto.here {E : PhaseCoord} (U : Upto s D E sec k) (hk : k < s.S.length) : Sat s (s.at k) (D.partySlot (s.at k)) (partySlotOf sec k) := by
  have := U.2.2 k hk; rwa [if_neg (Nat.lt_irrefl _)] at this
theorem Upto.step {E : PhaseCoord} (U : Upto s D E sec k) (sz : b.size = sec.size) (bb : Bnd b 256)
    (e : ∀ n, n < 262144 * k ∨ 262144 * k + 262144 ≤ n → rd b n = rd sec n) (g : Sat s (s.at k) (E.partySlot (s.at k)) (partySlotOf b k)) :
    Upto s D E b (k + 1) := by
  refine ⟨sz.trans U.1, bb, fun u hu => ?_⟩
  by_cases c : u = k
  · subst c; rwa [if_pos (Nat.lt_succ_self _)]
  · have z : partySlotOf b u = partySlotOf sec u := slice_congr sz fun j hj => e _ (by omega)
    have := U.2.2 u hu
    rw [z]
    by_cases d : u < k
    · rw [if_pos d] at this; rwa [if_pos (by omega)]
    · rw [if_neg d] at this; rwa [if_neg (by omega)]
theorem Upto.skip {E : PhaseCoord} (U : Upto s D E sec k) (hk : k < s.S.length) (e : E.partySlot (s.at k) = D.partySlot (s.at k)) : Upto s D E sec (k + 1) :=
  U.step rfl U.2.1 (fun _ _ => rfl) (e ▸ U.here hk)
theorem rw_ent (k : Nat) : 2560 ≤ entAt k := by unfold entAt; split <;> omega
/-- Only the flags and gave change. -/
theorem rw_data (H : Hd o s hd) (d : Data s h a) (k3 : h.keys.length ≤ 3) (sz : b.size = a.size) (e : ∀ z, 256 ≤ z → rd b z = rd a z)
    {g : Place → Bool} (M : Mk s b 128 (g · = true)) : Data s { h with gave := g } b :=
  d.change H k3 (· < 256) sz (fun z c => e z (by omega)) (.inr M) (fun _ _ => .inl ⟨rfl, fun _ _ => by omega⟩)
    (fun _ _ => .inl ⟨rfl, fun _ _ => by omega⟩) (.inl ⟨rfl, fun _ _ => by omega⟩) (.inl ⟨rfl, fun _ _ => by omega⟩)
    (fun k _ => .inl ⟨rfl, fun _ _ => by have := rw_ent k; omega⟩) (fun _ _ => .inl ⟨rfl, fun _ _ => by omega⟩)
    (fun _ _ => .inl ⟨rfl, fun _ _ => by omega⟩) (.inl ⟨rfl, fun _ _ => by omega⟩) (.inl ⟨rfl, fun _ _ => by omega⟩) (.inl ⟨rfl, fun _ _ => by omega⟩)
theorem stage_spec (ha : a.size = 32) (f : Flags h a) : r_stage.Does O [] [a] fun r _ => r = stage h := by
  have e1 := f.have'.2.1
  have e2 : rd a 17 = _ := f.ents 1 (by decide)
  have e3 : rd a 18 = _ := f.ents 2 (by decide)
  unfold stage
  vc_start; vc
  all_goals cases z1 : h.sum <;> cases z2 : h.ent 1 <;> cases z3 : h.ent 2 <;> simp_all
theorem keyed_spec (ha : a.size = 32) (f : Flags h a) (G : St s D st) : r_keyed.Does O [] [a, st] fun r _ => r = bit (keyed D h) := by
  have e1 := f.nums.2.2.2.2.2
  have e2 := G.nums.1
  have := G.chalIx.1
  have := G.size
  vc_start; vc
  exact bit_same (by rw [e1, e2]; exact Iff.rfl)
theorem waits_spec (ha : a.size = 32) (f : Flags h a) (G : St s D st) : r_waits.Does O [] [a, st] fun r _ => r = bit (waits D h) := by
  have e1 := f.nums.1
  have e2 := G.nums.2.1
  have e3 := f.bits.1
  have e4 := f.bits.2.2.1
  have := G.size
  vc_start; vc
  refine bit_same ?_
  rw [e1, e2, e3, e4, waits]
  cases D.done <;> cases h.named <;> cases h.ended <;> simp
theorem stage_le (h : PartySlot) : 2 ≤ stage h ∧ stage h ≤ 5 ∧ (stage h = 4 → h.ent 2 = none) := by
  unfold stage; split
  · simp
  · split
    · simp
    · split <;> simp [*]
end Threshold.RPf
