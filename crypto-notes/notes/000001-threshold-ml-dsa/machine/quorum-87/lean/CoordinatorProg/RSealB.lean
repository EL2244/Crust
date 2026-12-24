import CoordinatorProg.RSealA
import MoulinProg.SBase
/-! Fields of a position that seals and encrypted shares of the response fill. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

theorem sl_vals {n : Nat} {t : Bytes} {e : List FP} (h : valsRead n t = some e) : e.length = n ∧ encP e = t := by
  unfold valsRead at h
  split at h
  · next c => cases h; exact choose_spec c
  · cases h
theorem sl_none {n : Nat} {t : Bytes} (h : valsRead n t = none) : ¬ ∃ l : List FP, l.length = n ∧ encZ l = t := fun ⟨l, a, b⟩ => by
  unfold valsRead at h
  rw [dif_pos ⟨l, a, (encZ_P l).symm.trans b⟩] at h
  cases h
theorem sl_upd {α : Type} (f : Nat → α) (v : α) {k : Nat} (h : k ≠ 0) : upd f 0 v k = f k := if_neg h
theorem sl_validP (n : Nat) (hs : a.size = lenP n) (ba : Bnd a 256) (hn : n < 2 ^ 36) :
    j_valid.Does O [n, 16291530649] [a] fun r _ => r = bit (∃ l : List FP, l.length = n ∧ encZ l = a.toList) :=
  valid_spec O Md.P (hs.trans (lenZ_P n).symm) ba (by omega)
theorem sl_validQ (n : Nat) (hs : a.size = 3 * n) (ba : Bnd a 256) (hn : n < 2 ^ 36) :
    j_valid.Does O [n, 8380417] [a] fun r _ => r = bit (∃ l : List Fq, l.length = n ∧ encZ l = a.toList) :=
  valid_spec O Md.q (hs.trans (lenZ_Q n).symm) ba (by omega)
theorem sl_unpackP {n : Nat} {e : List FP} (he : e.length = n ∧ encP e = b.toList) (ha : a.size = 8 * n) (ba : Bnd a 256) (hn : n < 2 ^ 36) :
    j_unpackw.Does O [16291530649] [a, b] fun _ out => (out 0).size = 8 * n ∧ Bnd (out 0) 256 ∧ Wd 8 (out 0) 0 n (e.getD · 0) :=
  unpackw_spec O Md.P ha ba (by rw [← length_toList', ← he.2, ← encZ_P, length_encZ, he.1]) (by omega) (by rw [encZ_P, he.2]; exact List.prefix_rfl) hn
theorem sl_unpackQ {n : Nat} {e : List Fq} (he : e.length = n ∧ encQ e = b.toList) (ha : a.size = 8 * n) (ba : Bnd a 256) (hn : n < 2 ^ 36) :
    j_unpackw.Does O [8380417] [a, b] fun _ out => (out 0).size = 8 * n ∧ Bnd (out 0) 256 ∧ Wd 8 (out 0) 0 n (e.getD · 0) :=
  unpackw_spec O Md.q ha ba (by rw [← length_toList', ← he.2, ← encZ_Q, length_encZ, he.1]) (by omega) (by rw [encZ_Q, he.2]; exact List.prefix_rfl) hn
variable (H : Hd o s hd)
include H
/-- The sum is kept. -/
theorem sl_sum {v : Place} (g : Sat s v h a) (hx : x.size = 64 ∧ Bnd x 256) : Sat s v { h with sum := some x.toList } (wr (splice a 2048 x) 10 1) := by
  have sa := g.data.size
  have f := g.flags
  have r : ∀ z, z ≠ 10 → z < 2048 ∨ 2112 ≤ z → rd (wr (splice a 2048 x) 10 1) z = rd a z := fun z h1 h2 => by
    rw [rd_wr_ne h1, rd_splice_out (by omega)]
  refine ⟨(g.bnd.splice hx.2).wr (by decide), ⟨?_, ?_, ?_, fun k hk => ?_⟩, ?_, { g.ok with sum := fun y e => ?_ }⟩
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceLT, true_or]; exact f.nums
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceLT, true_or]; exact f.bits
  · exact ⟨(r _ (by decide) (by decide)).trans f.have'.1, rd_wr_same (by rw [size_splice]; omega), (r _ (by decide) (by decide)).trans f.have'.2.2⟩
  · exact (r _ (by omega) (by omega)).trans (f.ents k hk)
  · refine Data.change H g.data g.ok.keys.1 (fun z => z = 10 ∨ 2048 ≤ z ∧ z < 2112) (by rw [size_wr, size_splice]) (fun z c => r z (by omega) (by omega))
      (.inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (.inr fun t ht => ?_) (.inl ⟨rfl, by omega⟩)
      (fun k _ => .inl ⟨rfl, fun z c => .inl (by unfold entAt; split <;> omega)⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩)
      (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩)
    rw [rd_wr_ne (by omega), rd_splice_add (by omega) (by omega)]
    exact getD_toList.symm
  · cases e; rw [length_toList']; exact hx.1
/-- The late coin and its tags are kept. -/
theorem sl_seed {v : Place} {e : List FP} (g : Sat s v h a) (he : e.length = 10) (hx : x.size = 80 ∧ Bnd x 256 ∧ Wd 8 x 0 10 (e.getD · 0))
    (hb : b.size = 32 * (s.S.length - 1) ∧ Bnd b 256) :
    Sat s v { h with ent := upd h.ent 0 (some e), tags := upd h.tags 0 b.toList } (splice (wr (splice a 2560 x) 16 1) 98304 b) := by
  have sa := g.data.size
  have w := H.ok.2.2.1
  have f := g.flags
  have r : ∀ z, z ≠ 16 → z < 2560 ∨ 2640 ≤ z → z < 98304 ∨ 102400 ≤ z → rd (splice (wr (splice a 2560 x) 16 1) 98304 b) z = rd a z :=
    fun z h1 h2 h3 => by rw [rd_splice_out (by omega), rd_wr_ne h1, rd_splice_out (by omega)]
  refine ⟨((g.bnd.splice hx.2.1).wr (by decide)).splice hb.2, ⟨?_, ?_, ?_, fun k hk => ?_⟩, ?_, { g.ok with ent := fun k y c => ?_ }⟩
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceLT, true_or]; exact f.nums
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceLT, true_or]; exact f.bits
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceLT, true_or]; exact f.have'
  · by_cases c : k = 0
    · subst c; rw [rd_splice_out (by omega), rd_wr_same (by rw [size_splice]; omega)]; rfl
    · rw [r _ (by omega) (by omega) (by omega), f.ents k hk]; dsimp only; rw [sl_upd _ _ c]
  · refine Data.change H g.data g.ok.keys.1 (fun z => z = 16 ∨ 2560 ≤ z ∧ z < 2640 ∨ 98304 ≤ z ∧ z < 102400) (by rw [size_splice, size_wr, size_splice])
      (fun z c => r z (by omega) (by omega) (by omega))
      (.inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩)
      (fun k hk => ?_) (fun k hk => ?_) (fun _ _ => .inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩)
    · by_cases c : k = 0
      · subst c
        exact .inr ((hx.2.2.splice (a := a) (u := 2560) (by omega)).keep (by rw [size_splice, size_wr]) fun z _ _ => by
          rw [rd_splice_out (by omega), rd_wr_ne (by omega)])
      · exact .inl ⟨sl_upd _ _ c, fun z c => by unfold entAt; split <;> split <;> omega⟩
    · by_cases c : k = 0
      · subst c
        refine .inr fun t ht => ?_
        rw [rd_splice_add (by omega) (by rw [size_wr, size_splice]; omega)]
        exact getD_toList.symm
      · exact .inl ⟨sl_upd _ _ c, by omega⟩
  · by_cases z : k = 0
    · subst z; cases c; exact ⟨by decide, he⟩
    · exact g.ok.ent k y ((sl_upd _ _ z).symm.trans c)
theorem sl_z {v : Place} {e : List Fq} (g : Sat s v h a) (he : e.length = 1792) (hx : x.size = 14336 ∧ Bnd x 256 ∧ Wd 8 x 0 1792 (e.getD · 0)) :
    Sat s v { h with z := some e } (wr (splice a 131584 x) 12 1) := by
  have sa := g.data.size
  have f := g.flags
  have r : ∀ z, z ≠ 12 → z < 131584 ∨ 145920 ≤ z → rd (wr (splice a 131584 x) 12 1) z = rd a z := fun z h1 h2 => by
    rw [rd_wr_ne h1, rd_splice_out (by omega)]
  refine ⟨(g.bnd.splice hx.2.1).wr (by decide), ⟨?_, ?_, ?_, fun k hk => ?_⟩, ?_, { g.ok with z := fun y c => by cases c; exact he }⟩
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceLT, true_or]; exact f.nums
  · simp only [r, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceLT, true_or]; exact f.bits
  · exact ⟨(r _ (by decide) (by decide)).trans f.have'.1, (r _ (by decide) (by decide)).trans f.have'.2.1, rd_wr_same (by rw [size_splice]; omega)⟩
  · exact (r _ (by omega) (by omega)).trans (f.ents k hk)
  · exact Data.change H g.data g.ok.keys.1 (fun z => z = 12 ∨ 131584 ≤ z ∧ z < 145920) (by rw [size_wr, size_splice]) (fun z c => r z (by omega) (by omega))
      (.inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩)
      (fun k _ => .inl ⟨rfl, fun z c => by unfold entAt; split <;> split <;> omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩)
      (.inl ⟨rfl, by omega⟩) (.inr ((hx.2.2.splice (a := a) (u := 131584) (by omega)).keep size_wr fun z _ _ => rd_wr_ne (by omega))) (.inl ⟨rfl, by omega⟩)
end Threshold.RPf
