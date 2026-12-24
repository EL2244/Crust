import CoordinatorProg.RPoint
import MoulinProg.SBase
/-! A new key and a new part in the store. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable {o : Ops} {s : Sheet} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
theorem rr_ent (k : Nat) : 2560 ≤ entAt k ∧ (k < 2 → entAt (k + 1) ≤ 4096) ∧ (2 ≤ k → entAt k = 4096 + 30720 * (k - 2) ∧ entAt (k + 1) = 4096 + 30720 * (k - 1)) := by
  unfold entAt; split <;> split <;> omega
theorem rr_key {v : Place} {y : List FP} (H : Hd o s hd) (g : Sat s v h a) (e : h.keys.length = j ∧ j < 3) (hy : y.length = 10)
    (hb : b.size = 8 * 10 ∧ Bnd b 256 ∧ Wd 8 b 0 10 (y.getD · 0)) :
    Sat s v { h with keys := h.keys ++ [y] } (wr (splice a (2192 + 80 * j) b) 11 (j + 1)) := by
  obtain ⟨rfl, lt⟩ := e
  have sa := g.data.size
  have r : ∀ z, ¬ (z = 11 ∨ 2192 + 80 * h.keys.length ≤ z ∧ z < 2272 + 80 * h.keys.length) →
      rd (wr (splice a (2192 + 80 * h.keys.length) b) 11 (h.keys.length + 1)) z = rd a z := fun z c => by
    rw [rd_wr_ne (by omega), rd_splice_out (by omega)]
  obtain ⟨n, bt, hv, en⟩ := g.flags
  refine ⟨(g.bnd.splice hb.2.1).wr (by omega), ⟨?_, ?_, ?_, fun k hk => ?_⟩, g.data.change H (by omega) _ (by simp) r (.inl ⟨rfl, by omega⟩)
    (fun _ _ => .inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩) (.inr ⟨y, rfl, by omega, ?_⟩)
    (fun k _ => .inl ⟨rfl, by have := rr_ent k; omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩)
    (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩), g.ok.lk, g.ok.chk, g.ok.four, g.ok.own, g.ok.m1, g.ok.sum, ⟨?_, fun z hz => ?_⟩, g.ok.ent, g.ok.z⟩
  · rw [r 0 (by omega), r 1 (by omega), r 2 (by omega), r 3 (by omega), r 4 (by omega), rd_wr_same (by rw [size_splice]; omega)]
    exact ⟨n.1, n.2.1, n.2.2.1, n.2.2.2.1, n.2.2.2.2.1, by simp⟩
  · rw [r 5 (by omega), r 6 (by omega), r 7 (by omega), r 8 (by omega)]; exact bt
  · rw [r 9 (by omega), r 10 (by omega), r 12 (by omega)]; exact hv
  · rw [r _ (by omega)]; exact en k hk
  · exact (hb.2.2.splice (a := a) (u := 2192 + 80 * h.keys.length) (by omega)).keep size_wr fun _ _ _ => rd_wr_ne (by omega)
  · simp; omega
  · rcases List.mem_append.1 hz with m | m
    · exact g.ok.keys.2 z m
    · rw [List.mem_singleton.1 m]; exact hy
theorem rr_part {v : Place} {y : List FP} (H : Hd o s hd) (g : Sat s v h a) (hj : j < 2) (hy : y.length = s.part)
    (hb : b.size = 8 * s.part ∧ Bnd b 256 ∧ Wd 8 b 0 s.part (y.getD · 0)) :
    Sat s v { h with ent := upd h.ent (3 + j) (some y) } (wr (splice a (34816 + 30720 * j) b) (19 + j) 1) := by
  have sa := g.data.size
  have z1 := H.sizes.2.1
  have r : ∀ z, ¬ (z = 19 + j ∨ 34816 + 30720 * j ≤ z ∧ z < 65536 + 30720 * j) →
      rd (wr (splice a (34816 + 30720 * j) b) (19 + j) 1) z = rd a z := fun z c => by
    rw [rd_wr_ne (by omega), rd_splice_out (by omega)]
  have u1 : upd h.ent (3 + j) (some y) (3 + j) = some y := if_pos rfl
  have u2 : ∀ k, k ≠ 3 + j → upd h.ent (3 + j) (some y) k = h.ent k := fun k c => if_neg c
  have cp : cap s (3 + j) = s.part := if_neg (by omega)
  obtain ⟨n, bt, hv, en⟩ := g.flags
  refine ⟨(g.bnd.splice hb.2.1).wr (by omega), ⟨?_, ?_, ?_, fun k hk => ?_⟩, g.data.change H g.ok.keys.1 _ (by simp) r (.inl ⟨rfl, by omega⟩)
    (fun _ _ => .inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩)
    (fun k _ => ?_) (fun _ _ => .inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩)
    (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩), g.ok.lk, g.ok.chk, ?_, g.ok.own, g.ok.m1, g.ok.sum, g.ok.keys, fun k e c => ?_, g.ok.z⟩
  · rw [r 0 (by omega), r 1 (by omega), r 2 (by omega), r 3 (by omega), r 4 (by omega), r 11 (by omega)]; exact n
  · rw [r 5 (by omega), r 6 (by omega), r 7 (by omega), r 8 (by omega)]; exact bt
  · rw [r 9 (by omega), r 10 (by omega), r 12 (by omega)]; exact hv
  · dsimp only
    by_cases c : k = 3 + j
    · rw [c, u1, show 16 + (3 + j) = 19 + j by omega, rd_wr_same (by rw [size_splice]; omega)]; rfl
    · rw [u2 k c, r _ (by omega)]; exact en k hk
  · by_cases c : k = 3 + j
    · refine .inr ?_
      dsimp only
      rw [c, u1, cp, ((rr_ent (3 + j)).2.2 (by omega)).1, show 4096 + 30720 * (3 + j - 2) = 34816 + 30720 * j + 0 by omega]
      exact (hb.2.2.splice (a := a) (by omega)).keep size_wr fun _ _ _ => rd_wr_ne (by omega)
    · exact .inl ⟨u2 k c, by have := rr_ent k; omega⟩
  · dsimp only
    rw [u2 2 (by omega)]; exact g.ok.four
  · dsimp only at c
    by_cases q : k = 3 + j
    · rw [q, u1] at c
      cases c
      exact ⟨by omega, by rw [q, cp, hy]⟩
    · exact g.ok.ent k e (u2 k q ▸ c)
theorem rr_vals {n : Nat} {z : List FP} (h : z.length = n) : valsRead n (encP z) = some z := by
  have ex : ∃ y : List FP, y.length = n ∧ encP y = encP z := ⟨z, h, rfl⟩
  rw [valsRead, dif_pos ex, encP_inj ((choose_spec ex).1.trans h.symm) (choose_spec ex).2]
theorem rr_isv {f : Nat → FP} (hx : IsV x 10 f) : (tab 10 f).length = 10 ∧ IsV x 10 ((tab 10 f).getD · 0) :=
  ⟨length_tab .., hx.congr fun _ ht => (rp_tab _ _ ht).symm⟩
end Threshold.RPf
