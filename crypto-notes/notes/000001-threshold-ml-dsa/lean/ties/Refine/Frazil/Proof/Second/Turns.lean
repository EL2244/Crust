import Refine.Frazil.Proof.Second.Store
import Refine.Frazil.Proof.List.Response
/-! # The points of the response, from a move -/
noncomputable section
namespace Refine.Frazil.Second.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.fixed (Moved Layout Masks Mover Host)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp RedP)
open Refine.Frazil.Proof Refine.Frazil.Proof.Keys
open Refine.Frazil.Proof.Lists Refine.Frazil.Proof.View
variable [X : Ext]

theorem lane_weight_any (p : Profile) (s j : Usize) (hp : Tabled p) (hs : s.val < lanes p) (hj : j.val < 32) :
    view.lane_weight p s j ⦃ r => IsQ r (laneWeight p s.val j.val) ⦄ := by
  have hl : lanes p ≤ 17 := by have := hp.lanes_le; omega
  have big := usize_big
  unfold view.lane_weight
  refine spec_bind (lanes_on hp) fun n hn => ?_
  have h : view.lane_weight_loop ⟨0#usize, n⟩ s j 1#u32 1#u32 ⦃ r => IsQ r.1 (∏ o ∈ (Finset.range (lanes p)).filter (· ≠ s.val), (pointQ j.val + (o + 1 : ℕ))) ∧
      IsQ r.2 (∏ o ∈ (Finset.range (lanes p)).filter (· ≠ s.val), ((o : Fq) - s.val)) ⦄ := by
    unfold view.lane_weight_loop
    refine index_loop _ (fun k r => IsQ r.1 (∏ o ∈ (Finset.range k).filter (· ≠ s.val), (pointQ j.val + (o + 1 : ℕ))) ∧
      IsQ r.2 (∏ o ∈ (Finset.range k).filter (· ≠ s.val), ((o : Fq) - s.val))) _ _ _ _ (by simp)
      ⟨by simpa using Residue.isQ_one, by simpa using Residue.isQ_one⟩ ?_ ?_
    · rintro o it it' ⟨a, b⟩ ho e ⟨ha, hb⟩
      simp only [view.lane_weight_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      rw [Residue.prod_filter_succ, Residue.prod_filter_succ]
      split <;> rename_i c
      · have c : o.val ≠ s.val := by scalar_tac
        rw [if_pos c, if_pos c]
        step as ⟨x, ex⟩
        step as ⟨y, ey⟩
        simp only [lift, bind_tc_ok]
        have cast : ∀ u : Usize, u.val < 100 → IsQ (UScalar.cast .U32 u) (u.val : ℕ) := fun u hu =>
          Residue.isQ_of_val (by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)) (by show _ < 8380417; omega)
        refine spec_bind (mulQ_spec _ _ ha (cast y (by omega))) fun a' ha' => ?_
        refine spec_bind (subQ_spec _ _ (cast o (by omega)) (cast s (by omega))) fun d hd => ?_
        refine spec_bind (mulQ_spec _ _ hb hd) fun b' hb' => (spec_ok _).2 ⟨_, rfl, ?_, hb'⟩
        convert ha' using 2
        rw [ey, ex, pointQ]; push_cast; ring
      · have c : ¬ o.val ≠ s.val := by scalar_tac
        rw [if_neg c, if_neg c, mul_one, mul_one]
        exact (spec_ok _).2 ⟨_, rfl, ha, hb⟩
    · rintro it it' ⟨a, b⟩ e h
      simp only [view.lane_weight_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
  refine spec_bind h ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  refine spec_bind (Residue.inverseQ_spec' b hb) fun i hi => spec_mono (mulQ_spec _ _ ha hi) fun r hr => ?_
  convert hr using 1
  rw [laneWeight, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, Finset.filter_ne']
  exact Finset.prod_congr rfl fun u _ => by rw [Ring.inverse_eq_inv']

theorem turns_any (W : Words64) (sh : Share) (h : ShareOn Tabled sh) (m : Moved) (f : FitMove sh m) (S : U32) :
    list.turns { sh with group := signing sh.group S } m.lanes.deref ⦃ r => Turns sh m r.val.val ⦄ := by
  have M := Lists.umax W
  have sz := h.group.row.sizes
  have hp := h.group.row
  have me := h.me
  have l11 := hp.lanes_le
  have ll : m.lanes.val.length ≤ lanes sh.group.profile := by rw [f.lanes.1, keptLanes]; split <;> omega
  have hκ : m.lanes.deref.len.val = m.lanes.val.length := by simp
  unfold list.turns list.turns_loop
  step with places_spec 0#usize (by simp) as ⟨n, hn⟩
  have hn : n.val = 1280 := hn
  step as ⟨len, hlen⟩
  step as ⟨all, hall⟩
  step with alloc.vec.from_elem_spec as ⟨v, hv, hv'⟩
  step as ⟨out, ho⟩
  refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec U32)) => r.val.val.length = 2560 * m.lanes.val.length ∧
    ∀ l < k, ∀ i : Fin (5 * 256),
      let x := laneWeight sh.group.profile l sh.me.val * lanePoints { sh with lanes := m.lanes } l i
      let n := 2560 * l + 512 * (i.val / 256) + i.val % 256
      IsQ r.val.val[n]! (-x) ∧ IsQ r.val.val[n + 256]! x) _ _ _ _ (by simp) ⟨by rw [ho, hv, List.length_replicate, hall, hlen, hn, hκ], by simp⟩ ?_ ?_
  · rintro s it it' x hs e ⟨hl, I⟩
    simp only [list.turns_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e1 : i1.val = 2560 * s.val := by rw [e1, hlen, hn]
    have e3 : i3.val = 2560 * s.val + 2560 := by rw [e3, e2, hlen, hn]; ring
    step with write_range x.val i1 i3 (by omega) (by omega) as ⟨part, back, hpart, hback⟩
    have hs' : s.val < m.lanes.val.length := by omega
    obtain ⟨l1, l2⟩ := f.lanes.2 _ (List.getElem_mem hs')
    step as ⟨v1, ev⟩
    obtain rfl : v1 = m.lanes.val[s.val] := by simpa using ev
    step with (show view.lane_weight (signing sh.group S).profile s sh.me ⦃ _ ⦄ from lane_weight_any sh.group.profile s sh.me hp (by omega) (by omega)) as ⟨w, hw⟩
    step with turn_spec part (m.lanes.val[s.val]).deref w (by omega) (by simpa using l1) (by simpa using l2) hw as ⟨y, y1, y2⟩
    obtain ⟨b1, b2⟩ := hback y (by omega)
    refine ⟨_, rfl, by rw [← hl]; exact b1, fun l hl' i => ?_⟩
    have hi : i.val < 1280 := i.isLt
    dsimp only
    rw [b2, b2]
    by_cases c : l = s.val
    · subst c
      rw [if_pos (by omega), if_pos (by omega), show 2560 * s.val + 512 * (i.val / 256) + i.val % 256 - i1.val =
        512 * (i.val / 256) + i.val % 256 by omega, show 2560 * s.val + 512 * (i.val / 256) + i.val % 256 + 256 - i1.val =
        512 * (i.val / 256) + i.val % 256 + 256 by omega]
      simpa only [lanePoints, getElem!_pos m.lanes.val s.val hs', deref_val] using y2 i.val hi
    · rw [if_neg (by omega), if_neg (by omega)]
      exact I l (by omega) i
  · rintro it it' x e h
    simp only [list.turns_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by unfold Turns; rw [hκ] at h; exact h⟩

end Refine.Frazil.Second.Proof
