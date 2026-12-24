import Refine.Serac.Proof.Release.Base
import Refine.NunatakCores.Proof.Sign.CheckPack
import Refine.NunatakCores.Proof.Values.Lanes
import Refine.NunatakCores.Proof.Values.Bits
/-! # The wire on the top -/
noncomputable section
namespace Refine.Serac.Proof.Release
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (block deg slotE inSlot bar keyBytes Cores)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

theorem differences_spec (m : Usize) (v : view.View) (a : attempts.Attempt) (hm : Degree m.val) (ht : v.top.val.length = 96)
    (hw : a.w.val.length = 4 ∧ ∀ x ∈ a.w.val, x.val.length = m.val * 24) : release.differences m v a ⦃ r => r.val.val.length = m.val * 96 ∧
      ∀ l < 6144, lane m.val 96 r.val.val l = lane m.val 24 (a.w.val[l / 1536]!).val (l % 1536) + (((wide v.top.val).testBit l).toNat : K) ⦄ := by
  have big := @usize_big
  have hm8 : 2 ≤ m.val ∧ m.val ≤ 8 := by rcases hm with h | h | h <;> omega
  have cv := core_val
  unfold release.differences
  step as ⟨w, ew⟩
  have ew : w.val = 24 := by omega
  step as ⟨i, ei⟩
  step as ⟨n, en⟩
  rw [ei, ew] at en
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 n rfl as ⟨all, _, la⟩
  have la : all.val.length = n.val := la
  step as ⟨i2, e2⟩
  unfold release.differences_loop0
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec U64) => x.val.length = m.val * 96 ∧
      ∀ j < 24 * k, x.val[j]! = (a.w.val[j / 24 % 4]!).val[j / 96 * 24 + j % 24]!)
    (fun x => x.val.length = m.val * 96 ∧ ∀ j < m.val * 96, x.val[j]! = (a.w.val[j / 24 % 4]!).val[j / 96 * 24 + j % 24]!)
    _ _ _ (by simp) ⟨by omega, by simp⟩ ?_ ?_) ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    simp only [release.differences_loop0.body, e, bind_tc_ok]
    step as ⟨a1, ea1⟩
    step as ⟨a2, ea2⟩
    step as ⟨a3, ea3⟩
    rw [ew] at ea1 ea3
    step as ⟨s, back, hs, ls, hb⟩
    step as ⟨a4, ea4⟩
    step as ⟨u, eu⟩
    have lu : u.val.length = m.val * 24 := hw.2 _ (eu ▸ List.getElem_mem _)
    step as ⟨a5, ea5⟩
    step as ⟨a6, ea6⟩
    rw [ew] at ea6
    step as ⟨s1, hs1, ls1⟩
    have ls1 : s1.val.length = u.val.length - a6.val := ls1
    have ls : s.val.length = a3.val - a1.val := ls
    step as ⟨s2, hs2, ls2⟩
    · show w.val ≤ s1.val.length; omega
    have ls2 : s2.val.length = w.val := ls2
    step as ⟨s3, hs3⟩
    · show s.val.length = s2.val.length; omega
    refine ⟨_, rfl, by rw [hb]; exact (alloc.vec.Vec.setSlice!_length ..).trans h1, fun j hj => ?_⟩
    rw [hb, hs3, show (x.setSlice! a1.val s2.val).val = x.val.setSlice! a1.val s2.val from Slice.setSlice!_val ..]
    by_cases c : j < 24 * k.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), h2 j c]
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, hs2, hs1, show j / 24 % 4 = a4.val by omega,
        getElem!_pos a.w.val a4.val (by omega), ← eu]
      rw [getElem!_pos u.val _ (by omega), getElem!_pos _ _ (by simp [List.slice]; omega)]
      simp only [List.slice, List.getElem_take, List.getElem_drop]
      congr 1; omega
  · rintro it it' x e ⟨h1, h2⟩
    simp only [release.differences_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun j hj => h2 j (by omega)⟩
  rintro all1 ⟨l1, h1⟩
  step as ⟨i3, e3⟩
  unfold release.differences_loop1
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec U64) => x.val.length = m.val * 96 ∧
      ∀ j, x.val[j]! = if j < k then all1.val[j]! ^^^ v.top.val[j]! else all1.val[j]!)
    (fun x => x.val.length = m.val * 96 ∧ ∀ j, x.val[j]! = if j < 96 then all1.val[j]! ^^^ v.top.val[j]! else all1.val[j]!)
    _ _ _ (by simp) ⟨l1, by simp⟩ ?_ ?_) ?_
  · rintro k it it' x hk e ⟨g1, g2⟩
    simp only [release.differences_loop1.body, e, bind_tc_ok]
    step as ⟨y, ey⟩
    step as ⟨z, back, ez, hb⟩
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simp [hb, g1], fun j => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, NunatakCores.Proof.Bits.get_set _ _ _ (by omega)]
    split
    · rename_i c
      have := g2 k.val
      rw [if_neg (by omega), getElem!_pos x.val _ (by omega)] at this
      rw [if_pos (by omega), c, ez, ey, this, getElem!_pos v.top.val _ (by omega)]
    · rw [g2 j]; exact if_congr (by omega) rfl rfl
  · rintro it it' x e ⟨g1, g2⟩
    simp only [release.differences_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun j => by rw [g2 j, show i3.val = 96 by omega]⟩
  rintro all2 ⟨l2, h2⟩
  simp only [zeroize.Zeroizing.new]
  refine (spec_ok _).2 ⟨l2, fun l hl => ?_⟩
  show lane _ _ all2.val _ = _
  rw [lane_add_plane (m := m.val) (w := 96) (c := 0) (d := 0) (l := all1.val) (v := v.top.val) (by omega) (fun c hc t ht => by
    rw [h2]; split_ifs <;> first | omega | simp_all) (by omega)]
  simp only [pow_zero, one_mul, zero_mul, mul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc := Finset.mem_range.1 hc
  rw [bit_eq, bit_eq, show (64 * (c * 96) + l) / 64 = c * 96 + l / 64 by omega, h1 _ (by omega),
    show (c * 96 + l / 64) / 24 % 4 = l / 1536 by omega, show (c * 96 + l / 64) / 96 * 24 + (c * 96 + l / 64) % 24 = (64 * (c * 24) + l % 1536) / 64 by omega,
    show (64 * (c * 96) + l) % 64 = (64 * (c * 24) + l % 1536) % 64 by omega]

end Refine.Serac.Proof.Release
