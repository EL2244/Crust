import Refine.SeedEngine.Proof.Check.ResiduesBase
import Refine.SeedEngine.Proof.Roots.Base
import SeedEngine.Proof.CheckLevel
/-! # The products of blocks of groups in F -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

namespace Products
/-- A range of an array, read and written. -/
theorem range_mut {T : Type} [Inhabited T] {N : Usize} (u : Array T N) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice T)) u ⟨a, b⟩ ⦃ s back =>
      s.val.length = b.val - a.val ∧ (∀ j < b.val - a.val, s.val[j]! = u.val[a.val + j]!) ∧
      ∀ s' : Slice T, s'.val.length = b.val - a.val →
        ∀ j, (back s').val[j]! = if a.val ≤ j ∧ j < b.val then s'.val[j - a.val]! else u.val[j]! ⦄ := by
  unfold core.array.Array.index_mut
  have lu : u.val.length = N.val := u.property
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ u.to_slice hab (by simpa using hb)) ?_
  rintro ⟨s, back⟩ ⟨e, l, eb⟩
  have e : s.val = u.val.slice a.val b.val := by simpa using e
  refine (spec_ok _).2 ⟨l, fun j hj => by rw [e]; simp_lists, fun s' ls j => ?_⟩
  have : (u.from_slice (back s')).val = u.val.setSlice! a.val s'.val := by simp [eb, Array.from_slice]
  dsimp only
  rw [this]
  split <;> simp_lists
theorem red88 {y : Array U32 88#usize} (h : ∀ j < 88, (y.val[j]!).val < q) : Red y.val := red_of fun j hj => h j (by simpa using hj)

theorem spread_spec (x : Array U32 88#usize) (left : fq.F) :
    fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0 ⟨0#usize, 8#usize⟩ x left ⦃ r => ∀ j < 88, r.val[j]! = left.val[j % 11]! ⦄ := by
  have d := degree_val
  unfold fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0
  refine index_loop _ (fun k (r : Array U32 88#usize × fq.F) => r.2 = left ∧ ∀ j < 11 * k, r.1.val[j]! = left.val[j % 11]!) _ _ _ _
    (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro n it it' ⟨x, l⟩ hn e ⟨rfl, h⟩
    have hn : n.val < 8 := hn
    simp only [fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0.body, e, lift, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [d] at ei e2
    refine spec_bind (range_mut x i i2 (by omega) (by show _ ≤ 88; omega)) ?_
    rintro ⟨s, back⟩ ⟨ls, -, hb⟩
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s _ (by simp; omega)) fun s2 e3 => (spec_ok _).2 ⟨_, rfl, rfl, fun j hj => ?_⟩
    dsimp only at h ⊢
    rw [hb s2 (by rw [e3]; simp; omega), e3]
    split
    · rw [to_slice_val]; congr 1; omega
    · exact h j (by omega)
  · rintro it it' ⟨x, l⟩ e ⟨-, h⟩
    simp only [fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem mul_spec (x y p : Array U32 88#usize) (n : Usize) (hn : n.val = 88) (hx : Red x.val) (hy : Red y.val) :
    fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop1 ⟨0#usize, n⟩ x y p ⦃ r => ∀ j < 88, IsQ r.val[j]! (res x.val[j]! * res y.val[j]!) ⦄ := by
  unfold fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop1
  refine spec_mono (fill_loop _ (fun j v => IsQ v (res x.val[j]! * res y.val[j]!)) _ _ p (by simp) (by simp [hn]) ?_ ?_)
    fun r hr j hj => hr.1 j (by simp) (by omega)
  · intro i it it' z _ hi e _ _
    simp only [fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop1.body, e, bind_tc_ok]
    refine spec_bind (at_spec x i (by show _ < 88; omega)) fun u eu => spec_bind (at_spec y i (by show _ < 88; omega)) fun v ev => ?_
    subst eu ev
    refine spec_bind (mulQ_spec _ _ (isQ_self (red_get hx _)) (isQ_self (red_get hy _))) fun w hw => ?_
    exact spec_bind (Array.update_spec z i w (by simp; omega)) fun _ e => (spec_ok _).2 ⟨w, hw, by rw [e]⟩
  · intro it it' z e
    simp [fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop1.body, e]
theorem rows_spec (W : Words64) (p : Array U32 88#usize) (rows : Array fq.F 8#usize) (hp : Red p.val) :
    fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop2 ⟨0#usize, 8#usize⟩ p rows ⦃ r => ∀ n < 8, Grp r.val[n]! (p.val.map res) n ⦄ := by
  unfold fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop2
  refine spec_mono (fill_loop _ (fun n v => Grp v (p.val.map res) n) _ _ rows (by simp) (by simp) ?_ ?_)
    fun r hr j hj => hr.1 j (by simp) hj
  · intro i it it' z _ hi e _ _
    have hi : i.val < 8 := hi
    simp only [fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop2.body, e, lift, bind_tc_ok]
    refine spec_bind (group_spec W p.to_slice i (by simpa using hp) (by simp; omega) (by simp)) fun w hw => ?_
    exact spec_bind (Array.update_spec z i w (by simp; omega)) fun _ e => (spec_ok _).2 ⟨w, by simpa using hw, by rw [e]⟩
  · intro it it' z e
    simp [fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop2.body, e]
/-- What one product adds to the bound of a sum. -/
abbrev room : ℕ := 11 * 2 ^ 47
theorem add_row_spec {B b} {z : ℕ → F} (sums : Slice fq.Sum) (rows : Array fq.F 8#usize) (w : fq.Wrapped) (hl : sums.val.length ≤ 8)
    (hs : ∀ n < sums.val.length, IsSum sums.val[n]! B (z n)) (hr : ∀ n < 8, Red (rows.val[n]!).val) (hw : IsWrapped w b)
    (hB : B + room < 2 ^ 64) : check.residues.add_row sums rows w ⦃ r => r.val.length = sums.val.length ∧
      ∀ n < sums.val.length, IsSum r.val[n]! (B + room) (z n + elF rows.val[n]! * elF b) ⦄ := by
  unfold check.residues.add_row check.residues.add_row_loop
  refine Gaps.slice_loop _ (fun n v => n < sums.val.length → IsSum v (B + room) (z n + elF rows.val[n]! * elF b)) sums ?_ ?_ |>
    fun h => spec_mono h fun r hr => ⟨hr.1, fun n hn => hr.2 n hn hn⟩
  · intro i it it' x hi e lx ex
    simp only [check.residues.add_row_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_mut_usize_spec x i (by simp; omega)) ?_
    rintro ⟨s, back⟩ ⟨es, eb⟩
    have es : s = sums.val[i.val]! := by rw [es, ← ex, getElem!_pos]
    refine spec_bind (at_spec rows i (by show _ < 8; omega)) fun f ef => ?_
    refine spec_bind (add_productF_spec s f w (es ▸ hs _ hi) (ef ▸ hr _ (by omega)) hw hB) fun t ht => ?_
    exact (spec_ok _).2 ⟨t, fun _ => ef ▸ ht, by rw [eb]⟩
  · intro it it' x e
    simp [check.residues.add_row_loop.body, e]
theorem close_spec {B} {O S : ℕ → F} (out : alloc.vec.Vec fq.F) (sums : Array fq.Sum 64#usize) (hl : out.val.length = 64)
    (h : ∀ j < 64, IsF out.val[j]! (O j) ∧ IsSum sums.val[j]! B (S j)) :
    fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop2 ⟨0#usize, 64#usize⟩ out sums ⦃ o t => o.val.length = 64 ∧
      ∀ j < 64, IsF o.val[j]! (O j + S j) ∧ IsSum t.val[j]! 0 0 ⦄ := by
  unfold fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop2
  refine index_loop _ (fun k (r : alloc.vec.Vec fq.F × Array fq.Sum 64#usize) => r.1.val.length = 64 ∧ ∀ j < 64,
    if j < k then IsF r.1.val[j]! (O j + S j) ∧ IsSum r.2.val[j]! 0 0 else IsF r.1.val[j]! (O j) ∧ IsSum r.2.val[j]! B (S j)) _ _ _ _
    (by simp) ⟨hl, by simpa using h⟩ ?_ ?_
  · rintro m it it' ⟨o, t⟩ hm e ⟨lo, h⟩
    have hm : m.val < 64 := hm
    dsimp only at lo h
    have := h _ hm
    rw [if_neg (lt_irrefl _)] at this
    simp only [fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop2.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun r => r = o.val[m.val]!) (by rw [Roots.vget o m (by omega)]; exact (spec_ok _).2 rfl) fun _ e0 => ?_
    subst e0
    refine spec_bind (at_spec t m hm) fun s es => spec_bind (reduceF_spec s (es ▸ this.2)) fun f hf =>
      spec_bind (plusF_spec _ f this.1.1 hf.1) fun u hu => ?_
    rw [this.1.2, hf.2] at hu
    rw [Roots.vmut o m (by omega)]
    simp only [bind_tc_ok, uncurry_apply_pair]
    refine spec_bind defaultSum_spec fun z hz => spec_bind (Array.update_spec t m z (by simpa using hm)) fun t' et =>
      (spec_ok _).2 ⟨_, rfl, by simpa using lo, fun j hj => ?_⟩
    subst et
    simp only [alloc.vec.Vec.set_val_eq, Array.set_val_eq]
    by_cases c : m.val = j
    · subst c
      rw [if_pos (by omega), Roots.set_same (by omega), Roots.set_same (by simpa using hm)]
      exact ⟨hu, hz⟩
    · rw [Roots.set_other _ c, Roots.set_other _ c, if_congr (show j < m.val + 1 ↔ j < m.val by omega) rfl rfl]
      exact h j hj
  · rintro it it' ⟨o, t⟩ e ⟨lo, h⟩
    simp only [fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lo, fun j hj => by have := h j hj; rwa [if_pos (show j < (64#usize).val from hj)] at this⟩
theorem close_eq : fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop3 = fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop2 := rfl

/-- The product of the groups at place i of block m of X and block n of Y. -/
def prodAt (g : check.Groups fq.F) (x : ℕ → Vec) (m n i : ℕ) : F := ∑ a ∈ range 11,
  (leftLanes checkF elF g x).getD (11 * (m * g.size.val + i) + a) 0 * (rightLanes checkF g x).getD (11 * (n * g.size.val + i) + a) 0
theorem cross_eq (g : check.Groups fq.F) (x : ℕ → Vec) (m n : ℕ) :
    cross (leftLanes checkF elF g x) (rightLanes checkF g x) (checkF.pack * g.size.val) m n = ∑ i ∈ range g.size.val, prodAt g x m n i := by
  show ∑ k ∈ range (11 * g.size.val), _ = _
  rw [Nat.mul_comm 11, SeedEngine.Proof.Check.sum_blocks]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  congr 2 <;> (show _ * (11 * _) + _ = _; ring)
theorem term_left {g : check.Groups fq.F} (x : ℕ → Vec) {m i : ℕ} (n : ℕ) (h : g.entries.val.length ≤ m * g.size.val + i) :
    prodAt g x m n i = 0 := sum_eq_zero fun a ha => by rw [leftLanes_getD _ _ (mem_range.1 ha), dif_neg (by omega), zero_mul]
theorem term_right {g : check.Groups fq.F} (x : ℕ → Vec) {n i : ℕ} (m : ℕ) (h : g.entries.val.length ≤ n * g.size.val + i) :
    prodAt g x m n i = 0 := sum_eq_zero fun a ha => by rw [rightLanes_getD _ _ (mem_range.1 ha), dif_neg (by omega), mul_zero]
theorem lt_here {n s i m : ℕ} (hs : 0 < s) : m < upto (n - i) s ↔ m * s < n - i := by
  have h1 := le_mul_upto (n - i) hs
  have h2 := mul_upto_lt (n - i) hs
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : s * (m + 1) ≤ s * upto (n - i) s := Nat.mul_le_mul_left _ h
    rw [Nat.mul_succ, Nat.mul_comm s m] at this; omega
  · exact Nat.lt_of_mul_lt_mul_left (a := s) (by rw [Nat.mul_comm s m]; omega)

section Groups
variable (W : Words64) {P : Plan} {s x} (hP : Check.All.Base P) (hs : Stands P s x) {g : check.Groups fq.F}
  (h : Ready checkF (fun a => Red a.val) P x g) {i here : Usize} (hh : ∀ m, m < here.val ↔ m * g.size.val + i.val < g.entries.val.length)
  (h8 : here.val ≤ 8)
include W hP hs h hh h8
theorem rights_spec (y : Array U32 88#usize) (hy : Red y.val) :
    fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop0 ⟨0#usize, here⟩ s g.entries g.size y i ⦃ r => Red r.val ∧ ∀ n < here.val, ∀ a < 11,
      inF (res r.val[11 * n + a]!) = (rightLanes checkF g x.points).getD (11 * (n * g.size.val + i.val) + a) 0 ⦄ := by
  have d := degree_val
  have := g.entries.property
  unfold fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop0
  refine index_loop _ (fun k (r : Array U32 88#usize) => Red r.val ∧ ∀ n < k, ∀ a < 11,
    inF (res r.val[11 * n + a]!) = (rightLanes checkF g x.points).getD (11 * (n * g.size.val + i.val) + a) 0) _ _ _ _ (by simp)
    ⟨hy, by simp⟩ ?_ ?_
  · rintro m it it' y hm e ⟨hy, hr⟩
    have hm' := (hh _).1 hm
    simp only [fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop0.body, e, lift, bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [e2] at e3
    refine spec_bind (alloc.vec.Vec.index_usize_spec g.entries i3 (by simp; omega)) fun en hen => ?_
    have mem : en ∈ g.entries.val := hen ▸ List.getElem_mem _
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    rw [d] at e4 e6
    refine spec_bind (range_mut y i4 i6 (by omega) (by show _ ≤ 88; omega)) ?_
    rintro ⟨t, back⟩ ⟨lt, -, hb⟩
    refine spec_bind (lanes_spec W hP hs en.right en.group (h.grouped.entries en mem).2.1 (h.there en mem).2) fun f hf => ?_
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ t _ (by simp; omega)) fun s2 e7 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have hb := hb s2 (by rw [e7]; simp; omega)
    simp only [e7, to_slice_val] at hb ⊢
    refine ⟨red88 fun j _ => ?_, fun n hn a ha => ?_⟩
    · rw [hb]; split
      exacts [red_get hf.1 _, red_get hy _]
    · rw [hb]; split
      · obtain rfl : n = m.val := by omega
        rw [show 11 * m.val + a - i4.val = a by omega, hf.2 a ha, rightLanes_getD _ _ ha, dif_pos hm', hen]
        simp only [e3]
      · exact hr n (by omega) a ha
  · rintro it it' y e hr
    simp only [fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem cross_column {B} {S : ℕ → F} (sums : Array fq.Sum 64#usize) (u y p : Array U32 88#usize) (rows : Array fq.F 8#usize)
    (hy : Red y.val) (ey : ∀ n < here.val, ∀ a < 11,
      inF (res y.val[11 * n + a]!) = (rightLanes checkF g x.points).getD (11 * (n * g.size.val + i.val) + a) 0)
    (hB : B + room < 2 ^ 64) (h0 : ∀ j < 64, IsSum sums.val[j]! B (S j)) :
    fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1 ⟨0#usize, here⟩ s g.entries g.weights g.size sums u y p rows i here ⦃ r =>
      ∀ j < 64, IsSum r.1.val[j]! (B + room) (S j + prodAt g x.points (j / 8) (j % 8) i.val) ⦄ := by
  have d := degree_val
  have := g.entries.property
  unfold fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1
  refine index_loop _ (fun k (r : Array fq.Sum 64#usize × Array U32 88#usize × Array U32 88#usize × Array fq.F 8#usize) => ∀ j < 64,
    if j / 8 < k then IsSum r.1.val[j]! (B + room) (S j + prodAt g x.points (j / 8) (j % 8) i.val) else IsSum r.1.val[j]! B (S j))
    _ _ _ _ (by simp) (by simpa using h0) ?_ ?_
  · rintro m it it' ⟨t, u, p, rows⟩ hm e hr
    dsimp only at hr
    have hm' := (hh _).1 hm
    simp only [fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [e2] at e3
    refine spec_bind (alloc.vec.Vec.index_usize_spec g.entries i3 (by simp; omega)) fun en hen => ?_
    have mem : en ∈ g.entries.val := hen ▸ List.getElem_mem _
    refine spec_bind (lanes_spec W hP hs en.left en.group (h.grouped.entries en mem).1 (h.there en mem).1) fun l hl => ?_
    refine spec_bind (vec_is (are_self (el := elF) h.grouped.weights) en.weight (h.grouped.entries en mem).2.2) fun f hf => ?_
    refine spec_bind (wrapped_spec f hf.1) fun w hw => spec_bind (spread_spec u l) fun u1 hu => ?_
    step as ⟨i4, e4⟩
    refine spec_bind (mul_spec u1 y p i4 (by rw [e4, d]) (red88 fun j hj => hu j hj ▸ red_get hl.1 _) hy) fun p1 hp => ?_
    refine spec_bind (rows_spec W p1 rows (red88 fun j hj => (hp j hj).1)) fun r1 hr1 => ?_
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    refine spec_bind (range_mut t i5 i7 (by omega) (by show _ ≤ 64; omega)) ?_
    rintro ⟨v, back⟩ ⟨lv, ev, hb⟩
    refine spec_bind (add_row_spec (B := B) (z := fun n => S (i5.val + n)) v r1 w (by omega) (fun n hn => ?_) (fun n hn => (hr1 n hn).1) hw hB)
      fun v1 ⟨l1, h1⟩ => (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    · have := hr (i5.val + n) (by omega)
      rwa [if_neg (by omega), ← ev n (by omega)] at this
    · dsimp only
      rw [hb v1 (by omega)]
      have old := hr j hj
      by_cases c : i5.val ≤ j ∧ j < i7.val
      · have := h1 (j - i5.val) (by omega)
        rw [if_pos c, if_pos (by omega), show j / 8 = m.val by omega, show j % 8 = j - i5.val by omega]
        rw [show i5.val + (j - i5.val) = j by omega, (hr1 _ (by omega)).el, hf.2, sum_mul] at this
        rw [prodAt, sum_congr rfl fun a ha => ?_]
        · exact this
        · have ha := mem_range.1 ha
          have k : 11 * (j - i5.val) + a < 88 := by omega
          rw [leftLanes_getD _ _ ha, dif_pos hm', ← ey _ (by omega) a ha, List.getD_eq_getElem (p1.val.map res) _ (by simpa using k),
            List.getElem_map, ← getElem!_pos p1.val (11 * (j - i5.val) + a) (by simpa using k), (hp _ k).2, hu _ k, show (11 * (j - i5.val) + a) % 11 = a by omega, hl.2 a ha, inF_mul, hen]
          simp only [e3]
          ring
      · rw [if_neg c]
        by_cases c' : j / 8 = m.val
        · rw [if_neg (by omega)] at old
          rw [if_pos (by omega), term_right _ _ (by have := (hh (j % 8)).not.1 (by omega); omega), add_zero]
          exact old.mono (by omega)
        · rwa [if_congr (show j / 8 < m.val + 1 ↔ j / 8 < m.val by omega) rfl rfl]
  · rintro it it' ⟨t, u, p, rows⟩ e hr
    simp only [fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    have := hr j hj
    split at this
    · exact this
    · rw [term_left _ _ (by have := (hh (j / 8)).not.1 ‹_›; omega), add_zero]
      exact this.mono (by omega)
end Groups
end Products
open Products

theorem crossF (W : Words64) {P : Plan} {s x} (hP : Check.All.Base P) (hs : Stands P s x) (g : check.Groups fq.F)
    (h : Ready checkF (fun a => Red a.val) P x g) :
    fq.F.Insts.Seed_engineCheckBig.cross P s g ⦃ r => r.val.length = 64 ∧ (∀ a ∈ r.val, Red a.val) ∧
      ∀ m < 8, ∀ n < 8, (r.val.map elF).getD (m * 8 + n) 0 =
        cross (leftLanes checkF elF g x.points) (rightLanes checkF g x.points) (checkF.pack * g.size.val) m n ⦄ := by
  have n0 : 0 < g.entries.val.length := List.length_pos_iff.2 h.some
  have es := h.grouped.size.1
  have s0 : 0 < g.size.val := es ▸ upto_pos n0 (by omega)
  have s1 : g.size.val ≤ g.entries.val.length := es ▸ upto_le _ (by omega)
  have s8 : g.entries.val.length ≤ 8 * g.size.val := es ▸ le_mul_upto _ (by omega)
  have room13 : check.residues.ROOM ⦃ r => r.val = 8192 ⦄ := by
    unfold check.residues.ROOM
    step
    all_goals simp_all [Usize.size, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]
  unfold fq.F.Insts.Seed_engineCheckBig.cross fq.F.Insts.Seed_engineCheckBig.cross_loop0
  refine spec_bind (fromElem_spec _ _ rfl _) fun out eo => spec_bind defaultSum_spec fun z hz => ?_
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec fq.F × Array fq.Sum 64#usize × Array U32 88#usize × Array U32 88#usize ×
      Array U32 88#usize × Array fq.F 8#usize) => r.1.val.length = 64 ∧ Red r.2.2.2.1.val ∧ ∃ O S : ℕ → F, ∀ j < 64,
      IsF r.1.val[j]! (O j) ∧ IsSum r.2.1.val[j]! (k % 8192 * room) (S j) ∧ (k = g.size.val → S j = 0) ∧
        O j + S j = ∑ i ∈ range k, prodAt g x.points (j / 8) (j % 8) i)
    (fun r => r.1.val.length = 64 ∧ ∀ j < 64, IsF r.1.val[j]! (∑ i ∈ range g.size.val, prodAt g x.points (j / 8) (j % 8) i)) _ _ _ (by simp)
    ⟨by simp [eo], red88 fun j _ => by rw [Array.repeat_val, replicate_zero rfl]; decide, 0, 0, fun j hj => ⟨?a, ?b, fun _ => rfl, by simp⟩⟩
    ?c ?d) ?e
  case a => rw [eo, getElem!_pos _ _ (by simpa using hj), List.getElem_replicate]; exact isF_zero
  case b => rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hj), List.getElem_replicate]; simpa using hz
  case c =>
    rintro i it it' ⟨o, t, u, y, p, rows⟩ hi e ⟨lo, hy, O, S, hr⟩
    dsimp only at lo hy hr
    have := g.entries.property
    have lv : g.entries.len.val = g.entries.val.length := by simp
    simp only [fq.F.Insts.Seed_engineCheckBig.cross_loop0.body, e, bind_tc_ok]
    step as ⟨i3, e3⟩
    step as ⟨here, eh⟩
    have hh : ∀ m, m < here.val ↔ m * g.size.val + i.val < g.entries.val.length := fun m => by
      rw [eh, e3, lv]; exact (lt_here s0).trans (by omega)
    have h8 : here.val ≤ 8 := by have := (hh 8).not.2 (by omega); omega
    refine spec_bind (rights_spec W hP hs h hh h8 y hy) fun y1 ⟨hy1, ey⟩ => ?_
    have bound : i.val % 8192 * room + room < 2 ^ 64 := by unfold room; omega
    refine spec_bind (cross_column W hP hs h hh h8 t u y1 p rows hy1 ey bound fun j hj => (hr j hj).2.1) ?_
    rintro ⟨t1, u1, p1, r1⟩ ht
    dsimp only at ht
    have closed : fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop2 ⟨0#usize, 64#usize⟩ o t1 ⦃ o' t' => o'.val.length = 64 ∧ Red y1.val ∧ ∃ O S : ℕ → F, ∀ j < 64,
        IsF o'.val[j]! (O j) ∧ IsSum t'.val[j]! ((i.val + 1) % 8192 * room) (S j) ∧ (i.val + 1 = g.size.val → S j = 0) ∧
          O j + S j = ∑ i ∈ range (i.val + 1), prodAt g x.points (j / 8) (j % 8) i ⦄ := by
      refine spec_mono (close_spec o t1 lo fun j hj => ⟨(hr j hj).1, ht j hj⟩) ?_
      rintro ⟨o', t'⟩ ⟨l', h'⟩
      exact ⟨l', hy1, _, 0, fun j hj => ⟨(h' j hj).1, (h' j hj).2.mono (Nat.zero_le _), fun _ => rfl,
        by rw [sum_range_succ, ← (hr j hj).2.2.2, Pi.zero_apply, add_zero, add_assoc]⟩⟩
    step as ⟨i4, e4⟩
    refine spec_bind room13 fun i5 e5 => ?_
    step as ⟨i6, e6⟩
    split <;> rename_i c
    · refine spec_bind closed ?_
      rintro ⟨o', t'⟩ h'
      exact (spec_ok _).2 ⟨_, rfl, h'⟩
    · have c : ¬ (i.val + 1) % 8192 = 0 := fun k => c (by rw [UScalar.eq_equiv, e6, e4, e5, k]; rfl)
      step as ⟨i7, e7⟩
      split <;> rename_i c'
      · rw [close_eq]
        refine spec_bind closed ?_
        rintro ⟨o', t'⟩ h'
        exact (spec_ok _).2 ⟨_, rfl, h'⟩
      · have c' : i.val + 1 ≠ g.size.val := fun k => c' (by rw [UScalar.eq_equiv, e7, k])
        refine (spec_ok _).2 ⟨_, rfl, lo, hy1, O, _, fun j hj => ⟨(hr j hj).1, (ht j hj).mono ?_, fun k => absurd k c',
          by rw [sum_range_succ, ← (hr j hj).2.2.2, add_assoc]⟩⟩
        rw [show (i.val + 1) % 8192 = i.val % 8192 + 1 by omega, Nat.succ_mul]
  case d =>
    rintro it it' ⟨o, t, u, y, p, rows⟩ e ⟨lo, -, O, S, hr⟩
    simp only [fq.F.Insts.Seed_engineCheckBig.cross_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, lo, fun j hj => ?_⟩
    rw [← (hr j hj).2.2.2, (hr j hj).2.2.1 rfl, add_zero]; exact (hr j hj).1
  case e =>
    rintro ⟨o, u, y, p, rows⟩ ⟨lo, ho⟩
    dsimp only at lo ho
    obtain ⟨_, e1⟩ := wipe_words u
    obtain ⟨_, e2⟩ := wipe_words y
    obtain ⟨_, e3⟩ := wipe_words p
    obtain ⟨_, e4⟩ := wipe_fs rows
    simp only [uncurry_apply_pair, e1, e2, e3, e4, bind_tc_ok, spec_ok]
    refine ⟨lo, fun a ha => ?_, fun m hm n hn => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have := (ho j (by omega)).1
      rwa [getElem!_pos o.val j hj] at this
    · have := (ho (m * 8 + n) (by omega)).2
      rw [show (m * 8 + n) / 8 = m by omega, show (m * 8 + n) % 8 = n by omega, getElem!_pos o.val _ (by omega)] at this
      rw [cross_eq, ← this, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]

end Refine.SeedEngine.Batch.Check.Proof
