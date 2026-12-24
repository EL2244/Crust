import Refine.SeedEngine.Proof.CheckShort.Base
/-! # The products of blocks of groups modulo p -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Short
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

/-- What one product adds to the bound of a sum. -/
abbrev room : ℕ := 26 * 2 ^ 20
theorem row_spec (W : Words64) {B b} {S : ℕ → P26} (sums : alloc.vec.Vec fp.Sum) (y : Array fp.P 8#usize) (m here : Usize) (left : fp.P)
    (w : fp.Padded) (hm : m.val < 8) (h8 : here.val ≤ 8) (hl : sums.val.length = 64) (hs : ∀ n < here.val, IsSumP sums.val[8 * m.val + n]! B (S n))
    (hy : ∀ n < here.val, RedS (y.val[n]!).val) (hf : RedS left.val) (hw : IsPadded w b) (hB : B + room < 2 ^ 32) :
    fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0 ⟨0#usize, here⟩ sums y m left w ⦃ r => r.val.length = 64 ∧ ∀ j,
      if 8 * m.val ≤ j ∧ j < 8 * m.val + here.val then IsSumP r.val[j]! (B + room) (S (j - 8 * m.val) +
        (∑ a ∈ range 26, inP (resS left.val[a]!) * inP (resS (y.val[j - 8 * m.val]!).val[a]!) * genP ^ a) * elP b)
      else r.val[j]! = sums.val[j]! ⦄ := by
  have := umax W
  unfold fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec fp.Sum) => r.val.length = 64 ∧ ∀ j,
    if 8 * m.val ≤ j ∧ j < 8 * m.val + k then IsSumP r.val[j]! (B + room) (S (j - 8 * m.val) +
      (∑ a ∈ range 26, inP (resS left.val[a]!) * inP (resS (y.val[j - 8 * m.val]!).val[a]!) * genP ^ a) * elP b)
    else r.val[j]! = sums.val[j]!) _ _ _ _ (by simp) ⟨hl, fun j => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro n it it' r hn e ⟨lr, hr⟩
    simp only [fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    rw [ei] at e1
    rw [Roots.vmut' r i1 (by omega)]
    simp only [bind_tc_ok, uncurry_apply_pair]
    have old := hr i1.val
    rw [if_neg (by omega)] at old
    refine spec_bind (at_spec y n (by show _ < 8; omega)) fun p ep => spec_bind (each_spec left p hf (ep ▸ hy _ hn)) fun p1 h1 => ?_
    refine spec_bind (fp.Sum.add_product_spec (B := B) (y := S n.val) _ p1 w (by rw [old, e1]; exact hs _ hn) h1.1 hw hB) fun t ht =>
      (spec_ok _).2 ⟨_, rfl, by simpa using lr, fun j => ?_⟩
    rw [alloc.vec.Vec.set_val_eq]
    by_cases c : i1.val = j
    · subst c
      rw [if_pos (by omega), Roots.set_same (by omega), show i1.val - 8 * m.val = n.val by omega, ← ep, ← h1.2]
      exact ht
    · rw [Roots.set_other _ c, if_congr (show 8 * m.val ≤ j ∧ j < 8 * m.val + (n.val + 1) ↔ 8 * m.val ≤ j ∧ j < 8 * m.val + n.val by omega) rfl rfl]
      exact hr j
  · rintro it it' r e hr
    simp only [fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem close_spec {B} {O S : ℕ → P26} (out : alloc.vec.Vec fp.P) (sums : alloc.vec.Vec fp.Sum) (hl : out.val.length = 64)
    (hl' : sums.val.length = 64) (h : ∀ j < 64, IsP26 out.val[j]! (O j) ∧ IsSumP sums.val[j]! B (S j)) :
    fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop2 ⟨0#usize, 64#usize⟩ out sums ⦃ o t => o.val.length = 64 ∧ t.val.length = 64 ∧
      ∀ j < 64, IsP26 o.val[j]! (O j + S j) ∧ IsSumP t.val[j]! 0 0 ⦄ := by
  unfold fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop2
  refine index_loop _ (fun k (r : alloc.vec.Vec fp.P × alloc.vec.Vec fp.Sum) => r.1.val.length = 64 ∧ r.2.val.length = 64 ∧ ∀ j < 64,
    if j < k then IsP26 r.1.val[j]! (O j + S j) ∧ IsSumP r.2.val[j]! 0 0 else IsP26 r.1.val[j]! (O j) ∧ IsSumP r.2.val[j]! B (S j)) _ _ _ _
    (by simp) ⟨hl, hl', by simpa using h⟩ ?_ ?_
  · rintro m it it' ⟨o, t⟩ hm e ⟨lo, lt, h⟩
    have hm : m.val < 64 := hm
    dsimp only at lo lt h
    have := h _ hm
    rw [if_neg (lt_irrefl _)] at this
    simp only [fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop2.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun r => r = o.val[m.val]!) (by rw [Roots.vget o m (by omega)]; exact (spec_ok _).2 rfl) fun _ e0 => ?_
    refine spec_bind (Pₘ := fun r => r = t.val[m.val]!) (by rw [Roots.vget t m (by omega)]; exact (spec_ok _).2 rfl) fun _ e1 => ?_
    subst e0 e1
    refine spec_bind (fp.Sum.reduce_spec _ this.2) fun f hf => spec_bind (fp.P.plus_spec _ f this.1.1 hf.1) fun u hu => ?_
    rw [this.1.2, hf.2] at hu
    rw [Roots.vmut o m (by omega), Roots.vmut t m (by omega)]
    simp only [bind_tc_ok, uncurry_apply_pair]
    refine spec_bind fp.Sum.default_spec fun z hz => (spec_ok _).2 ⟨_, rfl, by simpa using lo, by simpa using lt, fun j hj => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq]
    by_cases c : m.val = j
    · subst c
      rw [if_pos (by omega), Roots.set_same (by omega), Roots.set_same (by omega)]
      exact ⟨hu, hz⟩
    · rw [Roots.set_other _ c, Roots.set_other _ c, if_congr (show j < m.val + 1 ↔ j < m.val by omega) rfl rfl]
      exact h j hj
  · rintro it it' ⟨o, t⟩ e ⟨lo, lt, h⟩
    simp only [fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lo, lt, fun j hj => by have := h j hj; rwa [if_pos (show j < (64#usize).val from hj)] at this⟩
theorem close_eq : fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop3 = fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop2 := rfl

/-- The product of the groups at place i of block m of X and block n of Y. -/
def prodAt (g : check.Groups fp.P) (x : ℕ → List Fs) (m n i : ℕ) : P26 := ∑ a ∈ range 26,
  (leftsP g x).getD (26 * (m * g.size.val + i) + a) 0 * (rightsP g x).getD (26 * (n * g.size.val + i) + a) 0
theorem cross_eq (g : check.Groups fp.P) (x : ℕ → List Fs) (m n : ℕ) :
    ∑ k ∈ range (26 * g.size.val), (leftsP g x).getD (m * (26 * g.size.val) + k) 0 * (rightsP g x).getD (n * (26 * g.size.val) + k) 0 =
      ∑ i ∈ range g.size.val, prodAt g x m n i := by
  rw [congrArg range (Nat.mul_comm 26 _), SeedEngine.Proof.Check.sum_blocks]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  congr 2 <;> ring
theorem term_left {g : check.Groups fp.P} (x : ℕ → List Fs) {m i : ℕ} (n : ℕ) (h : g.entries.val.length ≤ m * g.size.val + i) :
    prodAt g x m n i = 0 := sum_eq_zero fun a ha => by rw [leftsP_getD _ _ (mem_range.1 ha), dif_neg (by omega), zero_mul]
theorem term_right {g : check.Groups fp.P} (x : ℕ → List Fs) {n i : ℕ} (m : ℕ) (h : g.entries.val.length ≤ n * g.size.val + i) :
    prodAt g x m n i = 0 := sum_eq_zero fun a ha => by rw [rightsP_getD _ _ (mem_range.1 ha), dif_neg (by omega), mul_zero]

section Groups
variable (W : Words64) {s x} {g : check.Groups fp.P} (h : GroupsP s g x) {i here : Usize}
  (hh : ∀ m, m < here.val ↔ m * g.size.val + i.val < g.entries.val.length) (h8 : here.val ≤ 8)
include W h hh h8
theorem rights_spec (y : Array fp.P 8#usize) :
    fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop0 ⟨0#usize, here⟩ s g.entries g.size y i ⦃ r => ∀ n < here.val, RedS (r.val[n]!).val ∧
      ∀ a < 26, inP (resS (r.val[n]!).val[a]!) = (rightsP g x).getD (26 * (n * g.size.val + i.val) + a) 0 ⦄ := by
  have := g.entries.property
  unfold fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop0
  refine spec_mono (fill_loop _ (fun n (v : fp.P) => RedS v.val ∧
    ∀ a < 26, inP (resS v.val[a]!) = (rightsP g x).getD (26 * (n * g.size.val + i.val) + a) 0) _ _ y (by simp) h8 ?_ ?_)
    fun r hr n hn => hr.1 n (by simp) hn
  · intro m it it' y _ hm e _ _
    have hm' := (hh _).1 hm
    simp only [fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [e2] at e3
    refine spec_bind (alloc.vec.Vec.index_usize_spec g.entries i3 (by simp; omega)) fun en hen => ?_
    have mem : en ∈ g.entries.val := hen ▸ List.getElem_mem _
    refine spec_bind (right_spec W h mem) fun f hf => spec_bind (Array.update_spec y m f (by simp; omega)) fun z ez =>
      (spec_ok _).2 ⟨f, hf.1, fun a ha => ?_, by rw [ez]⟩
    rw [hf.2 a ha, rightsP_getD _ _ ha, dif_pos hm', hen]
    simp only [e3]
  · intro it it' y e
    simp [fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop0.body, e]
theorem cross_column {B} {S : ℕ → P26} (sums : alloc.vec.Vec fp.Sum) (y : Array fp.P 8#usize) (hl : sums.val.length = 64)
    (ey : ∀ n < here.val, RedS (y.val[n]!).val ∧
      ∀ a < 26, inP (resS (y.val[n]!).val[a]!) = (rightsP g x).getD (26 * (n * g.size.val + i.val) + a) 0)
    (hB : B + room < 2 ^ 32) (h0 : ∀ j < 64, IsSumP sums.val[j]! B (S j)) :
    fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1 ⟨0#usize, here⟩ s g.entries g.weights g.size sums y i here ⦃ r => r.val.length = 64 ∧
      ∀ j < 64, IsSumP r.val[j]! (B + room) (S j + prodAt g x (j / 8) (j % 8) i.val) ⦄ := by
  have := g.entries.property
  unfold fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec fp.Sum) => r.val.length = 64 ∧ ∀ j < 64,
    if j / 8 < k then IsSumP r.val[j]! (B + room) (S j + prodAt g x (j / 8) (j % 8) i.val) else IsSumP r.val[j]! B (S j))
    _ _ _ _ (by simp) ⟨hl, by simpa using h0⟩ ?_ ?_
  · rintro m it it' t hm e ⟨lt, hr⟩
    have hm' := (hh _).1 hm
    simp only [fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [e2] at e3
    refine spec_bind (alloc.vec.Vec.index_usize_spec g.entries i3 (by simp; omega)) fun en hen => ?_
    have mem : en ∈ g.entries.val := hen ▸ List.getElem_mem _
    refine spec_bind (left_spec W h mem) fun l hl => spec_bind (vec_is (self_are h.weights) en.weight (h.entries en mem).1) fun f hf => ?_
    refine spec_bind (fp.P.padded_spec f hf.1) fun w hw => ?_
    refine spec_bind (row_spec W (B := B) (S := fun n => S (8 * m.val + n)) t y m here l w (by omega) h8 lt (fun n hn => ?_)
      (fun n hn => (ey n hn).1) hl.1 hw hB) fun v ⟨lv, hv⟩ => (spec_ok _).2 ⟨_, rfl, lv, fun j hj => ?_⟩
    · have := hr (8 * m.val + n) (by omega)
      rwa [if_neg (by omega)] at this
    · have new := hv j
      have old := hr j hj
      by_cases c : 8 * m.val ≤ j ∧ j < 8 * m.val + here.val
      · rw [if_pos c, show 8 * m.val + (j - 8 * m.val) = j by omega, hf.2, sum_mul] at new
        rw [if_pos (by omega), show j / 8 = m.val by omega, show j % 8 = j - 8 * m.val by omega, prodAt, sum_congr rfl fun a ha => ?_]
        · exact new
        · have ha := mem_range.1 ha
          rw [leftsP_getD _ _ ha, dif_pos hm', ← (ey _ (by omega)).2 a ha, hl.2 a ha, hen]
          simp only [e3]
          ring
      · rw [if_neg c] at new
        rw [new]
        by_cases c' : j / 8 = m.val
        · rw [if_neg (by omega)] at old
          rw [if_pos (by omega), term_right _ _ (by have := (hh (j % 8)).not.1 (by omega); omega), add_zero]
          exact old.mono (by omega)
        · rwa [if_congr (show j / 8 < m.val + 1 ↔ j / 8 < m.val by omega) rfl rfl]
  · rintro it it' t e ⟨lt, hr⟩
    simp only [fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, lt, fun j hj => ?_⟩
    have := hr j hj
    split at this
    · exact this
    · rw [term_left _ _ (by have := (hh (j / 8)).not.1 ‹_›; omega), add_zero]
      exact this.mono (by omega)
end Groups

theorem crossP (W : Words64) (P : Plan) {s x} {g : check.Groups fp.P} (h : GroupsP s g x) :
    fp.P.Insts.Seed_engineCheckBig.cross P s g ⦃ r => ArePs r.val ((List.range 64).map fun j => ∑ k ∈ range (26 * g.size.val),
      (leftsP g x).getD (j / 8 * (26 * g.size.val) + k) 0 * (rightsP g x).getD (j % 8 * (26 * g.size.val) + k) 0) ⦄ := by
  have n0 : 0 < g.entries.val.length := List.length_pos_iff.2 h.size.2.2
  have es := h.size.1
  have s0 : 0 < g.size.val := es ▸ upto_pos n0 (by omega)
  have s1 : g.size.val ≤ g.entries.val.length := es ▸ upto_le _ (by omega)
  have s8 : g.entries.val.length ≤ 8 * g.size.val := es ▸ le_mul_upto _ (by omega)
  have terms : fp.TERMS.val = 128 := by unfold fp.TERMS; rfl
  unfold fp.P.Insts.Seed_engineCheckBig.cross fp.P.Insts.Seed_engineCheckBig.cross_loop0
  refine spec_bind (fromElem_spec _ _ rfl _) fun out eo => spec_bind fp.Sum.default_spec fun z hz =>
    spec_bind (fromElem_spec _ _ rfl _) fun sums ez => ?_
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec fp.P × alloc.vec.Vec fp.Sum × Array fp.P 8#usize) =>
      r.1.val.length = 64 ∧ r.2.1.val.length = 64 ∧ ∃ O S : ℕ → P26, ∀ j < 64,
      IsP26 r.1.val[j]! (O j) ∧ IsSumP r.2.1.val[j]! (k % 128 * room) (S j) ∧ (k = g.size.val → S j = 0) ∧
        O j + S j = ∑ i ∈ range k, prodAt g x (j / 8) (j % 8) i)
    (fun r => r.1.val.length = 64 ∧ ∀ j < 64, IsP26 r.1.val[j]! (∑ i ∈ range g.size.val, prodAt g x (j / 8) (j % 8) i)) _ _ _ (by simp)
    ⟨by simp [eo], by simp [ez], 0, 0, fun j hj => ⟨?a, ?b, fun _ => rfl, by simp⟩⟩ ?c ?d) ?e
  case a => rw [eo, getElem!_pos _ _ (by simpa using hj), List.getElem_replicate]; exact isP26_zero
  case b => rw [ez, getElem!_pos _ _ (by simpa using hj), List.getElem_replicate]; simpa using hz
  case c =>
    rintro i it it' ⟨o, t, y⟩ hi e ⟨lo, lt, O, S, hr⟩
    dsimp only at lo lt hr
    have := g.entries.property
    have lv : g.entries.len.val = g.entries.val.length := by simp
    simp only [fp.P.Insts.Seed_engineCheckBig.cross_loop0.body, e, bind_tc_ok]
    step as ⟨i3, e3⟩
    step as ⟨here, eh⟩
    have hh : ∀ m, m < here.val ↔ m * g.size.val + i.val < g.entries.val.length := fun m => by
      rw [eh, e3, lv]; exact (Products.lt_here s0).trans (by omega)
    have h8 : here.val ≤ 8 := by have := (hh 8).not.2 (by omega); omega
    refine spec_bind (rights_spec W h hh h8 y) fun y1 ey => ?_
    have bound : i.val % 128 * room + room < 2 ^ 32 := by unfold room; omega
    refine spec_bind (cross_column W h hh h8 t y1 lt ey bound fun j hj => (hr j hj).2.1) fun t1 ⟨l1, ht⟩ => ?_
    have closed : fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop2 ⟨0#usize, 64#usize⟩ o t1 ⦃ o' t' =>
        o'.val.length = 64 ∧ t'.val.length = 64 ∧ ∃ O S : ℕ → P26, ∀ j < 64,
        IsP26 o'.val[j]! (O j) ∧ IsSumP t'.val[j]! ((i.val + 1) % 128 * room) (S j) ∧ (i.val + 1 = g.size.val → S j = 0) ∧
          O j + S j = ∑ i ∈ range (i.val + 1), prodAt g x (j / 8) (j % 8) i ⦄ := by
      refine spec_mono (close_spec o t1 lo l1 fun j hj => ⟨(hr j hj).1, ht j hj⟩) ?_
      rintro ⟨o', t'⟩ ⟨l', l'', h'⟩
      exact ⟨l', l'', _, 0, fun j hj => ⟨(h' j hj).1, (h' j hj).2.mono (Nat.zero_le _), fun _ => rfl,
        by rw [sum_range_succ, ← (hr j hj).2.2.2, Pi.zero_apply, add_zero, add_assoc]⟩⟩
    step as ⟨i4, e4⟩
    step as ⟨i6, e6⟩
    split <;> rename_i c
    · refine spec_bind closed ?_
      rintro ⟨o', t'⟩ h'
      exact (spec_ok _).2 ⟨_, rfl, h'⟩
    · have c : ¬ (i.val + 1) % 128 = 0 := fun k => c (by rw [UScalar.eq_equiv, e6, e4, terms, k]; rfl)
      step as ⟨i7, e7⟩
      split <;> rename_i c'
      · rw [close_eq]
        refine spec_bind closed ?_
        rintro ⟨o', t'⟩ h'
        exact (spec_ok _).2 ⟨_, rfl, h'⟩
      · have c' : i.val + 1 ≠ g.size.val := fun k => c' (by rw [UScalar.eq_equiv, e7, k])
        refine (spec_ok _).2 ⟨_, rfl, lo, l1, O, _, fun j hj => ⟨(hr j hj).1, (ht j hj).mono ?_, fun k => absurd k c',
          by rw [sum_range_succ, ← (hr j hj).2.2.2, add_assoc]⟩⟩
        rw [show (i.val + 1) % 128 = i.val % 128 + 1 by omega, Nat.succ_mul]
  case d =>
    rintro it it' ⟨o, t, y⟩ e ⟨lo, -, O, S, hr⟩
    simp only [fp.P.Insts.Seed_engineCheckBig.cross_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, lo, fun j hj => ?_⟩
    rw [← (hr j hj).2.2.2, (hr j hj).2.2.1 rfl, add_zero]; exact (hr j hj).1
  case e =>
    rintro ⟨o, t, y⟩ ⟨lo, ho⟩
    dsimp only at lo ho
    obtain ⟨_, e1⟩ := wipe_ok _ blank_P y
    obtain ⟨_, e2⟩ := wipe_vec _ blank_sum t
    simp only [uncurry_apply_pair, e1, e2, bind_tc_ok, spec_ok]
    refine ⟨fun a ha => ?_, ext_getD (by simp [elsP, lo]) fun j hj => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have := (ho j (by omega)).1
      rwa [getElem!_pos o.val j hj] at this
    · have hj : j < 64 := by simpa [elsP, lo] using hj
      rw [getD_range_map, if_pos hj, cross_eq, elsP_getD _ (by omega), (ho j hj).2]

end Refine.SeedEngine.Batch.Check.Proof.Short
