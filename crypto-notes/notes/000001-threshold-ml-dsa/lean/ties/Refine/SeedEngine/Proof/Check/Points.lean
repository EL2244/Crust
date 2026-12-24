import Refine.SeedEngine.Proof.Check.Values
import Refine.SeedEngine.Proof.Check.Facts
/-! # The points of G -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R}
variable {P : Plan} {f : Folds}

/-- The table p gives the same diagonal and the same form as c. -/
def Forms (b : ℕ) (p c : ℕ → ℕ → R) : Prop := (∀ m < b, p m m = c m m) ∧
  ∀ a : ℕ → R, ∑ m ∈ range b, a m * ∑ n ∈ range b, a n * p m n = ∑ m ∈ range b, a m * ∑ n ∈ range b, a n * c m n
def tri (c : ℕ → ℕ → R) (m n : ℕ) : R := if m = n then c m m else if m < n then c m n + c n m else 0
theorem forms_tri (b : ℕ) (c : ℕ → ℕ → R) : Forms b (tri c) c := ⟨fun m _ => if_pos rfl, fun a => sum_pairs a c b⟩
theorem Forms.add {b} {p c p' c' : ℕ → ℕ → R} (h : Forms b p c) (h' : Forms b p' c') :
    Forms b (fun m n => p m n + p' m n) fun m n => c m n + c' m n :=
  ⟨fun m hm => by dsimp only; rw [h.1 m hm, h'.1 m hm], fun a => by simp only [mul_add, sum_add_distrib, h.2 a, h'.2 a]⟩
theorem Forms.congr {b} {p c p' : ℕ → ℕ → R} (h : Forms b p c) (e : ∀ m < b, ∀ n < b, p' m n = p m n) : Forms b p' c :=
  ⟨fun m hm => by rw [e m hm m hm, h.1 m hm], fun a => by
    rw [← h.2 a]
    exact sum_congr rfl fun m hm => congrArg _ (sum_congr rfl fun n hn => by rw [e m (mem_range.1 hm) n (mem_range.1 hn)])⟩
theorem forms_self (b : ℕ) (c : ℕ → ℕ → R) : Forms b c c := ⟨fun _ _ => rfl, fun _ => rfl⟩
theorem gain_paired {old new : List T} {x y b size} (h : Paired good el old new x y b size) {m n} (hm : m < b) (hn : n < b) :
    gain (new.map el) b m n = gain (old.map el) b m n + tri (cross x y size) m n := by
  simp only [gain, tri, h.2.2 m hm m hm, h.2.2 m hm n hn, h.2.2 n hn n hn, pairOf, if_true]
  split
  · rfl
  · split <;> ring
theorem getD_zeros (n i : ℕ) : (List.replicate n (0 : R)).getD i 0 = 0 := by
  by_cases h : i < n <;> simp [List.getD_eq_getElem?_getD, h]
theorem gain_zeros (k b m n : ℕ) : gain (List.replicate k (0 : R)) b m n = 0 := by simp [gain, getD_zeros]

theorem values_of (W : Words64) {B : check.Big T} (h : LevelLaws C good el B) (hP : All.Base P) (hf : All.Blocks C P f) {s x} (hs : Stands P s x)
    {l c σ} (hc : Sides C P f good el l c σ) (hl : l < f.blocks.val.length) (hg : GroupsThere P f x l) (b : Usize) (hb : b.val = blocks f l) :
    check.Side.values B c P s b ⦃ r => Are good el r.val ((σ.main x.points).values C b.val) ⦄ := by
  obtain ⟨b2, b8⟩ := hb ▸ hf.at hl
  obtain ⟨z, hz, zero⟩ := h.whole.zero
  obtain ⟨-, gx, gy, -, gf⟩ := hc.goods
  have h0 : f.blocks.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨-, ex, ey, -, e1, e2⟩ := hc.folded h0 x.points
  have near := hc.near h0 h.pack.2.1 x.points b.val
  have bb : b.val * b.val ≤ 64 := by nlinarith
  unfold check.Side.values
  simp only [hz, bind_tc_ok]
  refine spec_bind (mul_ok W b b (by omega)) fun i ei => spec_bind (fromElem_spec _ z (h.whole.clone z) i) fun p ep => ?_
  refine spec_bind (mul_ok W b b (by omega)) fun i1 ei1 => spec_bind (fromElem_spec _ z (h.whole.clone z) i1) fun sums es => ?_
  have ap : Are good el p.val (List.replicate i.val 0) := ep ▸ are_replicate zero _
  have asm : Are good el sums.val (List.replicate i1.val 0) := es ▸ are_replicate zero _
  have lp : p.val.length = b.val * b.val := by rw [ep, List.length_replicate, ei]
  have ls : sums.val.length = b.val * b.val := by rw [es, List.length_replicate, ei1]
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b1 eb1 => ?_
  refine spec_bind (Pₘ := fun r => r.1.val.length = b.val * b.val ∧ r.2.val.length = b.val * b.val ∧ (∀ a ∈ r.1.val, good a) ∧
    (∀ a ∈ r.2.val, good a) ∧ Forms b.val (fun m n => (r.1.val.map el).getD (m * b.val + n) 0 + gain (r.2.val.map el) b.val m n)
      (cross (σ.main x.points).xs (σ.main x.points).ys ((σ.main x.points).near C b.val))) ?_ ?_
  · rcases hc.cases hf hl with ⟨k1, k2, -⟩ | ⟨k1, k2, -, k3, w⟩ | ⟨k1, k2, -, k3, w, k4⟩
    · simp only [eb1, k2, List.isEmpty_nil, if_true, alloc.vec.Vec.is_empty, k1, bind_tc_ok, spec_ok]
      refine ⟨lp, ls, ap.1, asm.1, (forms_self _ _).congr fun m _ n _ => ?_⟩
      rw [ap.2, asm.2, getD_zeros, gain_zeros, (e1 k2).1]
      simp [cross, leftLanes, k1]
    · have : c.groups.entries.val.isEmpty = false := by simpa using k1
      simp only [eb1, k2, List.isEmpty_nil, if_true, alloc.vec.Vec.is_empty, this, bind_tc_ok, Bool.false_eq_true, if_false]
      refine spec_bind (h.cross P s x hP hs _ (hc.ready hg w k1)) fun v hv => (spec_ok _).2 ?_
      have b8 : b.val = 8 := hb.trans k3
      refine ⟨by rw [b8]; exact hv.1, ls, hv.2.1, asm.1, (forms_self _ _).congr fun m hm n hn => ?_⟩
      dsimp only
      rw [asm.2, gain_zeros, add_zero, near, if_pos k2, (e1 k2).1, (e1 k2).2, b8, hv.2.2 m (b8 ▸ hm) n (b8 ▸ hn), hc.grouped.1.size.1]
    · have k5 : c.first.val ≠ [] := List.ne_nil_of_length_pos (by omega)
      have : c.first.val.isEmpty = false := by simpa using k5
      have b8 : b.val = 8 := hb.trans k3
      simp only [eb1, this, Bool.false_eq_true, if_false, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      refine spec_bind (h.second P s x hP hs _ (hc.ready hg w k1) k4 c.first.deref _ (by simpa using k2) (by simpa using gf)
        (by rw [b8] at ls; exact ls) asm.1) fun v hv => (spec_ok _).2 ?_
      refine ⟨lp, hv.1.trans ls, ap.1, hv.2.1, (forms_tri _ _).congr fun m hm n hn => ?_⟩
      have := gain_paired hv (b8 ▸ hm) (b8 ▸ hn)
      dsimp only
      rw [ap.2, getD_zeros, zero_add, near, if_neg k5, (e2 k5).1, (e2 k5).2, b8]
      refine this.trans ?_
      rw [show sums.slice.val.map el = _ from asm.2, gain_zeros, zero_add]; simp
  rintro ⟨p1, s1⟩ ⟨l1, l2, g1, g2, form⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (core.num.Usize.div_ceil_spec _ b (by omega)) fun far efar => ?_
  have efar : far.val = (σ.main x.points).far b.val := by rw [efar, Parts.far, ex, List.length_map]; simp [upto]
  have : far.val ≤ c.x.val.length := by rw [efar, Parts.far, ex, List.length_map]; exact upto_le _ (by omega)
  have := hc.lengths.2
  rw [h.pairs]
  refine spec_bind (add_pairs_spec W h.whole c.x.deref c.y.deref _ b far (by simpa using gx) (by simpa using gy)
    (by simpa using hc.lengths.1) b8 (by omega) l2 g2) fun s2 h2 => ?_
  refine spec_bind (gains_spec W h.whole b8 (sums := ⟨s2⟩) (are_self h2.2.1) (h2.1.trans l2) p1 (are_self g1) l1) fun p2 hp2 => ?_
  have form2 : Forms b.val (fun m n => (p2.val.map el).getD (m * b.val + n) 0) (both C (σ.main x.points) b.val) :=
    (form.add (forms_tri _ _)).congr fun m hm n hn => by
      rw [(hp2.2.2 m hm n hn).1 trivial]
      have := gain_paired h2 hm hn
      simp only [deref_val, ← ex, ← ey, efar] at this
      exact (congrArg _ this).trans (add_assoc ..).symm
  refine spec_bind (h.whole.wipe_vec _) fun _ _ => spec_bind (mul_ok W _ b (by simp; omega)) fun i4 e4 => ?_
  refine spec_bind (Usize.sub_spec (by simp at e4 ⊢; omega)) fun i5 _ => ?_
  refine spec_bind (diagonal_spec W h.whole b8 (are_self hp2.2.1) hp2.1 (by omega) _ rfl) fun o1 ho1 => ?_
  refine spec_bind (mul_ok W _ b (by simp; omega)) fun i6 e6 => spec_bind (Usize.sub_spec (by simp at e6 ⊢; omega)) fun i7 e7 => ?_
  refine spec_bind (further_spec W h.whole b8 (are_self hp2.2.1) hp2.1 (by omega) o1 ho1 (by simp; omega) _
    (fun a ha => by rw [Array.repeat_val] at ha; exact List.eq_of_mem_replicate ha ▸ zero.1) i7 (by simp at e6 e7; omega)) ?_
  rintro ⟨o2, inner⟩ ho2
  refine spec_bind (h.whole.wipe_vec _) fun _ _ => spec_bind (h.whole.wipe_array _) fun _ _ => (spec_ok _).2 ?_
  refine ⟨ho2.1, ho2.2.trans ?_⟩
  rw [Parts.values, show 2 * b.val - 2 = b.val - 1 + (b.val - 1) by omega, ← List.range'_append_1, List.map_append,
    show 1 + (b.val - 1) = b.val by omega]
  congr 1 <;> refine List.map_congr_left fun m hm => ?_
  · have hm : m < b.val := by have := List.mem_range'_1.1 hm; omega
    rw [part_node h.whole.nodes.1 _ (by omega) hm, ← form2.1 m hm]
  · rw [part_at, ← form2.2, formAt]
theorem values_spec (W : Words64) {B : check.Big T} (h : LevelLaws C good el B) (hP : Plain P) (hf : FoldsOk C P f) {s x} (hs : Stands P s x)
    {l c σ} (hc : Sides C P f good el l c σ) (hl : l < f.blocks.val.length) (hg : GroupsThere P f x l) (b : Usize) (hb : b.val = blocks f l) :
    check.Side.values B c P s b ⦃ r => Are good el r.val ((σ.main x.points).values C b.val) ⦄ :=
  values_of W h hP.base hf.counts.blocks hs hc hl hg b hb

end Refine.SeedEngine.Batch.Check.Proof
