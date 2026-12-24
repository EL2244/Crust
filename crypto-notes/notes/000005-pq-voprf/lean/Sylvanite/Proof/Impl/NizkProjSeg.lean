import Sylvanite.Proof.Impl.NizkProjByte
import Sylvanite.Proof.Impl.NizkVecF
import Sylvanite.Proof.Impl.RingBlocks
import Sylvanite.Gen.NizkProj
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} {z : zq.Zq}

deriving instance Inhabited for nizk_proj.Seg

theorem pj_sub (s : Slice U64) (a b : Usize) {n len f} (hs : IsVec q n s.val f) (hb : b.val = a.val + len)
    (h2 : a.val + len ≤ n) :
    core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } s
      ⦃ r => IsVec q len r.val fun i => f (a.val + i) ⦄ := by
  have hl := hs.len
  step with prange_spec as ⟨r, h1, h3⟩
  have e : b.val - a.val = len := by omega
  rw [e] at h1 h3
  refine ⟨h1, fun i hi => ?_, fun i hi => ?_⟩
  · rw [h3 i (by omega)]; exact hs.bd _ (by omega)
  · unfold vw; rw [h3 i hi]; exact hs.val _ (by omega)

theorem pj_drop (l : List nizk_proj.Seg) {i : ℕ} (hi : i < l.length) : l.drop i = l[i]! :: l.drop (i + 1) := by
  rw [getElem!_pos l i hi, List.drop_eq_getElem_cons hi]

theorem pj_mem (l : List nizk_proj.Seg) {i : ℕ} (hi : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i hi]; exact List.getElem_mem hi

@[step] theorem gather_spec (h : Zq.WF z q) (segs : Slice nizk_proj.Seg) (s : Slice U64) {p : nizk_proj.Proj} {n f}
    (he : segs.val = p.segs.val) (hp : Proj.SegsOk q p n) (hs : IsVec q n s.val f) :
    nizk_proj.gather z segs s ⦃ o => IsVec q p.cols.val o.val (gatherF p.segs.val f) ⦄ := by
  unfold nizk_proj.gather nizk_proj.gather_loop
  have hq := h.lt
  apply loop.spec_decr_nat (fun (x : VecU × Usize) => segs.val.length - x.2.val)
    (fun x => x.1.val.length + ((p.segs.val.drop x.2.val).map (·.len.val)).sum = p.cols.val ∧ Bd q x.1.val ∧
      (∀ j < x.1.val.length, vw q x.1.val j = gatherF p.segs.val f j) ∧
      ∀ j, gatherF p.segs.val f (x.1.val.length + j) = gatherF (p.segs.val.drop x.2.val) f j)
  · rintro ⟨o, i⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold nizk_proj.gather_loop.body
    dsimp only
    split
    · have hi : i.val < p.segs.val.length := by rw [← he]; scalar_tac
      step with idx_spec as ⟨g, hg⟩
      rw [he] at hg
      have hd := pj_drop _ hi
      obtain ⟨b1, b2⟩ := hp.inside _ (pj_mem _ hi)
      rw [← hg] at hd b1 b2
      rw [hd] at h1 h4
      simp only [List.map_cons, List.sum_cons] at h1
      have hn : n ≤ Usize.max := by rw [← hs.len]; exact s.property
      have hc : p.cols.val ≤ Usize.max := by scalar_tac
      step as ⟨i2, hi2⟩
      have := pj_sub s g.off i2 hs hi2 b1
      step with this as ⟨s1, hs1⟩
      have := nvscale_spec h s1 g.weight hs1 (by omega)
      step with this as ⟨v, hv⟩
      have hvl := hv.len
      have := extend_spec o v (by omega)
      step with this as ⟨o1, ho1⟩
      step as ⟨i3, hi3⟩
      have hl : o1.val.length = o.val.length + g.len.val := by rw [ho1]; simp [hvl]
      have gt : ∀ j, o1.val[j]! = if j < o.val.length then o.val[j]! else v.val[j - o.val.length]! := fun j => by
        rw [ho1]; split_ifs <;> simp_lists
      refine ⟨by rw [hi3]; omega, fun j hj => ?_, fun j hj => ?_, fun j => ?_, by rw [he]; omega⟩
      · rw [gt]; split_ifs with c; exacts [h2 j c, hv.bd _ (by omega)]
      · unfold vw; rw [gt]; split_ifs with c
        · exact h3 j c
        · have := h4 (j - o.val.length)
          rw [show o.val.length + (j - o.val.length) = j by omega] at this
          rw [this, gatherF, if_pos (by omega)]
          exact hv.val _ (by omega)
      · rw [hl, add_assoc, h4, gatherF, if_neg (by omega), hi3, Nat.add_sub_cancel_left]
    · have hi : p.segs.val.length ≤ i.val := by rw [← he]; scalar_tac
      rw [List.drop_eq_nil_of_le hi] at h1
      simp only [WP.spec_ok]
      have h1 : o.val.length = p.cols.val := by simpa using h1
      exact ⟨h1, h2, fun j hj => h3 j (by omega)⟩
  · exact ⟨by simpa using hp.total, fun _ h => by simp at h, fun _ h => by simp at h, by simp⟩

theorem pj_add_at (h : Zq.WF z q) (g v : Slice U64) (off : Usize) {n len f} (hl : g.val.length = n) (hb : Bd q g.val)
    (hv : IsVec q len v.val f) (hn : off.val + len ≤ n) :
    nizk_proj.add_at z g off v ⦃ o => o.val.length = n ∧ Bd q o.val ∧ ∀ s : ℕ → ZMod q,
      ∑ i ∈ range n, vw q o.val i * s i =
        ∑ i ∈ range n, vw q g.val i * s i + ∑ j ∈ range len, f j * s (off.val + j) ⦄ := by
  unfold nizk_proj.add_at nizk_proj.add_at_loop
  have hvl := hv.len
  apply loop.spec_decr_nat (fun (x : Slice U64 × Usize) => len - x.2.val)
    (fun x => x.2.val ≤ len ∧ x.1.val.length = n ∧ Bd q x.1.val ∧ ∀ s : ℕ → ZMod q,
      ∑ i ∈ range n, vw q x.1.val i * s i =
        ∑ i ∈ range n, vw q g.val i * s i + ∑ j ∈ range x.2.val, f j * s (off.val + j))
  · rintro ⟨x, i⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold nizk_proj.add_at_loop.body
    dsimp only
    split
    · have hi : i.val < len := by scalar_tac
      have hn' : n ≤ Usize.max := by rw [← hl]; exact g.property
      step as ⟨i2, hi2⟩
      step with idx_spec as ⟨a, ha⟩
      step with idx_spec as ⟨b, hb'⟩
      have ba : a.val < q := ha ▸ h3 _ (by omega)
      have bb : b.val < q := hb' ▸ hv.bd _ (by omega)
      step with add_spec h as ⟨t, ht, ht'⟩
      step with upd_spec as ⟨y, hy⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by simp [hy, h2], hy ▸ h3.set _ ht, fun s => ?_, by omega⟩
      have eb : (b.val : ZMod q) = f i.val := by rw [hb']; exact hv.val _ hi
      have ea : (a.val : ZMod q) = vw q x.val i2.val := by rw [ha]; rfl
      rw [hi1, sum_range_succ, ← add_assoc, ← h4, ← hi2]
      have : ∀ j ∈ range n, vw q y.val j * s j =
          vw q x.val j * s j + if j = i2.val then f i.val * s j else 0 := fun j _ => by
        rw [hy, vw_set _ _ _ (by omega), ht', ea, eb]
        split_ifs with c
        · subst c; ring
        · ring
      rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq', if_pos (mem_range.2 (by omega))]
    · obtain e : i.val = len := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨h2, h3, e ▸ h4⟩
  · exact ⟨by simp, hl, hb, by simp⟩

/-- `scatter` adds the transpose of `gatherF`. -/
@[step] theorem scatter_spec (h : Zq.WF z q) (segs : Slice nizk_proj.Seg) (x g : Slice U64) {p : nizk_proj.Proj} {n f G}
    (he : segs.val = p.segs.val) (hp : Proj.SegsOk q p n) (hx : IsVec q p.cols.val x.val f) (hg : IsVec q n g.val G) :
    nizk_proj.scatter z segs x g ⦃ o => o.val.length = n ∧ Bd q o.val ∧ ∀ s : ℕ → ZMod q,
      ∑ i ∈ range n, vw q o.val i * s i =
        ∑ i ∈ range n, G i * s i + ∑ j ∈ range p.cols.val, f j * gatherF p.segs.val s j ⦄ := by
  unfold nizk_proj.scatter nizk_proj.scatter_loop
  have hq := h.lt
  apply loop.spec_decr_nat (fun (x : Slice U64 × Usize × Usize) => segs.val.length - x.2.2.val)
    (fun x => x.2.1.val + ((p.segs.val.drop x.2.2.val).map (·.len.val)).sum = p.cols.val ∧ x.1.val.length = n ∧
      Bd q x.1.val ∧ ∀ s : ℕ → ZMod q, ∑ i ∈ range n, vw q x.1.val i * s i +
        ∑ j ∈ range (p.cols.val - x.2.1.val), f (x.2.1.val + j) * gatherF (p.segs.val.drop x.2.2.val) s j =
        ∑ i ∈ range n, G i * s i + ∑ j ∈ range p.cols.val, f j * gatherF p.segs.val s j)
  · rintro ⟨y, o, i⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold nizk_proj.scatter_loop.body
    dsimp only
    split
    · have hi : i.val < p.segs.val.length := by rw [← he]; scalar_tac
      step with idx_spec as ⟨c, hc⟩
      rw [he] at hc
      have hd := pj_drop _ hi
      obtain ⟨b1, b2⟩ := hp.inside _ (pj_mem _ hi)
      rw [← hc] at hd b1 b2
      rw [hd] at h1 h4
      simp only [List.map_cons, List.sum_cons] at h1
      have hc : p.cols.val ≤ Usize.max := by scalar_tac
      step as ⟨i2, hi2⟩
      have := pj_sub x o i2 hx hi2 (by omega)
      step with this as ⟨s1, hs1⟩
      have := nvscale_spec h s1 c.weight hs1 (by omega)
      step with this as ⟨v, hv⟩
      have := pj_add_at h y v.deref c.off h2 h3 (by rw [deref_val]; exact hv) b1
      step with this as ⟨g1, a1, a2, a3⟩
      step as ⟨i3, hi3⟩
      refine ⟨by rw [hi3]; omega, a1, a2, fun s => ?_, by rw [he]; omega⟩
      rw [← h4 s, a3, add_assoc, show p.cols.val - o.val = c.len.val + (p.cols.val - i2.val) by omega,
        sum_range_add, hi3, hi2]
      congr 2
      · refine sum_congr rfl fun j hj => ?_
        rw [gatherF, if_pos (mem_range.1 hj)]; ring
      · refine sum_congr rfl fun j _ => ?_
        rw [gatherF, if_neg (by omega), Nat.add_sub_cancel_left, add_assoc]
    · have hi : p.segs.val.length ≤ i.val := by rw [← he]; scalar_tac
      rw [List.drop_eq_nil_of_le hi] at h1 h4
      simp only [WP.spec_ok]
      exact ⟨h2, h3, fun s => by simpa [gatherF] using h4 s⟩
  · refine ⟨by simpa using hp.total, hg.len, hg.bd, fun s => ?_⟩
    simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero, zero_add, List.drop_zero]
    rw [sum_congr rfl fun i hi => by rw [hg.val i (mem_range.1 hi)]]

end Sylvanite.Impl
