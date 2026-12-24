import Refine.Pingo.Proof.Engine.Ext
import Refine.Pingo.Proof.Squares.Words
/-! # Sums of lanes go into planes -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Dr
section
variable {T : Type} [Inhabited T]
theorem set_bang (l : List T) (i j : ℕ) (x : T) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases e : j = i
  · subst e; simp [h]
  · rw [if_neg (Ne.symm e), if_neg e]
theorem vget (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem vmut (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, b, hx, hb⟩
  exact ⟨by rw [hx, getElem!_pos], fun y => by rw [hb]; simp⟩
theorem sget (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem smut (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_mut_usize v i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, b, hx, hb⟩
  exact ⟨by rw [hx, getElem!_pos], fun y => by rw [hb]; simp⟩
theorem rep_bang (n i : ℕ) (x : T) (h : i < n) : (List.replicate n x)[i]! = x := by rw [getElem!_pos _ _ (by simpa using h)]; simp
end
theorem lanes4 : stream.LANES.val = 4 := by simp [stream.LANES]
theorem low_bit {ty} (x y z : UScalar ty) (c : ℕ) (hy : y.val = x.val >>> c) (o : UScalar ty) (ho : o.val = 1) (hz : z.val = (y &&& o).val) :
    z.val = (x.val.testBit c).toNat := by
  rw [hz, UScalar.val_and, hy, ho, Nat.and_one_is_mod, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]

variable (τ : Tower)
/-- Word w of a lane, and bit i of a lane as an element. -/
def cell (s : List Lanes) (w l : ℕ) : ℕ := ((s[w]!).val[l]!).val
def laneE (s : List Lanes) (l i : ℕ) : τ.E := bitE τ (cell s (i / 64) l) (i % 64)
theorem cell_set (s : List Lanes) (w : ℕ) (hw : w < s.length) (k : Usize) (hk : k.val < 4) (x : U64) (w' l : ℕ) :
    cell (s.set w ((s[w]!).set k x)) w' l = if w' = w ∧ l = k.val then x.val else cell s w' l := by
  unfold cell
  rw [set_bang _ _ _ _ hw]
  by_cases e : w' = w
  · subst e; rw [if_pos rfl, Sq.set_get _ _ _ _ (by simpa using hk)]; split_ifs <;> simp_all
  · simp [e]

theorem xor_loop (sums : Slice Lanes) (pl : Slice U64) (n l c : Usize) (hn : n.val = sums.val.length) (hp : pl.val.length = 8 * n.val)
    (hl : l.val < 4) (hc : c.val < 8) : draw.Order.flush_loop0_loop0_loop0 ⟨0#usize, n⟩ sums pl n l c ⦃ r => r.val.length = 8 * n.val ∧
      ∀ i < 64 * n.val, wireAt τ r.val n.val i = wireAt τ pl.val n.val i + laneE τ sums.val l.val i * τ.z ^ c.val ⦄ := by
  unfold draw.Order.flush_loop0_loop0_loop0
  have big := pl.property
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = 8 * n.val ∧ ∀ d < 8, ∀ w < n.val, (r.val[d * n.val + w]!).val =
    if d = c.val ∧ w < k then (pl.val[d * n.val + w]!).val ^^^ cell sums.val w l.val else (pl.val[d * n.val + w]!).val) _ _ _ _ (by simp)
    ⟨hp, by simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    have inside : c.val * n.val + k.val < 8 * n.val := by nlinarith
    simp only [draw.Order.flush_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step with sget sums k (by omega) as ⟨a, ha⟩
    step with Sq.get_spec a l (by simpa using hl) as ⟨x, hx⟩
    step as ⟨i1, g1⟩
    step as ⟨i2, g2⟩
    step with sget r i2 (by omega) as ⟨y, hy⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, h1], fun d hd w hw => ?_⟩
    rw [hs, Slice.set_val_eq, set_bang _ _ _ _ (by omega), g2, g1]
    by_cases q : d * n.val + w = c.val * n.val + k.val
    · have : d = c.val := by
        have a := congrArg (· / n.val) q
        simp only [Nat.mul_comm _ n.val, Nat.mul_add_div (show n.val > 0 by omega), Nat.div_eq_of_lt hw, Nat.div_eq_of_lt hk] at a; omega
      subst this
      have : w = k.val := by omega
      subst this
      rw [if_pos rfl, if_pos ⟨rfl, by omega⟩, UScalar.val_xor, hy, g2, g1, h2 _ hd _ hw, if_neg (by omega), hx, ha]; rfl
    · rw [if_neg q, h2 d hd w hw]
      congr 1
      refine propext ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, ?_⟩⟩
      have := h.1; subst this
      omega
  · rintro it it' r e ⟨h1, h2⟩
    simp only [draw.Order.flush_loop0_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, h1, fun i hi => ?_⟩
    unfold wireAt
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 hc), ← Finset.sum_erase_add (range 8) _ (Finset.mem_range.2 hc), h2 _ hc _ (by omega),
      if_pos ⟨rfl, by omega⟩, bitE_xor, Finset.sum_congr rfl fun d hd => by
        rw [h2 d (by simpa using Finset.mem_of_mem_erase hd) _ (by omega), if_neg fun h => Finset.ne_of_mem_erase hd h.1], laneE]
    ring
theorem planes_loop (sums : Slice Lanes) (pl : Slice U64) (n l : Usize) (phi : U8) (hn : n.val = sums.val.length) (hp : pl.val.length = 8 * n.val)
    (hl : l.val < 4) : draw.Order.flush_loop0_loop0 ⟨0#usize, 8#usize⟩ sums pl n l phi ⦃ r => r.val.length = 8 * n.val ∧
      ∀ i < 64 * n.val, wireAt τ r.val n.val i = wireAt τ pl.val n.val i + τ.byte phi.val * laneE τ sums.val l.val i ⦄ := by
  unfold draw.Order.flush_loop0_loop0
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = 8 * n.val ∧ ∀ i < 64 * n.val, wireAt τ r.val n.val i = wireAt τ pl.val n.val i +
    (∑ c ∈ range k, bitE τ phi.val c * τ.z ^ c) * laneE τ sums.val l.val i) _ _ _ _ (by simp) ⟨hp, by simp⟩ ?_ ?_
  · rintro c it it' r hc e ⟨h1, h2⟩
    have hc : c.val < 8 := by simpa using hc
    simp only [draw.Order.flush_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    have b := low_bit phi x (x &&& 1#u8) c.val hx 1#u8 rfl rfl
    split
    · rename_i q
      have q : bitE τ phi.val c.val = 1 := by rw [bitE, ← b, q]; simp
      step with xor_loop τ sums r n l c hn h1 hl hc as ⟨r', g1, g2⟩
      exact ⟨_, rfl, g1, fun i hi => by rw [g2 i hi, h2 i hi, Finset.sum_range_succ, q]; ring⟩
    · rename_i q
      have q : bitE τ phi.val c.val = 0 := by
        have : (x &&& 1#u8).val ≠ 1 := fun h => q (UScalar.eq_of_val_eq h)
        rw [bitE]; cases h : phi.val.testBit c.val <;> simp_all
      exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => by rw [h2 i hi, Finset.sum_range_succ, q]; ring⟩
  · rintro it it' r e ⟨h1, h2⟩
    simp only [draw.Order.flush_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, h2⟩
theorem clear_loop (sums : Slice Lanes) (n l : Usize) (hn : n.val = sums.val.length) (hl : l.val < 4) :
    draw.Order.flush_loop0_loop1 ⟨0#usize, n⟩ sums l ⦃ r => r.val.length = n.val ∧
      ∀ w < n.val, ∀ m, cell r.val w m = if m = l.val then 0 else cell sums.val w m ⦄ := by
  unfold draw.Order.flush_loop0_loop1
  refine index_loop _ (fun k (r : Slice Lanes) => r.val.length = n.val ∧ ∀ w m, cell r.val w m = if w < k ∧ m = l.val then 0 else cell sums.val w m)
    _ _ _ _ (by simp) ⟨hn.symm, by simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    simp only [draw.Order.flush_loop0_loop1.body, e, bind_tc_ok]
    step with smut r k (by omega) as ⟨a, back, ha, hb⟩
    step with Sq.upd_spec a l 0#u64 (by simpa using hl) as ⟨a1, h3⟩
    refine ⟨_, rfl, by simp [hb, h1], fun w m => ?_⟩
    rw [hb, h3, ha, cell_set _ _ (by omega) _ hl, h2]
    split_ifs <;> first | rfl | omega
  · rintro it it' r e ⟨h1, h2⟩
    simp only [draw.Order.flush_loop0_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, fun w hw m => by simp [h2, hw]⟩

/-- The weight of a lane at a step, and zero past the last step. -/
def wt (o : draw.Order) (s l : ℕ) : ℕ := if s < o.sets.val.length then ((o.weights.val[s]!).val[l]!).val else 0
/-- The planes together with what the lanes hold under the weights of step s. -/
def held (o : draw.Order) (s : ℕ) (sums : List Lanes) (pl : List U64) (i : ℕ) : τ.E :=
  wireAt τ pl sums.length i + ∑ l ∈ range 4, τ.byte (wt o s l) * laneE τ sums l i
theorem flush_spec (o : draw.Order) (ho : o.weights.val.length = o.sets.val.length) (s : Usize) (hs : s.val < o.sets.val.length)
    (sums : Slice Lanes) (pl : Slice U64) (hp : pl.val.length = 8 * sums.val.length) : draw.Order.flush o s sums pl ⦃ u q =>
      u.val.length = sums.val.length ∧ q.val.length = pl.val.length ∧
      ∀ i < 64 * sums.val.length, held τ o (s.val + 1) u.val q.val i = held τ o s.val sums.val pl.val i ⦄ := by
  unfold draw.Order.flush draw.Order.flush_loop0
  have big := o.sets.property
  generalize hn : sums.len = n
  have hn : n.val = sums.val.length := by rw [← hn]; simp
  refine index_loop _ (fun k (r : Slice Lanes × Slice U64) => r.1.val.length = n.val ∧ r.2.val.length = 8 * n.val ∧ ∀ i < 64 * n.val,
    wireAt τ r.2.val n.val i + ∑ l ∈ range 4, τ.byte (wt o (if l < k then s.val + 1 else s.val) l) * laneE τ r.1.val l i = held τ o s.val sums.val pl.val i)
    _ _ _ _ (by simp) ⟨hn.symm, hn ▸ hp, fun i _ => by simp [held, hn]⟩ ?_ ?_
  · rintro l it it' ⟨u, q⟩ hl e ⟨h1, h2, h3⟩
    have hl : l.val < 4 := lanes4 ▸ hl
    dsimp only at h1 h2 h3
    have moved (phi : U8) (hphi : phi.val = wt o s.val l.val) : (do
        let q' ← draw.Order.flush_loop0_loop0 ⟨0#usize, 8#usize⟩ u q n l phi
        let u' ← draw.Order.flush_loop0_loop1 ⟨0#usize, n⟩ u l
        ok (ControlFlow.cont (it', u', q'))) ⦃ (r : ControlFlow (Span × Slice Lanes × Slice U64) (Slice Lanes × Slice U64)) =>
        ∃ y, r = .cont (it', y) ∧ y.1.val.length = n.val ∧ y.2.val.length = 8 * n.val ∧ ∀ i < 64 * n.val, wireAt τ y.2.val n.val i +
          ∑ m ∈ range 4, τ.byte (wt o (if m < l.val + 1 then s.val + 1 else s.val) m) * laneE τ y.1.val m i = held τ o s.val sums.val pl.val i ⦄ := by
      step with planes_loop τ u q n l phi h1.symm h2 hl as ⟨q', g1, g2⟩
      step with clear_loop u n l h1.symm hl as ⟨u', g3, g4⟩
      refine ⟨_, rfl, g3, g1, fun i hi => ?_⟩
      have z : laneE τ u'.val l.val i = 0 := by rw [laneE, g4 _ (by omega), if_pos rfl]; simp [bitE]
      rw [← h3 i hi, g2 i hi, ← Finset.sum_erase_add _ _ (Finset.mem_range.2 hl), ← Finset.sum_erase_add (range 4) _ (Finset.mem_range.2 hl),
        Finset.sum_congr rfl (g := fun m => τ.byte (wt o (if m < l.val then s.val + 1 else s.val) m) * laneE τ u.val m i) fun m hm => by
          have := Finset.ne_of_mem_erase hm
          rw [laneE, g4 _ (by omega), if_neg this, show (if m < l.val + 1 then s.val + 1 else s.val) = if m < l.val then s.val + 1 else s.val by
            split_ifs <;> omega, laneE], if_neg (lt_irrefl _), hphi, z]
      ring
    simp only [draw.Order.flush_loop0.body, e, bind_tc_ok]
    step with vget o.weights s (by omega) as ⟨a, ha⟩
    step with Sq.get_spec a l (by simpa using hl) as ⟨phi, hphi⟩
    have hw : phi.val = wt o s.val l.val := by rw [wt, if_pos hs, hphi, ha]
    step as ⟨i, hi⟩
    split
    · exact moved phi hw
    · rename_i q1
      have q1 : s.val + 1 < o.sets.val.length := by
        have : i.val ≠ o.sets.val.length := fun h => q1 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      step as ⟨i2, hi2⟩
      step with vget o.weights i2 (by omega) as ⟨a1, ha1⟩
      step with Sq.get_spec a1 l (by simpa using hl) as ⟨psi, hpsi⟩
      split
      · exact moved phi hw
      · rename_i q2
        have q2 : wt o (s.val + 1) l.val = wt o s.val l.val := by
          rw [← hw, wt, if_pos q1, ← hi2, ← ha1, ← hpsi]; simpa using q2
        refine (spec_ok _).2 ⟨_, rfl, h1, h2, fun i hi => ?_⟩
        rw [← h3 i hi]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases c : m = l.val
        · subst c; simp [q2]
        · rw [show (if m < l.val + 1 then s.val + 1 else s.val) = if m < l.val then s.val + 1 else s.val by split_ifs <;> omega]
  · rintro it it' ⟨u, q⟩ e ⟨h1, h2, h3⟩
    simp only [draw.Order.flush_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, h1.trans hn, by rw [h2, hp, hn], fun i hi => ?_⟩
    rw [← h3 i (hn ▸ hi), held, h1]
    congr 1
    exact Finset.sum_congr rfl fun m hm => by rw [lanes4, if_pos (Finset.mem_range.1 hm)]

end Dr
end Refine.Pingo.Eng
