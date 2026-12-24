import Refine.SeedEngineFirm.Proof.Dispute.Laws
import Refine.SeedEngineFirm.Proof.Slots.Lam
/-! # Sums over lanes in the ring over 2^22 -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open seed_engine.firm.dispute
variable {m planes : ℕ} {P : Plan}

/-- The words x hold count lanes g in some planes. -/
def Holding (m planes count : ℕ) (x : List U64) (g : ℕ → Lam 22) : Prop := planes ≤ m ∧ x.length = planes * count ∧
  ∀ i < count, g i = sm (zetaL m 22) planes fun c => rd (w64 (Lam 22)) x (c * count + i)
theorem holding (hm : Degree m) (hp : planes ≤ m) {b count : ℕ} (b1 : 1 ≤ b) {x : List U64} (hl : x.length = planes * count)
    (h : ∀ j : ℕ, (((nats x)[j]! % 2 ^ b : ℕ) : Lam 22) = ((nats x)[j]! : ℕ)) :
    Holding m planes count x ((lifted m 22 (.two b (pointsZ m b planes count x))).getD · 0) := ⟨hp, hl, fun i hi => by
  have e {n : ℕ} (f : ℕ → ℕ) : along (zetaL m n) planes f = along (zetaL m n) m fun c => if c < planes then f c else 0 := by
    rw [along_sm, along_sm, sm_cut hp fun c h _ => by rw [if_neg (by omega), Nat.cast_zero]]
    exact sm_congr fun c hc => by rw [if_pos hc]
  simp only [lifted, pointsZ, List.map_map, Batch.Check.Proof.getD_range_map, if_pos hi, Function.comp, rd_w64]
  rw [← along_sm, e, e]
  refine along_congr _ fun c hc => ?_
  rw [coordsZ_along hm b1 _ hc]
  split
  exacts [h _, by simp]⟩
theorem holding_vec {ring count d v} (hr : (deadL (deg P)).narrow ring) (hp : planes = 1 ∨ planes = deg P) (h : IsVec (deg P) planes ring count d v)
    (t : v.There) : ∃ x, d = .Wide x ∧ Holding (deg P) planes count x.val ((lifted (deg P) 22 v).getD · 0) := by
  obtain ⟨k, rfl, -⟩ := hr
  have := (degree_le (degree_deg P)).1
  cases d <;> cases v <;> simp only [IsVec] at h
  case None.none => exact absurd rfl t
  case Wide.sized l y =>
    obtain ⟨⟨k', -, k1, kh, -⟩, ll, u, e⟩ := h
    obtain ⟨b, y⟩ := y
    dsimp only at *
    exact ⟨l, rfl, e ▸ holding (degree_deg P) (by omega) (k1.trans kh) ll fun j => by rw [under_mod u]⟩
  case L.sized => obtain ⟨⟨_, e, -⟩, -⟩ := h; cases e
  all_goals cases h.1

/-- The sum of the parts along the powers of z. -/
theorem joined_parts (W : Words64) {e} (he : IsSmall e m) (parts : alloc.vec.Vec lam.Lam) (hl : parts.val.length = m) : (do
    let v ← lam.Lam.basis e
    lam.Lam.Insts.Seed_engineCheckWhole.dot v.deref parts.deref) ⦃ r => elL 22 r = sm (zetaL m 22) m (rd (elL 22) parts.val) ⦄ :=
  spec_bind (Slots.basis_spec he) fun z hz => spec_mono (Slots.dot_spec W (n := 22) (by norm_num) _ _ (by simp [hz.1, hl])) fun r er => by
    rw [er, deref_val, deref_val, hz.1]
    exact sum_congr rfl fun c hc => by rw [Slots.powers_down he.1 (by norm_num) (by norm_num) hz (mem_range.1 hc), mul_comm]
theorem zeros_ok' {β : Type} (n : Usize) {k : alloc.vec.Vec lam.Lam → Result β} {post : β → Prop}
    (h : ∀ v : alloc.vec.Vec lam.Lam, v.val.length = n.val → (∀ a c, rd (Polys.cell (w64 (Lam 22)) a) v.val c = 0) → k v ⦃ post ⦄) :
    (alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO n >>= k) ⦃ post ⦄ :=
  spec_bind (copies_ok _ _ rfl n) fun v e => h v (by simp [e]) fun a c => by
    rw [e]; exact rd_replicate (φ := Polys.cell _ a) _ (by unfold lam.Lam.ZERO; exact Polys.rd_repeat _ Nat.cast_zero _) c
theorem planes_ok {count : Usize} (h0 : 0 < count.val) {x : Slice U64} (hl : x.val.length = planes * count.val) :
    (x.len / count : Result Usize) ⦃ r => r.val = planes ⦄ :=
  spec_mono (div_ok _ _ h0) fun r e => by rw [e, len_val, hl, Nat.mul_div_cancel _ h0]

theorem plane_sum (count first c : Usize) (f : Slice lam.Lam) (x : Slice U64) (sums : alloc.vec.Vec lam.Lam) (hc : c.val < sums.val.length)
    (h : c.val * count.val + first.val + f.val.length ≤ x.val.length) :
    lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0_loop0 ⟨0#usize, f.len⟩ count first f x sums c ⦃ r =>
      r.val.length = sums.val.length ∧ ∀ k, rd (elL 22) r.val k = rd (elL 22) sums.val k + if k = c.val then
        ∑ i ∈ range f.val.length, rd (elL 22) f.val i * rd (w64 (Lam 22)) x.val (c.val * count.val + (first.val + i)) else 0 ⦄ := by
  have := x.property
  unfold lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec lam.Lam) => r.val.length = sums.val.length ∧ ∀ k, rd (elL 22) r.val k = rd (elL 22) sums.val k +
    if k = c.val then ∑ i ∈ range j, rd (elL 22) f.val i * rd (w64 (Lam 22)) x.val (c.val * count.val + (first.val + i)) else 0) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨g1, g2⟩
    have hi : i.val < f.val.length := by simpa using hi
    simp only [lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_lend r c (by omega)) ?_
    rintro ⟨l, back⟩ ⟨hl, eb⟩
    refine spec_bind (lend_array l) ?_
    rintro ⟨s, back'⟩ ⟨es, eb'⟩
    refine spec_bind (slice_at f i hi) fun y hy => spec_bind (Usize.mul_spec (by omega)) fun i1 e1 => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun i2 e2 => spec_bind (Usize.add_spec (by omega)) fun i3 e3 => ?_
    refine spec_bind (get_slice (w64 (Lam 22)) x i3 (by omega)) fun a ea => ?_
    refine spec_bind (add_scaled_spec (plain64.onL (n := 22) (by norm_num)) s y a (by simp [es])) fun s' ⟨ls, hs⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [eb, g1], fun k => ?_⟩
    have : elL 22 (back' s') = elL 22 l + elL 22 y * w64 _ a := by
      rw [elL_ev, elL_ev, elL_ev, ev, ev, ev, mul_comm, ← sm_mul, ← sm_add]
      exact sm_congr fun j _ => by rw [eb' _ (by rw [ls, es, len_array]), hs, es, mul_comm]
    rw [eb, rd_set]
    by_cases k' : k = c.val
    · rw [if_pos ⟨k', by omega⟩, if_pos k', this, ← hl.rd (elL 22), g2, if_pos rfl, k', sum_range_succ, hy.rd, ea, e3, e2, e1, add_assoc,
        Nat.add_assoc]
    · rw [if_neg fun c => k' c.1, g2, if_neg k', if_neg k']
  · rintro it it' r e hr
    simp only [lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩
theorem lanes_words (W : Words64) {b : field.Base} (he : IsSmall b.e m) (count first : Usize) (x : alloc.vec.Vec U64) {g} (f : Slice lam.Lam)
    (h : Holding m planes count.val x.val g) (h0 : 0 < count.val) (hf : first.val + f.val.length ≤ count.val) :
    lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes b (.Wide x) count first f ⦃ r =>
      elL 22 r = ∑ i ∈ range f.val.length, rd (elL 22) f.val i * g (first.val + i) ⦄ := by
  obtain ⟨pm, lx, hg⟩ := h
  unfold lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0
  refine spec_bind (Batch.Proof.wide_spec _) fun y ey => zeros_ok' _ fun sums ls h0' => ?_
  have ey : y.val = x.val := ey
  rw [he.2.1] at ls
  refine spec_bind (planes_ok h0 (ey ▸ lx)) fun stop es => ?_
  let F (c : ℕ) := ∑ i ∈ range f.val.length, rd (elL 22) f.val i * rd (w64 (Lam 22)) x.val (c * count.val + (first.val + i))
  refine spec_bind (index_loop _ (fun j (r : alloc.vec.Vec lam.Lam) => r.val.length = m ∧ ∀ k, rd (elL 22) r.val k = if k < j then F k else 0)
    (fun r : alloc.vec.Vec lam.Lam => r.val.length = m ∧ ∀ k, rd (elL 22) r.val k = if k < planes then F k else 0) _ _ _ (by simp)
    ⟨ls, fun k => by rw [elL_eq, Polys.Ring.rd_ev]; exact sm_zero fun a _ => h0' a k⟩ ?_ ?_) fun r hr => spec_mono (joined_parts W he r hr.1) fun z ez => ?_
  · rintro c it it' r hc e ⟨g1, g2⟩
    simp only [lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0.body, e, bind_tc_ok]
    have : (c.val + 1) * count.val ≤ planes * count.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    refine spec_bind (plane_sum count first c f y r (by omega) (by rw [ey]; omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, hr.1.trans g1, fun k => ?_⟩
    rw [hr.2, g2, ey]
    by_cases k' : k = c.val
    · rw [if_pos k', if_neg (by omega), if_pos (by omega), zero_add, k']
    · rw [if_neg k', add_zero]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e hr
    simp only [lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, es ▸ hr⟩
  · rw [ez, sm_cut pm fun c hc _ => by rw [hr.2, if_neg (by omega)], sm_congr fun c hc => by rw [hr.2, if_pos hc]]
    simp only [F, sm, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [hg _ (by have := mem_range.1 hi; omega), sm, mul_sum]
    exact sum_congr rfl fun c _ => mul_assoc ..

theorem group_words (W : Words64) {b : field.Base} (he : IsSmall b.e m) (count a z : Usize) (x : alloc.vec.Vec U64) {g}
    (h : Holding m planes count.val x.val g) (haz : a.val < z.val) (hz : z.val ≤ count.val) (hg : z.val ≤ (a.val / 256 + 1) * 256) :
    lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.group b (.Wide x) count a z ⦃ r =>
      elL 22 r = ∑ i ∈ Ico a.val z.val, genL 22 ^ (i % 256) * g i ⦄ := by
  obtain ⟨pm, lx, hg⟩ := h
  unfold lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.group lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.group_loop
  refine spec_bind (Batch.Proof.wide_spec _) fun y ey => zeros_ok' _ fun sums ls h0' => ?_
  have ey : y.val = x.val := ey
  have := y.property
  rw [he.2.1] at ls
  refine spec_bind (planes_ok (by omega) (ey ▸ lx)) fun stop es => ?_
  let F (c j : ℕ) := if a.val % 256 ≤ j ∧ j < a.val % 256 + (z.val - a.val) then
    rd (w64 (Lam 22)) x.val (c * count.val + (a.val + (j - a.val % 256))) else 0
  refine spec_bind (index_loop _ (fun j (r : alloc.vec.Vec lam.Lam) => r.val.length = m ∧
      ∀ k i, rd (Polys.cell (w64 (Lam 22)) i) r.val k = if k < j then F k i else 0)
    (fun r : alloc.vec.Vec lam.Lam => r.val.length = m ∧ ∀ k i, rd (Polys.cell (w64 (Lam 22)) i) r.val k = if k < planes then F k i else 0) _ _ _
    (by simp) ⟨ls, fun k i => h0' i k⟩ ?_ ?_) fun r hr => spec_mono (joined_parts W he r hr.1) fun t et => ?_
  · rintro c it it' r hc e ⟨g1, g2⟩
    simp only [lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.group_loop.body, e, bind_tc_ok]
    have : (c.val + 1) * count.val ≤ planes * count.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul, ← lx, ← ey] at this
    refine spec_bind (vec_lend r c (by omega)) ?_
    rintro ⟨l, back⟩ ⟨hl, eb⟩
    refine spec_bind (rem_ok _ _ (by simp)) fun i ei => ?_
    have ei : i.val = a.val % 256 := ei
    refine spec_bind (array_from l i (by simp; omega)) ?_
    rintro ⟨s, back1⟩ ⟨es, eb1⟩
    have ls : s.val.length = 256 - i.val := by simp [es]
    refine spec_bind (sub_ok z a haz.le) fun n en => spec_bind (slice_to_lend s n (by omega)) ?_
    rintro ⟨s1, back2⟩ ⟨e1, eb2⟩
    refine spec_bind (Usize.mul_spec (by omega)) fun i2 e2 => spec_bind (Usize.add_spec (by omega)) fun i3 e3 => ?_
    refine spec_bind (Usize.mul_spec (by omega)) fun i4 e4 => spec_bind (Usize.add_spec (by omega)) fun i5 e5 => ?_
    refine spec_bind (slice_part y i3 i5 (by omega) (by omega)) fun s2 ⟨es2, l2⟩ => ?_
    refine spec_bind (copy_spec _ s1 s2 (by rw [e1, List.length_take]; omega)) fun s3 e6 => ?_
    subst e6
    refine (spec_ok _).2 ⟨_, rfl, by simp [eb, g1], fun k j => ?_⟩
    rw [eb, rd_set]
    by_cases k' : k = c.val
    · have old (j) : rd (w64 (Lam 22)) l.val j = 0 := by
        have := g2 c.val j
        rwa [hl.rd, if_neg (by omega)] at this
      rw [if_pos ⟨k', by omega⟩, if_pos (by omega), k', Polys.cell, eb1 _ (by rw [eb2, setSlice_len, ls]; rfl), rd_append, List.length_take,
        len_array, min_eq_left (by simp; omega), rd_take, old, eb2, rd_setSlice _ _ _ _ (by omega), es, rd_drop, old, l2, es2, rd_slice, ey]
      simp only [F, ← ei]
      split_ifs <;> first | omega | rfl | (congr 1; omega)
    · rw [if_neg fun c => k' c.1, g2]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e hr
    simp only [lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.group_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, es ▸ hr⟩
  · rw [et, elL_eq, sm_cut pm fun c hc _ => by rw [Polys.Ring.rd_ev]; exact sm_zero fun i _ => by rw [hr.2, if_neg (by omega)],
      sm_congr (g := fun c => genL 22 ^ (a.val % 256) * sm (genL 22) (z.val - a.val) fun i => rd (w64 (Lam 22)) x.val (c * count.val + (a.val + i)))
        fun c hc => by rw [Polys.Ring.rd_ev, ← sm_window (d := 256) _ (by omega)]; exact sm_congr fun i _ => by rw [hr.2, if_pos hc],
      sm_mul, sm_swap, sum_Ico_eq_sum_range, sm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [hg _ (by omega), show (a.val + i) % 256 = a.val % 256 + i by omega, pow_add]
    ring

section
variable (W : Words64) (b : field.Base)
include W
theorem lanesL (ring planes) (count first : Usize) (d v) (f : Slice lam.Lam) (hb : IsBase (deadL (deg P)) P b) (hr : (deadL (deg P)).narrow ring)
    (hp : planes = 1 ∨ planes = deg P) (h : IsVec (deg P) planes ring count.val d v) (t : v.There) (h0 : 0 < count.val)
    (hf : first.val + f.val.length ≤ count.val) : lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes b d count first f ⦃ r => (deadL (deg P)).Is r
      (∑ i ∈ range f.val.length, (f.val.map (deadL (deg P)).el).getD i 0 * ((deadL (deg P)).lanes v).getD (first.val + i) 0) ⦄ := by
  obtain ⟨x, rfl, hx⟩ := holding_vec hr hp h t
  exact spec_mono (lanes_words W hb.2 count first x f hx h0 hf) fun r e => ⟨trivial, e.trans (by simp only [rd_getD]; rfl)⟩
theorem groupL (ring planes) (count a z : Usize) (d v) (hb : IsBase (deadL (deg P)) P b) (hr : (deadL (deg P)).narrow ring)
    (hp : planes = 1 ∨ planes = deg P) (h : IsVec (deg P) planes ring count.val d v) (t : v.There) (haz : a.val < z.val) (hz : z.val ≤ count.val)
    (hg : z.val ≤ (a.val / (deadL (deg P)).pack + 1) * (deadL (deg P)).pack) :
    lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.group b d count a z ⦃ r => (deadL (deg P)).Is r
      (∑ i ∈ Ico a.val z.val, (deadL (deg P)).basis ^ (i % (deadL (deg P)).pack) * ((deadL (deg P)).lanes v).getD i 0) ⦄ := by
  obtain ⟨x, rfl, hx⟩ := holding_vec hr hp h t
  exact spec_mono (group_words W hb.2 count a z x hx haz hz hg) fun r e => ⟨trivial, e⟩
theorem groupWideL (count a z : Usize) (d v) (hb : IsBase (deadL (deg P)) P b) (h : IsPoints (deg P) (zRing 22) count.val d v)
    (haz : a.val < z.val) (hz : z.val ≤ count.val) (hg : z.val ≤ (a.val / (deadL (deg P)).pack + 1) * (deadL (deg P)).pack) :
    lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.group b d count a z ⦃ r => (deadL (deg P)).Is r
      (∑ i ∈ Ico a.val z.val, (deadL (deg P)).basis ^ (i % (deadL (deg P)).pack) * ((deadL (deg P)).lanes v).getD i 0) ⦄ := by
  obtain ⟨x, rfl, lx, rfl⟩ := h
  rw [usize_mk_val 22 (by scalar_tac)]
  exact spec_mono (group_words W hb.2 count a z x (holding (degree_deg P) le_rfl (by norm_num) lx fun _ => cast_mod_pow (two_pow_L le_rfl) _)
    haz hz hg) fun r e => ⟨trivial, e⟩
end

end Refine.SeedEngineFirm.Dispute
