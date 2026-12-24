import Refine.SeedEngineFirm.Statement.ProveCalls
import Refine.SeedEngine.Proof.Gr
import Refine.SeedEngine.Proof.Lam
import Refine.SeedEngine.Proof.Ring.Base
/-! # Lanes laid on the points of a bundle -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove.Stars
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
variable {R : Type} [CommRing R] {m : ℕ} {z : R}

theorem el_sm (m : ℕ) (z : R) (l : List U64) : Gr.el m z l = sm z m (rd (w64 R) l) :=
  sum_congr rfl fun c _ => by rw [rd_w64, Gr.nats_at]
theorem place_lt {c i count : ℕ} (hc : c < m) (hi : i < count) : c * count + i < m * count := by
  have := Gr.plane_le (count := count) hc; omega
theorem wipes64 : Wipes (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) := wipes_blanket ⟨_, rfl⟩

theorem gather_spec (k : Usize) (hk : k.val ≤ 8) (x : Slice U64) (count l : Usize) (hx : x.val.length = k.val * count.val) (hl : l.val < count.val)
    (v : Array U64 8#usize) : check.prove.lay_loop0_loop0 ⟨0#usize, k⟩ x count l v ⦃ r =>
      sm z k.val (rd (w64 R) r.val) = laneAt z k.val count.val x.val l.val ⦄ := by
  unfold check.prove.lay_loop0_loop0
  have := x.property
  refine spec_mono (put_loop (w64 R) (·.val) _ 0 (fun c => rd (w64 R) x.val (c * count.val + l.val)) _ _ v (by simp)
    (by simpa [len_array] using hk) ?_ ?_) fun r h => sm_congr fun c hc => by rw [h.2, if_pos (by simpa using hc)]; rfl
  · intro c it it' t _ hc e _ _
    have := place_lt hc hl
    simp only [check.prove.lay_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by omega)) fun i ei => spec_bind (Usize.add_spec (by omega)) fun j ej => ?_
    refine spec_bind (slice_at x j (by omega)) fun a ha => spec_bind (array_put t c a (by simp; omega)) fun u hu => ?_
    exact (spec_ok _).2 ⟨_, a, rfl, by simpa using hu, by rw [← ha.rd (w64 R), ej, ei]⟩
  · intro it it' t e
    simp only [check.prove.lay_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem scatter_spec (two : (2 : R) ^ 64 = 0) (k : Usize) (hk : k.val ≤ 8) (s : Slice U64) (a len l : Usize) (h0 : 0 < len.val)
    (hs : s.val.length = k.val * len.val) (hl : a.val + l.val ≤ Usize.max) (v : Array U64 8#usize) :
    check.prove.lay_loop0_loop1 ⟨0#usize, k⟩ s a len l v ⦃ r => r.val.length = s.val.length ∧ ∀ p < len.val, laneAt z k.val len.val r.val p =
      laneAt z k.val len.val s.val p + if (a.val + l.val) % len.val = p then sm z k.val (rd (w64 R) v.val) else 0 ⦄ := by
  unfold check.prove.lay_loop0_loop1
  have := s.property
  have q := Nat.mod_lt (a.val + l.val) h0
  refine index_loop _ (fun n (r : Slice U64) => r.val.length = s.val.length ∧ ∀ c < k.val, ∀ p < len.val, rd (w64 R) r.val (c * len.val + p) =
    rd (w64 R) s.val (c * len.val + p) + if c < n ∧ (a.val + l.val) % len.val = p then rd (w64 R) v.val c else 0) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro c it it' t hc e ⟨lt, ht⟩
    have := place_lt hc q
    simp only [check.prove.lay_loop0_loop1.body, e, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by omega)) fun i ei => spec_bind (Usize.add_spec hl) fun i1 e1 => spec_bind (rem_ok _ _ h0) fun i2 e2 => ?_
    rw [e1] at e2
    refine spec_bind (Usize.add_spec (by omega)) fun j ej => spec_bind (slice_lend t j (by omega)) ?_
    rintro ⟨b, back⟩ ⟨hb, hback⟩
    refine spec_bind (array_at v c (by simp; omega)) fun u hu => ?_
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by rw [hback, List.length_set, lt], fun c' hc' p hp => ?_⟩
    rw [hback, rd_set, ej, ei, e2]
    by_cases g : c' = c.val ∧ (a.val + l.val) % len.val = p
    · obtain ⟨rfl, rfl⟩ := g
      have := ht _ hc _ q
      rw [if_neg (by omega), add_zero, ← ei, ← e2, ← ej, hb.rd] at this
      rw [if_pos ⟨rfl, by omega⟩, if_pos ⟨by omega, rfl⟩, w64_add two, this, hu.rd, ej, ei, e2]
    · rw [if_neg fun k => g ?_, ht c' hc' p hp]
      · congr 1
        exact if_congr (by omega) rfl rfl
      · have := (Gr.in_plane (c := c.val) (c' := c') (a := (a.val + l.val) % len.val) (len := 1) hp (by omega)).1 (by omega)
        omega
  · rintro it it' t e ⟨lt, ht⟩
    simp only [check.prove.lay_loop0_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, lt, fun p hp => ?_⟩
    unfold laneAt
    split
    · next g => rw [← sm_add]; exact sm_congr fun c hc => by rw [ht c hc p hp, if_pos ⟨hc, g⟩]
    · next g => rw [add_zero]; exact sm_congr fun c hc => by rw [ht c hc p hp, if_neg fun k => g k.2, add_zero]

theorem lay_spec (hz : Gr.Root m z) {e : small.Small} (he : IsSmall e m) (points x : Slice U64) (a : Usize) {len count : ℕ} (h0 : 0 < len)
    (hp : points.val.length = m * len) (hx : x.val.length = m * count) (ha : a.val + count ≤ m * len) :
    check.prove.lay e points x a ⦃ r => r.val.length = m * len ∧ ∀ p < len, laneAt z m len r.val p = laneAt z m len points.val p +
      ∑ l ∈ range count with (a.val + l) % len = p, z ^ ((a.val + l) / len) * laneAt z m count x.val l ⦄ := by
  obtain ⟨rfl, m2, m8, -⟩ := small_facts he
  have := points.property
  unfold check.prove.lay check.prove.lay_loop0
  refine spec_bind (div_ok _ _ (by omega)) fun n en => spec_bind (div_ok _ _ (by omega)) fun k ek => ?_
  obtain rfl : len = n.val := by rw [en, Slice.len_val, Slice.length, hp, Nat.mul_div_cancel_left _ (by omega)]
  obtain rfl : count = k.val := by rw [ek, Slice.len_val, Slice.length, hx, Nat.mul_div_cancel_left _ (by omega)]
  refine spec_bind (Gr.columns_spec hz he gr.ONE) fun cols ⟨_, hc, _⟩ => ?_
  refine index_loop _ (fun j (r : Slice U64) => r.val.length = e.m.val * n.val ∧ ∀ p < n.val, laneAt z e.m.val n.val r.val p =
    laneAt z e.m.val n.val points.val p + ∑ l ∈ range j with (a.val + l) % n.val = p, z ^ ((a.val + l) / n.val) * laneAt z e.m.val k.val x.val l)
    _ _ _ _ (by simp) ⟨hp, by simp⟩ ?_ ?_
  · rintro l it it' t hl nx ⟨lt, ht⟩
    simp only [check.prove.lay_loop0.body, nx, bind_tc_ok]
    refine spec_bind (gather_spec (z := z) e.m m8 x k l hx hl _) fun v hv => spec_bind (Usize.add_spec (by omega)) fun i ei => ?_
    refine spec_bind (div_ok _ _ h0) fun d ed => ?_
    have hd : d.val < e.m.val := by rw [ed, Nat.div_lt_iff_lt_mul h0]; omega
    refine spec_bind (array_at cols d (by simp; omega)) fun col hcol => spec_bind (Gr.mul_spec hz he v col) fun u ⟨_, hu⟩ => ?_
    have := hc _ hd
    rw [List.getElem!_eq_getElem?_getD, show cols.val[d.val]? = some col from hcol, Option.getD_some, (Gr.one_spec (by omega)).2, one_mul] at this
    rw [this, el_sm, el_sm, hv] at hu
    refine spec_bind (scatter_spec (z := z) hz.two e.m m8 t a n l h0 lt (by omega) u) fun r ⟨lr, hr⟩ => ?_
    refine spec_bind (wipes64.array u) fun _ _ => (spec_ok _).2 ⟨_, rfl, lr.trans lt, fun p hp => ?_⟩
    rw [hr p hp, ht p hp, hu, ed, ei, sum_filter, sum_filter, sum_range_succ, add_assoc, mul_comm]
  · rintro it it' t nx h
    simp only [check.prove.lay_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem _root_.Refine.SeedEngineFirm.Proof.lays_holds : Lays := fun _ e m he points x a len count h0 hp hx ha => by
  refine spec_mono (spec_all (n := 65) (by omega) fun w hw => lay_spec (Gr.root_gr m (n := w) (by omega)) he points x a h0 hp hx ha)
    fun r h => ⟨(h 0 (by omega)).1, fun w hw p hp => ?_⟩
  simp only [laneG_at]
  exact (h w (by omega)).2 p hp

end Refine.SeedEngineFirm.Prove.Stars
