import Refine.SeedEngine.Proof.Ring.Cross1
/-! # The products of all pairs of blocks at eight places -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

/-- What a run adds at 8 k + o in one lane, for the weights ω and the products Q. -/
def laneGain (sq : Bool) (ω : ℕ → R) (Q : ℕ → ℕ → R) (k o : ℕ) : R :=
  if sq = true ∧ o < k then 0 else (ω k + if sq = true ∧ k < o then ω o else 0) * Q k o
/-- The point in lane a of block k. -/
def pointAt (φ : W → R) (z : R) (m : ℕ) (l : List (Poly W)) (k a : ℕ) : R := sm z m fun c => rd (cell φ a) l (m * k + c)
/-- The products of the blocks k and o, lane by lane. -/
def meet (φ : W → R) (x z : R) (m : ℕ) (u v : List (Poly W)) (k o : ℕ) : R := sm x 256 fun a => pointAt φ z m u k a * pointAt φ z m v o a
theorem cell_le {m k c : ℕ} (hk : k < 8) (hc : c < m) : m * k + c < 8 * m := by nlinarith

variable (w64' : Words64) (L : Laws I φ)
include w64' L

theorem weigh_powers_spec (root : modulusK x = 0) {m : ℕ} (h0 : 0 < m) (h8 : m ≤ 8) (room : lam.eight.Room W) (hr : Roomy room)
    (ws ps : Slice (Eight W)) (hw : ws.val.length = 8) (hp : ps.val.length = m) (sum : Long W) (fs : Slice (Eight W)) (hf : fs.val.length = 8 * m) :
    check.ring.weigh_powers I room ws ps sum fs ⦃ room' _ r => Roomy room' ∧ r.val.length = 8 * m ∧ ∀ l < 8, ∀ j < 8 * m,
      rd (ev (cell φ l) x) r.val j = rd (ev (cell φ l) x) ws.val (j / m) * rd (ev (cell φ l) x) ps.val (j % m) ⦄ := by
  unfold check.ring.weigh_powers
  refine spec_bind (mul_ok w64' 8#usize _ (by simp; omega)) fun stop e0 => ?_
  have e0 : stop.val = 8 * m := by simpa [hp] using e0
  unfold check.ring.weigh_powers_loop
  refine index_loop _ (fun K (r : lam.eight.Room W × Long W × Slice (Eight W)) => Roomy r.1 ∧ r.2.2.val.length = 8 * m ∧ ∀ l < 8, ∀ j < K,
      rd (ev (cell φ l) x) r.2.2.val j = rd (ev (cell φ l) x) ws.val (j / m) * rd (ev (cell φ l) x) ps.val (j % m)) _ _ _ _ (by simp)
    ⟨hr, hf, fun _ _ _ h => by simp at h⟩ ?_ ?_
  · rintro j it it' ⟨room, sum, fs⟩ hj e ⟨g0, lf, g⟩
    dsimp only at g0 lf g
    simp only [check.ring.weigh_powers_loop.body, e, bind_tc_ok]
    refine spec_bind (lend_array sum) ?_
    rintro ⟨s, back⟩ ⟨es, hb⟩
    refine spec_bind (lanes_default L) fun d hd => spec_bind (fill_spec s d (lanes_clone L d)) fun s1 e1 => ?_
    have z1 : ∀ l, ev (cell φ l) x (back s1) = 0 := fun l => ev_zero fun i => by
      rw [hb s1 (by rw [e1, es, List.length_replicate]; exact len_array sum), e1]; exact rd_replicate _ (hd l) i
    have lm : (Slice.len ps).val = m := by simpa using hp
    refine spec_bind (div_ok j _ (by omega)) fun i ei => ?_
    rw [lm] at ei
    refine spec_bind (slice_at ws i (by rw [ei, hw]; exact Nat.div_lt_of_lt_mul (by omega))) fun a ha => ?_
    refine spec_bind (rem_ok j _ (by omega)) fun i1 ei1 => ?_
    rw [lm] at ei1
    refine spec_bind (slice_at ps i1 (by rw [ei1, hp]; exact Nat.mod_lt _ h0)) fun a1 ha1 => ?_
    refine spec_bind (room_add L x room g0 (back s1) a a1) ?_
    rintro ⟨room1, sum2⟩ ⟨r1, g2⟩
    refine spec_bind (reduce8 L root sum2) fun a2 h2 => spec_bind (slice_put fs j a2 (by omega)) fun s2 e2 => ?_
    refine (spec_ok _).2 ⟨_, rfl, r1, by rw [e2]; simpa using lf, fun l hl k hk => ?_⟩
    dsimp only
    rw [e2, rd_set]
    split
    · next c => rw [c.1, h2 l hl, g2 l hl, z1, zero_add, ← ei, ← ei1, ha.rd, ha1.rd]
    · next c => exact g l hl k (by omega)
  · rintro it it' ⟨room, sum, fs⟩ e g
    simp only [check.ring.weigh_powers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e0 ▸ g⟩

omit w64' in
theorem one_or_both_spec (fs : Slice (Eight W)) (a b : Usize) (both : Bool) (t : Eight W) (ha : a.val < fs.val.length) (hb : b.val < fs.val.length) :
    check.ring.one_or_both I fs a b both t ⦃ r => ∀ l < 8, ev (cell φ l) x r =
      rd (ev (cell φ l) x) fs.val a.val + if both = true then rd (ev (cell φ l) x) fs.val b.val else 0 ⦄ := by
  unfold check.ring.one_or_both
  refine spec_bind (slice_at fs a ha) fun u hu => ?_
  split
  · next c =>
    refine spec_bind (slice_at fs b hb) fun v hv => spec_mono (plus8 (x := x) L u v) fun r h l hl => ?_
    rw [h l hl, hu.rd, hv.rd]
  · next c => exact (spec_ok _).2 fun l _ => by rw [hu.rd, add_zero]

theorem add_row_spec {m : ℕ} (h8 : m ≤ 8) (room : lam.eight.Room W) (hr : Roomy room) (fs row : Slice (Eight W)) (hf : fs.val.length = 8 * m)
    (hrow : row.val.length = m) (k o : Usize) (hk : k.val < 8) (ho : o.val < 8) (twice : Bool) (both : Eight W) (sum : Long W) :
    check.ring.add_row I room fs row (k, o, twice) both sum ⦃ room' _ r => Roomy room' ∧ ∀ l < 8, ev (cell φ l) x r = ev (cell φ l) x sum +
      ∑ c ∈ range m, (rd (ev (cell φ l) x) fs.val (m * k.val + c) + if twice = true then rd (ev (cell φ l) x) fs.val (m * o.val + c) else 0) *
        rd (ev (cell φ l) x) row.val c ⦄ := by
  unfold check.ring.add_row check.ring.add_row_loop
  have lm : (Slice.len row).val = m := by simpa using hrow
  refine index_loop _ (fun K (r : lam.eight.Room W × Eight W × Long W) => Roomy r.1 ∧ ∀ l < 8, ev (cell φ l) x r.2.2 = ev (cell φ l) x sum +
      ∑ c ∈ range K, (rd (ev (cell φ l) x) fs.val (m * k.val + c) + if twice = true then rd (ev (cell φ l) x) fs.val (m * o.val + c) else 0) *
        rd (ev (cell φ l) x) row.val c) _ _ _ _ (by simp) ⟨hr, by simp⟩ ?_ ?_
  · rintro c it it' ⟨room, both, s⟩ hc e ⟨g0, g⟩
    dsimp only at g0 g
    rw [lm] at hc
    have b1 := cell_le hk hc
    have b2 := cell_le ho hc
    simp only [check.ring.add_row_loop.body, e, bind_tc_ok]
    refine spec_bind (mul_ok w64' _ k (by rw [lm]; omega)) fun i f => spec_bind (add_ok w64' i c (by rw [f, lm]; omega)) fun i1 f1 => ?_
    refine spec_bind (mul_ok w64' _ o (by rw [lm]; omega)) fun i2 f2 => spec_bind (add_ok w64' i2 c (by rw [f2, lm]; omega)) fun i3 f3 => ?_
    rw [f, lm] at f1; rw [f2, lm] at f3
    refine spec_bind (one_or_both_spec (x := x) L fs i1 i3 twice both (by omega) (by omega)) fun b1 h1 => ?_
    refine spec_bind (slice_at row c (by omega)) fun a ha => spec_bind (room_add L x room g0 s b1 a) ?_
    rintro ⟨room1, s1⟩ ⟨r1, g1⟩
    refine (spec_ok _).2 ⟨_, rfl, r1, fun l hl => ?_⟩
    dsimp only
    rw [g1 l hl, g l hl, h1 l hl, sum_range_succ, f1, f3, ha.rd, add_assoc]
  · rintro it it' ⟨room, both, s⟩ e g
    simp only [check.ring.add_row_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lm ▸ g⟩

omit w64' in
theorem product_spec {m : ℕ} {z : R} (hz : modulusE m z = 0) (e : small.Small) (he : IsSmall e m) (u v row : Slice (Eight W))
    (hu : u.val.length = m) (hv : v.val.length = m) (hrow : row.val.length = 2 * m - 1) :
    check.ring.product I e u v row ⦃ r => r.val.length = 2 * m - 1 ∧ ∀ l < 8, ∀ a, sm z m (rd (cell (cell φ l) a) r.val) =
      sm z m (rd (cell (cell φ l) a) u.val) * sm z m (rd (cell (cell φ l) a) v.val) ⦄ := by
  have h0 : 0 < m := by rcases he.1 with h | h | h <;> omega
  unfold check.ring.product
  refine spec_bind (zero8 L) fun a ha => spec_bind (fill_spec row a (eights_clone L a)) fun r1 e1 => ?_
  have l1 : r1.val.length = 2 * m - 1 := by rw [e1]; simpa using hrow
  refine spec_bind (spec_all (n := 8) (by norm_num) fun l hl => add_products_spec (L.lane hl) z r1 u v (by omega)) fun r2 h2 => ?_
  have l2 : r2.val.length = 2 * m - 1 := (h2 0 (by norm_num)).1.trans l1
  refine spec_mono (spec_all (n := 8) (by norm_num) fun l hl => lower_spec (L.lane hl) hz e he r2 l2) fun r h =>
    ⟨(h 0 (by norm_num)).1.trans l2, fun l hl i => ?_⟩
  have := (h2 l hl).2 i
  rw [l1, hu, hv, sm_zero (f := rd _ r1.val) fun j _ => by rw [e1]; exact rd_replicate (φ := cell (cell φ l) i) _ (ha l hl i) j, zero_add] at this
  rw [(h l hl).2 i, this]

end Refine.SeedEngine.Polys.Ring
