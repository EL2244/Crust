import Refine.GlazeSamples.Proof.Inner.Short
/-! # The values of public elements, the way back and the sums of a batch -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset
open MoulinUnaided.Ring (big)
open ControlFlow
open GlazeLasting.Ring (level level_zero)

/-- A loop over the cells of one batch. -/
theorem one_cells (body : Span × Row → Result (ControlFlow (Span × Row) Row)) (t : Row) (i : Usize) {b f}
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s))
    (hs : ∀ (c : Usize) it it' (s : Row), c.val < 4 → nextOf it = ok (some c, it') → s.val.length = t.val.length → (s.val[i.val]!).val[c.val]! = (t.val[i.val]!).val[c.val]! →
      body (it, s) ⦃ r => ∃ z, Eight b z (f c.val) ∧ r = cont (it', put s i c z) ⦄) (hi : i.val < t.val.length := by omega) :
    loop body (⟨0#usize, inner.BATCH⟩, t) ⦃ r => Kept t r i.val ∧ Good b r.val[i.val]! f ⦄ := by
  refine spec_mono (cells_loop _ (Kept t · i.val) (·.val[i.val]!) (·.val[i.val]!) (fun c z => Eight b z (f c)) (fun _ _ => True) _ ⟨rfl, fun _ _ => rfl⟩ ?_ hd)
    fun r ⟨a, k⟩ => ⟨a, fun c hc => (k c hc).1⟩
  intro c it it' s hc e ks keep _
  refine spec_mono (hs c it it' s hc e ks.1 keep) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, z, z, rfl, ks.put _ _, hz, trivial, put_at s i c z (ks.1 ▸ hi) hc, put_at s i c z (ks.1 ▸ hi) hc⟩
/-- A loop over all batches, each by a call on its place. -/
theorem one_loop {b F} (body : Span × Row → Result (ControlFlow (Span × Row) Row)) (call : Row → Usize → Result Row) (s : Row) (hl : s.val.length = 256)
    (hb : ∀ (i : Usize) it it' t, nextOf it = ok (some i, it') → body (it, t) = (do let t' ← call t i; ok (cont (it', t'))))
    (hd : ∀ it it' t, nextOf it = ok (none, it') → body (it, t) = ok (done t))
    (hs : ∀ (i : Usize) (t : Row), i.val < 256 → t.val.length = 256 → t.val[i.val]! = s.val[i.val]! → call t i ⦃ r => Kept t r i.val ∧ Good b r.val[i.val]! (F · i.val) ⦄) :
    loop body (⟨0#usize, params.DEGREE⟩, s) ⦃ r => Rows r.val 256 b F ⦄ := by
  refine spec_mono (places_loop _ (fun t : Row => t.val.length = 256) (·.val[·]!) id id (fun j x => Good b x (F · j)) (fun _ _ => True) _ _ hl
    (fun i _ j _ h => ⟨h, h, h, h⟩) ?_ hd) fun r ⟨a, k, _⟩ => ⟨a, fun i hi => (k i (degree_val ▸ hi)).1⟩
  intro i it it' t hi e lt same _
  rw [hb i it it' t e]
  exact spec_bind (hs i t (degree_val ▸ hi) lt same) fun r ⟨k, g⟩ => (spec_ok _).2 ⟨_, rfl, k.1.trans lt, g, trivial, fun m a _ => k.2 m a⟩

theorem three_words (a b c : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) (h : 0 ≤ Int.bmod (a + 2 ^ 64 * b + 2 ^ 128 * c) (2 ^ 192)) :
    Int.bmod (a + 2 ^ 64 * b + 2 ^ 128 * c) (2 ^ 192) = (a + 2 ^ 64 * b + 2 ^ 128 * c : ℕ) := by
  rw [Int.bmod_def] at h ⊢; push_cast at *; split_ifs at * <;> omega
theorem words_sum (x : Slice moulin_mpc.ring.int192.I192) (at_ : Std.Array Usize 4#usize) (i c : Usize) (hc : c.val < 4) (hi : at_.val[c.val]!.val + i.val < x.length)
    (h0 : 0 ≤ big x.val[at_.val[c.val]!.val + i.val]!) : inner.primes.public_loop0_loop0_loop0 ⟨0#usize, 6#usize⟩ x at_ i c (Array.repeat 2#usize (Array.repeat 4#usize 0#u64))
      ⦃ s => ∀ k : Fin 8, (cell s k : ZMod (P k)) = (big x.val[at_.val[c.val]!.val + i.val]! : W) k ⦄ := by
  obtain ⟨tb, et, ht⟩ := spec_imp_exists words_table
  have xl : x.length ≤ Usize.max := x.property
  generalize hy : x.val[at_.val[c.val]!.val + i.val]! = y at h0
  let w (j : ℕ) : ℕ := y.val[j / 2]!.val / 2 ^ (32 * (j % 2)) % 2 ^ 32
  unfold inner.primes.public_loop0_loop0_loop0
  refine index_loop _ (fun j (s : Sums) => ∀ k : Fin 8, cell s k ≤ j * 2 ^ 59 ∧ (cell s k : ZMod (P k)) = (∑ m ∈ range j, w m * 2 ^ (32 * m) : ℕ)) _ _ _ _ (by simp)
    (fun k => by have : cell (Array.repeat 2#usize (Array.repeat 4#usize 0#u64)) k = 0 := by fin_cases k <;> rfl
                 simp [this]) ?_ ?_
  · intro j it it' s hj e hs
    have hj : j.val < 6 := hj
    simp only [inner.primes.public_loop0_loop0_loop0.body, e, bind_tc_ok, et]
    refine spec_bind (at_index at_ c hc) fun a ea => ?_
    rw [← ea] at hi hy
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (slice_at x i2 (by scalar_tac)) fun z ez => spec_bind (at_index z i3 (by simp; omega)) fun v ev => ?_
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨u, eu⟩
    have uw : u.val % 2 ^ 32 = w j.val := by rw [eu, Nat.shiftRight_eq_div_pow, ev, ez, e2, hy, e3, e7, e6]
    refine spec_bind (at_index tb j hj) fun q eq => ?_
    have hq : Paired 1 q (2 ^ (32 * j.val)) := eq ▸ ht _ hj
    have small (k : Fin 8) : u.val % 2 ^ 32 * half q k ≤ 2 ^ 59 := by
      have := (P_lt k).2; have a := (hq k).1
      exact (Nat.mul_le_mul (show u.val % 2 ^ 32 ≤ 2 ^ 32 by omega) (show half q k ≤ 2 ^ 27 by omega)).trans (by norm_num)
    refine spec_bind (add_times_spec s u q fun k hk => by have := (hs ⟨k, hk⟩).1; have := small ⟨k, hk⟩; dsimp only at *; omega) fun r hr => (spec_ok _).2 ⟨_, rfl, fun k => ?_⟩
    rw [hr k k.2, sum_range_succ, add_mul, one_mul]
    exact ⟨Nat.add_le_add (hs k).1 (small k), by rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, (hs k).2, (hq k).2, uw]; simp⟩
  · intro it it' s e hs
    simp only [inner.primes.public_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun k => ?_⟩
    have a := lt64 y.val[0]!; have b := lt64 y.val[1]!; have d := lt64 y.val[2]!
    have : big y = (∑ m ∈ range 6, w m * 2 ^ (32 * m) : ℕ) := by
      have e : ∑ m ∈ range 6, w m * 2 ^ (32 * m) = y.val[0]!.val + 2 ^ 64 * y.val[1]!.val + 2 ^ 128 * y.val[2]!.val := by
        simp only [sum_range_succ, range_zero, sum_empty, w, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul]; omega
      rw [e]; exact three_words _ _ _ a b d h0
    rw [(hs k).2, this]; simp

theorem public_spec (x : Slice moulin_mpc.ring.int192.I192) (at_ : Std.Array Usize 4#usize) (out : Slice inner.primes.Batch) (ho : out.length = 256)
    (ha : ∀ c < 4, at_.val[c]!.val + 256 ≤ x.length) (hx : ∀ v ∈ x.val, 0 ≤ big v) :
    inner.primes.public x at_ out ⦃ r => Batches r.val 1 fun c => ntt fun t => (big x.val[at_.val[c]!.val + t]! : W) ⦄ := by
  have dv := degree_val
  have xl : x.length ≤ Usize.max := x.property
  obtain ⟨tb, et, p0, p1⟩ := spec_imp_exists plain_table
  unfold inner.primes.public inner.primes.public_loop0
  refine spec_bind (one_loop (F := fun c t => (big x.val[at_.val[c]!.val + t]! : W)) (b := 2) _ (inner.primes.public_loop0_loop0 ⟨0#usize, inner.BATCH⟩ x at_) out ho
    (fun i it it' t e => by simp [inner.primes.public_loop0.body, e]) (fun it it' t e => by simp [inner.primes.public_loop0.body, e]) fun i t hi lt _ => ?_) fun r1 g1 => ?_
  · unfold inner.primes.public_loop0_loop0
    refine one_cells _ t i (fun it it' t e => by simp [inner.primes.public_loop0_loop0.body, e]) fun c it it' s hc e ls _ => ?_
    simp only [inner.primes.public_loop0_loop0.body, e, bind_tc_ok, apart_eq, et]
    have := ha _ hc
    refine spec_bind (words_sum x at_ i c hc (by omega) (hx _ (by rw [getElem!_pos x.val _ (by scalar_tac)]; exact List.getElem_mem _))) fun sm hs =>
      spec_bind (reduced_spec sm p0 (by simpa using p1)) fun z hz => put_spec s i c z (by omega) hc _ fun bk y ey => (spec_ok _).2 ⟨z, fun k => ⟨(hz k).1, ?_⟩, by rw [ey]⟩
    exact (hz k).2.trans ((one_mul _).trans (hs k))
  step as ⟨h, hh⟩
  refine spec_bind (forward_spec r1 h 1#usize (β := 0) (γ := 8) (b := 2) (x := fun c t => (big x.val[at_.val[c]!.val + t]! : W)) (by omega) (by omega) (by omega) rfl (by omega)
    (g1.congr fun c _ i hi => by rw [pow_zero, Nat.div_one, level_zero _ hi])) fun r2 g2 => ?_
  unfold inner.primes.public_loop1
  refine one_loop (b := 1) _ (inner.primes.public_loop1_loop0 ⟨0#usize, inner.BATCH⟩) r2 g2.1
    (fun i it it' t e => by simp [inner.primes.public_loop1.body, e]) (fun it it' t e => by simp [inner.primes.public_loop1.body, e]) fun i t hi lt same => ?_
  unfold inner.primes.public_loop1_loop0
  refine one_cells _ t i (fun it it' t e => by simp [inner.primes.public_loop1_loop0.body, e]) fun c it it' s hc e ls keep => ?_
  simp only [inner.primes.public_loop1_loop0.body, e, bind_tc_ok, apart_eq, et]
  refine spec_bind (slice_at s i (by omega)) fun b eb => spec_bind (at_index b c hc) fun a ea => spec_bind (at_index tb 0#usize (by simp)) fun f ef => ?_
  have g : Eight 18 a (ntt (fun t => (big x.val[at_.val[c.val]!.val + t]! : W)) i.val) := by rw [ea, eb, keep, same]; exact g2.2 _ hi _ hc
  exact spec_bind (g.times (ef ▸ p0)) fun a2 h2 => spec_bind (less_spec 1#u32 (by simp) h2) fun z hz => put_spec s i c z (by omega) hc _ fun bk y ey =>
    (spec_ok _).2 ⟨z, by simpa using hz, by rw [ey]⟩
theorem backward_spec (a : Slice inner.primes.Batch) {g : ℕ → ℕ → W} (h : Batches a.val 2 fun c => ntt (g c)) :
    inner.primes.backward a ⦃ r => Batches r.val 2 fun c i => 256 * g c i ⦄ := backward_rows a h
theorem totals_add {t n S} (x : Slice inner.primes.Pairs) (va : Slice Two) {X : ℕ → ℕ → W} {V : ℕ → W} (h : Tot t n S) (hl : va.length ≤ x.length)
    (hn : n + va.length ≤ 39) (hx : ∀ u < va.length, ∀ c < 4, Paired 18 (x.val[u]!).val[c]! (X c u)) (hv : ∀ u < va.length, Paired 1 va.val[u]! (V u)) :
    inner.primes.Totals.add t x va ⦃ r => Tot r (n + va.length) fun c => S c + ∑ u ∈ range va.length, X c u * V u ⦄ := by
  unfold inner.primes.Totals.add inner.primes.Totals.add_loop0
  refine spec_bind (index_loop _ (fun j (s : inner.primes.Totals) => Tot s (n + j) fun c => S c + ∑ u ∈ range j, X c u * V u)
    (fun s => Tot s (n + va.length) fun c => S c + ∑ u ∈ range va.length, X c u * V u) _ _ _ (by simp) (by simpa using h) ?_ ?_) fun r hr => (spec_ok _).2 hr
  · intro u it it' s hu e hs
    have hu : u.val < va.length := hu
    simp only [inner.primes.Totals.add_loop0.body, e, bind_tc_ok, apart_eq]
    unfold inner.primes.Totals.add_loop0_loop0
    refine spec_bind (cells_loop _ (fun _ => True) id id (fun c z => ∀ k : Fin 8, cell z k ≤ (n + (u.val + 1)) * (18 * 2 ^ 54) ∧
      (cell z k : ZMod (P k)) = (S c + ∑ j ∈ range (u.val + 1), X c j * V j) k) (fun _ _ => True) _ trivial ?_ ?_) fun r ⟨_, k⟩ => (spec_ok _).2 ⟨_, rfl, fun c hc => (k c hc).1⟩
    · intro c it it' a hc e _ keep _
      simp only [inner.primes.Totals.add_loop0_loop0.body, e, bind_tc_ok, id] at keep ⊢
      refine spec_bind (mut_at a c hc) fun ⟨z, bk⟩ ⟨e1, e2⟩ => spec_bind (slice_at x u (by scalar_tac)) fun p ep => spec_bind (at_index p c hc) fun q eq =>
        spec_bind (slice_at va u hu) fun v ev => ?_
      dsimp only at e1 e2
      have old := hs _ hc
      rw [← keep, ← e1] at old
      have hq : Paired 18 q (X c.val u.val) := by rw [eq, ep]; exact hx _ hu _ hc
      have hv : Paired 1 v (V u.val) := ev ▸ hv _ hu
      have small (k : Fin 8) : half q k * half v k ≤ 18 * 2 ^ 54 := by
        have := (P_lt k).2; have a := (hq k).1; have b := (hv k).1
        exact (Nat.mul_le_mul (show half q k ≤ 18 * 2 ^ 27 by omega) (show half v k ≤ 2 ^ 27 by omega)).trans (by norm_num)
      have room : (n + u.val) * (18 * 2 ^ 54) ≤ 38 * (18 * 2 ^ 54) := Nat.mul_le_mul_right _ (by omega)
      refine spec_bind (add_spec z q v fun k hk => by have := (old ⟨k, hk⟩).1; have := small ⟨k, hk⟩; dsimp only at *; omega) fun w hw => (spec_ok _).2
        ⟨_, w, w, rfl, trivial, fun k => ?_, trivial, fun k => by rw [e2]; exact arr_set _ _ _ _ hc, fun k => by rw [e2]; exact arr_set _ _ _ _ hc⟩
      rw [hw k k.2, sum_range_succ, ← add_assoc, ← add_assoc, add_mul, one_mul]
      exact ⟨Nat.add_le_add (old k).1 (small k), by push_cast; rw [(old k).2, (hq k).2, (hv k).2]; rfl⟩
    · intro it it' t e; simp [inner.primes.Totals.add_loop0_loop0.body, e]
  · intro it it' s e hs
    simp only [inner.primes.Totals.add_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem totals_zero : inner.primes.Totals.Insts.CoreDefaultDefault.default ⦃ r => Tot r 0 0 ⦄ := by
  unfold inner.primes.Totals.Insts.CoreDefaultDefault.default
  simp only [core.default.DefaultArray.default, bind_tc_ok, spec_ok]
  intro c hc k
  have : cell (Array.repeat 4#usize (Array.repeat 2#usize (Array.repeat 4#usize 0#u64))).val[c]! k = 0 := by
    interval_cases c <;> fin_cases k <;> rfl
  erw [this]; simp
theorem totals_take {t n S} (h : Tot t n S) : inner.primes.Totals.take t ⦃ r => (∀ c < 4, Eight 2 r.1.val[c]! (scale * S c)) ∧ Tot r.2 0 0 ⦄ := by
  obtain ⟨tb, et, p0, p1⟩ := spec_imp_exists scaled_table
  unfold inner.primes.Totals.take inner.primes.Batch.Insts.CoreDefaultDefault.default inner.primes.Totals.take_loop
  simp only [core.default.DefaultArray.default, bind_tc_ok]
  refine spec_bind (index_loop _ (fun j (s : inner.primes.Totals × inner.primes.Batch) => s.1 = t ∧ ∀ c < j, Eight 2 s.2.val[c]! (scale * S c))
    (fun r : inner.primes.Batch => ∀ c < 4, Eight 2 r.val[c]! (scale * S c)) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun r hr => spec_bind totals_zero fun z hz => (spec_ok _).2 ⟨hr, hz⟩
  · rintro c it it' ⟨s, o⟩ hc e ⟨es, ho⟩
    obtain rfl : t = s := es.symm
    rw [batch_val] at hc
    simp only [inner.primes.Totals.take_loop.body, e, bind_tc_ok, apart_eq, et]
    refine spec_bind (at_index t c hc) fun a ea => spec_bind (reduced_spec a p0 p1) fun z hz => spec_bind (update_at o c z hc) fun o' eo => (spec_ok _).2 ⟨_, rfl, rfl, fun j hj => ?_⟩
    rw [eo, arr_set _ _ _ _ hc]
    split_ifs with q
    · exact fun k => ⟨(hz k).1, by rw [(hz k).2, ea, q]; exact congrArg (scale k * ·) (h _ hc k).2⟩
    · exact ho j (by omega)
  · rintro it it' ⟨s, o⟩ e ⟨_, ho⟩
    simp only [inner.primes.Totals.take_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun c hc => ho c (batch_val ▸ hc)⟩

end Refine.GlazeSamples.Inner.Own
