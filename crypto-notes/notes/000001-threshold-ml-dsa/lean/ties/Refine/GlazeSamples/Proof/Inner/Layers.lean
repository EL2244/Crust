import Refine.GlazeSamples.Proof.Inner.Cells
/-! # The layers of both transforms -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset
open ControlFlow
open GlazeLasting.Ring (level level_step level_zero)
open Refine.Moulin.Slots (brv brv_lt)
abbrev Row := Slice inner.primes.Batch

def Good (b : ℕ) (x : inner.primes.Batch) (f : ℕ → W) : Prop := ∀ c < 4, Eight b x.val[c]! (f c)
def Kept (s t : Row) (j : ℕ) : Prop := t.val.length = s.val.length ∧ ∀ i ≠ j, t.val[i]! = s.val[i]!
theorem Kept.put {s t : Row} {j : Usize} (h : Kept s t j.val) (c u) : Kept s (put t j c u) j.val :=
  ⟨(put_len ..).trans h.1, fun i hi => (put_other t j c u hi).trans (h.2 i hi)⟩

theorem forward_cells (low high : Row) (j : Usize) {w u b f g} (hw : IsFactor w u) (hb : b + 2 ≤ 32) (l1 : j.val < low.val.length) (l2 : j.val < high.val.length)
    (hf : Good b low.val[j.val]! f) (hg : Good b high.val[j.val]! g) : inner.primes.forward_loop0_loop0_loop0_loop0 ⟨0#usize, inner.BATCH⟩ low high w j ⦃ r =>
      (Kept low r.1 j.val ∧ Kept high r.2 j.val) ∧ Good (b + 2) r.1.val[j.val]! (fun c => f c + g c * u) ∧ Good (b + 2) r.2.val[j.val]! fun c => f c - g c * u ⦄ := by
  unfold inner.primes.forward_loop0_loop0_loop0_loop0
  refine spec_mono (cells_loop _ (fun t : Row × Row => Kept low t.1 j.val ∧ Kept high t.2 j.val) (·.1.val[j.val]!) (·.2.val[j.val]!)
    (fun c e => Eight (b + 2) e (f c + g c * u)) (fun c e => Eight (b + 2) e (f c - g c * u)) _ ⟨⟨rfl, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ ?_ ?_)
    fun r ⟨a, k⟩ => ⟨a, fun c hc => (k c hc).1, fun c hc => (k c hc).2⟩
  · rintro c it it' ⟨lo, hi⟩ hc e ⟨k1, k2⟩ e1 e2
    have m1 : j.val < lo.val.length := k1.1 ▸ l1
    have m2 : j.val < hi.val.length := k2.1 ▸ l2
    simp only [inner.primes.forward_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, apart_eq]
    refine spec_bind (slice_at lo j m1) fun x ex => spec_bind (at_index x c hc) fun a ea => spec_bind (slice_at hi j m2) fun y ey => spec_bind (at_index y c hc) fun a' ea' =>
      spec_bind (cross_spec (x := a) (y := a') (f := f c.val) (g := g c.val) (b' := b) (by rw [ea, ex, e1]; exact hf _ hc) (by rw [ea', ey, e2]; exact hg _ hc) hw hb) fun ⟨p, q⟩ ⟨hp, hq⟩ =>
      put_spec lo j c p m1 hc _ fun bk z ez => put_spec hi j c q m2 hc _ fun bk' z' ez' => (spec_ok _).2 ?_
    rw [ez, ez']
    exact ⟨_, p, q, rfl, ⟨k1.put _ _, k2.put _ _⟩, hp, hq, put_at lo j c p m1 hc, put_at hi j c q m2 hc⟩
  · rintro it it' ⟨lo, hi⟩ e; simp [inner.primes.forward_loop0_loop0_loop0_loop0.body, e]

theorem backward_cells (low high : Row) (j m : Usize) {f g} (hm : m.val < 256) (l1 : j.val < low.val.length) (l2 : j.val < high.val.length)
    (hf : Good 2 low.val[j.val]! f) (hg : Good 2 high.val[j.val]! g) : inner.primes.backward_loop0_loop0_loop0_loop0 ⟨0#usize, inner.BATCH⟩ m low high j ⦃ r =>
      (Kept low r.1 j.val ∧ Kept high r.2 j.val) ∧ Good 2 r.1.val[j.val]! (fun c => f c + g c) ∧ Good 2 r.2.val[j.val]! fun c => (f c - g c) * -rho ^ brv m.val ⦄ := by
  obtain ⟨tb, et, ht⟩ := spec_imp_exists backward_table
  unfold inner.primes.backward_loop0_loop0_loop0_loop0
  refine spec_mono (cells_loop _ (fun t : Row × Row => Kept low t.1 j.val ∧ Kept high t.2 j.val) (·.1.val[j.val]!) (·.2.val[j.val]!)
    (fun c e => Eight 2 e (f c + g c)) (fun c e => Eight 2 e ((f c - g c) * -rho ^ brv m.val)) _ ⟨⟨rfl, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ ?_ ?_)
    fun r ⟨a, k⟩ => ⟨a, fun c hc => (k c hc).1, fun c hc => (k c hc).2⟩
  · rintro c it it' ⟨lo, hi⟩ hc e ⟨k1, k2⟩ e1 e2
    have m1 : j.val < lo.val.length := k1.1 ▸ l1
    have m2 : j.val < hi.val.length := k2.1 ▸ l2
    simp only [inner.primes.backward_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, apart_eq, et]
    refine spec_bind (slice_at lo j m1) fun x ex => spec_bind (at_index x c hc) fun a ea => spec_bind (slice_at hi j m2) fun y ey => spec_bind (at_index y c hc) fun a' ea' =>
      spec_bind (sum_gap (x := a) (y := a') (f := f c.val) (g := g c.val) (by rw [ea, ex, e1]; exact hf _ hc) (by rw [ea', ey, e2]; exact hg _ hc) _ _) fun ⟨s, d⟩ ⟨hs, hd⟩ =>
      spec_bind (less_spec 2#u32 (by simp) hs) fun p hp => spec_bind (at_index tb m hm) fun w ew => spec_bind (hd.times (ew ▸ ht _ hm)) fun q hq =>
      put_spec lo j c p m1 hc _ fun bk z ez => put_spec hi j c q m2 hc _ fun bk' z' ez' => (spec_ok _).2 ?_
    rw [ez, ez']
    exact ⟨_, p, q, rfl, ⟨k1.put _ _, k2.put _ _⟩, hp, hq, put_at lo j c p m1 hc, put_at hi j c q m2 hc⟩
  · rintro it it' ⟨lo, hi⟩ e; simp [inner.primes.backward_loop0_loop0_loop0_loop0.body, e]

def Rows (l : List inner.primes.Batch) (n b : ℕ) (f : ℕ → ℕ → W) : Prop := l.length = n ∧ ∀ i < n, Good b l[i]! (f · i)
/-- A loop over the places of two halves. -/
theorem halves_loop (body : Span × Row × Row → Result (ControlFlow (Span × Row × Row) (Row × Row))) (n : Usize) (low high : Row) {b F G}
    (l1 : low.val.length = n.val) (l2 : high.val.length = n.val)
    (hs : ∀ (j : Usize) it it' (lo hi : Row), j.val < n.val → nextOf it = ok (some j, it') → lo.val.length = n.val → hi.val.length = n.val →
      lo.val[j.val]! = low.val[j.val]! → hi.val[j.val]! = high.val[j.val]! → body (it, lo, hi) ⦃ r => ∃ lo' hi', r = cont (it', lo', hi') ∧
        (Kept lo lo' j.val ∧ Kept hi hi' j.val) ∧ Good b lo'.val[j.val]! (F · j.val) ∧ Good b hi'.val[j.val]! (G · j.val) ⦄)
    (hd : ∀ it it' t, nextOf it = ok (none, it') → body (it, t) = ok (done t)) :
    loop body (⟨0#usize, n⟩, low, high) ⦃ r => Rows r.1.val n.val b F ∧ Rows r.2.val n.val b G ⦄ := by
  refine spec_mono (places_loop _ (fun t : Row × Row => t.1.val.length = n.val ∧ t.2.val.length = n.val)
    (fun t m => if m % 2 = 0 then t.1.val[m / 2]! else t.2.val[m / 2]!) (2 * ·) (2 * · + 1) (fun j x => Good b x (F · j)) (fun j x => Good b x (G · j)) n _ ⟨l1, l2⟩
    (fun i _ j _ h => by omega) ?_ hd) fun r ⟨a, k, _⟩ => ⟨⟨a.1, fun i hi => by simpa using (k i hi).1⟩, a.2, fun i hi => ?_⟩
  · rintro j it it' ⟨lo, hi⟩ hj e ⟨m1, m2⟩ e1 e2
    have d : (2 * j.val + 1) / 2 = j.val := by omega
    simp only [Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left _ two_pos, Nat.mul_add_mod, Nat.reduceMod, one_ne_zero, if_false, d] at e1 e2 ⊢
    refine spec_mono (hs j it it' lo hi hj e m1 m2 e1 e2) ?_
    rintro _ ⟨lo', hi', rfl, ⟨k1, k2⟩, g1, g2⟩
    refine ⟨_, rfl, ⟨k1.1.trans m1, k2.1.trans m2⟩, g1, g2, fun m a b => ?_⟩
    split_ifs
    · exact k1.2 _ (by omega)
    · exact k2.2 _ (by omega)
  · have := (k i hi).2
    rwa [if_neg (by omega), show (2 * i + 1) / 2 = i by omega] at this

/-- One block of a list of 256 batches: its halves go in, and new halves come back. -/
theorem block_spec {β : Type} (a : Row) (ha : a.val.length = 256) (i1 i4 len : Usize) (h4 : i4.val = i1.val + 2 * len.val) (fit : i4.val ≤ 256)
    (k : (Row → Row) → (Row × Row) × (Row × Row → Row) → Result β) {post : β → Prop}
    (h : ∀ bk low high bk', low.val.length = len.val → high.val.length = len.val → (∀ j < len.val, low.val[j]! = a.val[i1.val + j]! ∧ high.val[j]! = a.val[i1.val + j + len.val]!) →
      (∀ lo hi : Row, lo.val.length = len.val → hi.val.length = len.val → let r := bk (bk' (lo, hi))
        r.val.length = 256 ∧ (∀ j < len.val, r.val[i1.val + j]! = lo.val[j]! ∧ r.val[i1.val + j + len.val]! = hi.val[j]!) ∧
          ∀ m, m < i1.val ∨ i4.val ≤ m → r.val[m]! = a.val[m]!) → k bk ((low, high), bk') ⦃ post ⦄) :
    (do let (s, bk) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice inner.primes.Batch) a ⟨i1, i4⟩
        let x ← core.slice.Slice.split_at_mut s len
        k bk x) ⦃ post ⦄ := by
  step as ⟨s, back, s0, s1, s2⟩
  have sl : s.val.length = 2 * len.val := by scalar_tac
  have sv (t : ℕ) (ht : t < 2 * len.val) : s.val[t]! = a.val[i1.val + t]! := by rw [s0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
  step as ⟨x, t0, t1, t2, t3, t4⟩
  obtain ⟨⟨low, high⟩, back'⟩ := x
  dsimp only at t0 t1 t2 t3 t4
  refine h back low high back' t0 (by scalar_tac) (fun j hj => ⟨?_, ?_⟩) fun lo hi l0 h0 => ?_
  · rw [← sv j (by omega), t2]; simp [List.getElem!_eq_getElem?_getD, hj]
  · rw [add_assoc, ← sv _ (by omega), t3]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop, add_comm]
  · have e : (back (back' (lo, hi))).val = a.val.setSlice! i1.val (lo.val ++ hi.val) := by rw [s2, Slice.setSlice!_val, (t4 lo hi l0 (by scalar_tac)).1]
    have ln : (lo.val ++ hi.val).length = 2 * len.val := by simp; omega
    intro r
    refine ⟨by rw [e]; simp [ha], fun j hj => ⟨?_, ?_⟩, fun m hm => ?_⟩
    · rw [e, List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getElem!_eq_getElem?_getD]
    · rw [e, List.getElem!_setSlice!_middle _ _ _ _ (by omega), List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
        ← List.getElem!_eq_getElem?_getD]
      congr 1; omega
    · rw [e]
      rcases hm with hm | hm
      · exact List.getElem!_setSlice!_prefix _ _ _ _ hm
      · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)

/-- A loop over the blocks of a layer, with a further part of the state. -/
theorem blocks_loop {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (row : σ → Row) (J : ℕ → σ → Prop) (n : Usize) (len : ℕ) (s : σ) {b b' old new}
    (fit : 2 * len * n.val = 256) (h : Rows (row s).val 256 b old) (h0 : J 0 s)
    (hs : ∀ (k : Usize) it it' t, k.val < n.val → nextOf it = ok (some k, it') → J k.val t → (row t).val.length = 256 → 2 * len * k.val + 2 * len ≤ 256 →
      (∀ m < 256, 2 * len * k.val ≤ m → Good b (row t).val[m]! (old · m)) → body (it, t) ⦃ r => ∃ t', r = cont (it', t') ∧ J (k.val + 1) t' ∧ (row t').val.length = 256 ∧
        (∀ j < len, Good b' (row t').val[2 * len * k.val + j]! (new · (2 * len * k.val + j)) ∧ Good b' (row t').val[2 * len * k.val + j + len]! (new · (2 * len * k.val + j + len))) ∧
        ∀ m, m < 2 * len * k.val ∨ 2 * len * k.val + 2 * len ≤ m → (row t').val[m]! = (row t).val[m]! ⦄)
    (hd : ∀ it it' t, nextOf it = ok (none, it') → body (it, t) = ok (done t)) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => Rows (row r).val 256 b' new ∧ J n.val r ⦄ := by
  refine index_loop _ (fun k t => J k t ∧ (row t).val.length = 256 ∧ ∀ m < 256, if m < 2 * len * k then Good b' (row t).val[m]! (new · m) else Good b (row t).val[m]! (old · m))
    _ _ _ _ (by simp) ⟨h0, h.1, fun m hm => by simpa using h.2 m hm⟩ ?_ ?_
  · rintro k it it' t hk e ⟨h1, h2, h3⟩
    have le : 2 * len * k.val + 2 * len ≤ 256 := by have := Nat.mul_le_mul_left (2 * len) (show k.val + 1 ≤ n.val by omega); rwa [fit, mul_add, mul_one] at this
    refine spec_mono (hs k it it' t hk e h1 h2 le fun m hm c => by have := h3 m hm; rwa [if_neg (by omega)] at this) ?_
    rintro _ ⟨t', rfl, j', l', g, o⟩
    refine ⟨_, rfl, j', l', fun m hm => ?_⟩
    have := h3 m hm
    rw [mul_add, mul_one]
    generalize 2 * len * k.val = a at *
    by_cases c : m < a ∨ a + 2 * len ≤ m
    · rw [o m c]; split_ifs at this ⊢ <;> first | exact this | omega
    rw [if_pos (by omega)]
    by_cases c' : m < a + len
    · have := (g (m - a) (by omega)).1; rwa [show a + (m - a) = m by omega] at this
    · have := (g (m - a - len) (by omega)).2; rwa [show a + (m - a - len) + len = m by omega] at this
  · rintro it it' t e ⟨h1, h2, h3⟩
    rw [hd it it' t e]
    exact (spec_ok _).2 ⟨_, rfl, ⟨h2, fun m hm => by have := h3 m hm; rwa [if_pos (fit ▸ hm)] at this⟩, h1⟩

theorem Good.congr {b x f g} (h : Good b x f) (e : ∀ c < 4, f c = g c) : Good b x g := fun c hc => e c hc ▸ h c hc
theorem Rows.congr {l n b f g} (h : Rows l n b f) (e : ∀ c < 4, ∀ i < n, f c i = g c i) : Rows l n b g := ⟨h.1, fun i hi => (h.2 i hi).congr fun c hc => e c hc i hi⟩
theorem layer_facts : ∀ β < 8, 2 * (128 / 2 ^ β) * 2 ^ β = 256 ∧ 0 < 128 / 2 ^ β ∧ 2 ^ β ≤ 128 ∧ 256 / (2 * (128 / 2 ^ β)) = 2 ^ β ∧ 128 / 2 ^ β ≤ 128 ∧
    128 / 2 ^ β / 2 = 128 / 2 ^ (β + 1) ∧ 2 * (128 / 2 ^ β) = 256 / 2 ^ β ∧ 128 / 2 ^ β = 256 / 2 ^ (β + 1) := by decide

theorem forward_layer (a : Row) (c len : Usize) {β b : ℕ} {x : ℕ → ℕ → W} (hβ : β < 8) (hl : len.val = 128 / 2 ^ β) (hc : c.val = 2 ^ β) (hb : b + 2 ≤ 32)
    (h : Rows a.val 256 b fun l => level rho (x l) β (2 * len.val)) :
    inner.primes.forward_loop0_loop0 ⟨0#usize, c⟩ a len ⦃ r => Rows r.val 256 (b + 2) fun l => level rho (x l) (β + 1) len.val ⦄ := by
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := layer_facts β hβ
  rw [← hl] at f1 f2 f4 f5
  obtain ⟨tb, et, ht⟩ := spec_imp_exists forward_table
  have big := @usize_big
  have dv := degree_val
  unfold inner.primes.forward_loop0_loop0
  refine spec_mono (blocks_loop _ id (fun _ _ => True) c len.val a (hc ▸ f1) h trivial ?_ ?_) fun _ h => h.1
  · intro k it it' t hk e _ lt le old
    simp only [inner.primes.forward_loop0_loop0.body, e, bind_tc_ok, et, id] at lt old ⊢
    step as ⟨i, hi⟩
    have m1 : i.val * k.val = 2 * len.val * k.val := by rw [hi]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have m2 : i2.val * i3.val = 2 * len.val * k.val + 2 * len.val := by rw [e2, e3]; ring
    step as ⟨i4, e4⟩
    rw [m1] at e1; rw [m2] at e4
    refine block_spec t lt i1 i4 len (by omega) (by omega) _ fun bk low high bk' l1 l2 hv back => ?_
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    rw [dv, e5, f4] at e6
    step as ⟨i7, e7⟩
    refine spec_bind (at_index tb i7 (by simp; omega)) fun w ew => ?_
    have hw : IsFactor w (rho ^ brv (2 ^ β + k.val)) := by rw [ew, e7, e6]; exact ht _ (by omega)
    unfold inner.primes.forward_loop0_loop0_loop0
    refine spec_bind (halves_loop (b := b + 2) (F := fun l j => level rho (x l) (β + 1) len.val (i1.val + j))
      (G := fun l j => level rho (x l) (β + 1) len.val (i1.val + j + len.val)) _ len low high l1 l2 ?_ ?_) fun ⟨lo, hi⟩ ⟨g1, g2⟩ => ?_
    · intro j it it' lo hi hj e n1 n2 q1 q2
      simp only [inner.primes.forward_loop0_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (forward_cells lo hi j (f := fun l => level rho (x l) β (2 * len.val) (i1.val + j.val)) (g := fun l => level rho (x l) β (2 * len.val) (i1.val + j.val + len.val)) hw hb (by omega) (by omega) (by rw [q1, (hv _ hj).1]; exact old _ (by omega) (by omega))
        (by rw [q2, (hv _ hj).2]; exact old _ (by omega) (by omega))) fun ⟨lo', hi'⟩ ⟨kp, p1, p2⟩ => (spec_ok _).2 ⟨_, _, rfl, kp, p1.congr fun l _ => ?_, p2.congr fun l _ => ?_⟩
      · rw [e1]; exact (level_step rho_half (x l) hβ (by omega) hj).1.symm
      · rw [e1]; exact (level_step rho_half (x l) hβ (by omega) hj).2.symm
    · rintro it it' ⟨lo, hi⟩ e; simp [inner.primes.forward_loop0_loop0_loop0.body, e]
    · obtain ⟨r1, r2, r3⟩ := back lo hi g1.1 g2.1
      exact (spec_ok _).2 ⟨_, rfl, r1, fun j hj => by rw [← e1, (r2 j hj).1, (r2 j hj).2]; exact ⟨g1.2 j hj, g2.2 j hj⟩, fun m hm => r3 m (by omega)⟩
  · intro it it' t e; simp [inner.primes.forward_loop0_loop0.body, e]

/-- The layers from number β up to number γ, which is not run. -/
theorem forward_spec (a : Row) (len last : Usize) {β γ b : ℕ} {x : ℕ → ℕ → W} (hβ : β ≤ γ) (hγ : γ ≤ 8) (hl : len.val = 128 / 2 ^ β) (hc : last.val = 256 / 2 ^ γ)
    (hb : b + 2 * (γ - β) ≤ 32) (h : Rows a.val 256 b fun l => level rho (x l) β (256 / 2 ^ β)) :
    inner.primes.forward a len last ⦃ r => Rows r.val 256 (b + 2 * (γ - β)) fun l => level rho (x l) γ (256 / 2 ^ γ) ⦄ := by
  unfold inner.primes.forward inner.primes.forward_loop0
  refine loop.spec_decr_nat (fun z => z.2.val) (fun z => ∃ δ, β ≤ δ ∧ δ ≤ γ ∧ z.2.val = 128 / 2 ^ δ ∧
    Rows z.1.val 256 (b + 2 * (δ - β)) fun l => level rho (x l) δ (256 / 2 ^ δ)) _ _ _ ?_ ⟨β, le_rfl, hβ, hl, by simpa using h⟩
  rintro ⟨s, m⟩ ⟨δ, h0, h1, h2, h3⟩
  dsimp only at h2 h3
  have cmp : ∀ γ ≤ 8, ∀ δ ≤ γ, (256 / 2 ^ γ ≤ 128 / 2 ^ δ ↔ δ < γ) := by decide
  have := cmp γ hγ δ h1
  have dv := degree_val
  unfold inner.primes.forward_loop0.body
  dsimp only
  split
  · next ge =>
    have lt : δ < γ := this.1 (by rw [← hc, ← h2]; scalar_tac)
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := layer_facts δ (by omega)
    have := @usize_big
    step as ⟨i, hi⟩
    step as ⟨c, hc'⟩
    step with forward_layer s c m (x := x) (β := δ) (b := b + 2 * (δ - β)) (by omega) h2 (by rw [hc', dv, hi, h2, f4]) (by omega) (by rw [h2, f7]; exact h3) as ⟨t, ht⟩
    step as ⟨m', hm'⟩
    refine ⟨⟨δ + 1, by omega, lt, by rw [hm', h2, f6], ?_⟩, by omega⟩
    rw [← f8, ← h2, show b + 2 * (δ + 1 - β) = b + 2 * (δ - β) + 2 by omega]; exact ht
  · next ge =>
    obtain rfl : δ = γ := by
      by_contra c
      have := this.2 (by omega)
      exact ge (by rw [← hc, ← h2] at this; scalar_tac)
    exact (spec_ok _).2 h3

theorem turn_back : ∀ β < 8, ∀ k < 2 ^ β, brv (2 ^ β + k) + brv (2 * 2 ^ β - k - 1) = 256 := by decide +kernel
theorem backward_layer (a : Row) (c m len : Usize) {β : ℕ} {x : ℕ → ℕ → W} {z : W} (hβ : β < 8) (hl : len.val = 128 / 2 ^ β) (hc : c.val = 2 ^ β) (hm : m.val = 2 * 2 ^ β)
    (h : Rows a.val 256 2 fun l n => z * level rho (x l) (β + 1) len.val n) : inner.primes.backward_loop0_loop0 ⟨0#usize, c⟩ a m len ⦃ r =>
      Rows r.1.val 256 2 (fun l n => 2 * z * level rho (x l) β (2 * len.val) n) ∧ r.2.val = 2 ^ β ⦄ := by
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := layer_facts β hβ
  rw [← hl] at f1 f2 f4 f5
  have big := @usize_big
  unfold inner.primes.backward_loop0_loop0
  refine spec_mono (blocks_loop _ (·.1) (fun k (t : Row × Usize) => t.2.val = 2 * 2 ^ β - k) c len.val (a, m) (hc ▸ f1) h hm ?_ ?_) fun _ h => ⟨h.1, by rw [h.2, hc]; omega⟩
  · rintro k it it' ⟨t, n⟩ hk e hn lt le old
    simp only [inner.primes.backward_loop0_loop0.body, e, bind_tc_ok] at hn lt old ⊢
    have : 1 ≤ n.val := by omega
    step as ⟨n', en⟩
    step as ⟨i, hi⟩
    have m1 : i.val * k.val = 2 * len.val * k.val := by rw [hi]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have m2 : i2.val * i3.val = 2 * len.val * k.val + 2 * len.val := by rw [e2, e3]; ring
    step as ⟨i4, e4⟩
    rw [m1] at e1; rw [m2] at e4
    refine block_spec t lt i1 i4 len (by omega) (by omega) _ fun bk low high bk' l1 l2 hv back => ?_
    have inv : rho ^ brv (2 ^ β + k.val) * rho ^ brv n'.val = -1 := by rw [← pow_add, en, hn, turn_back β hβ _ (by omega), rho_half]
    unfold inner.primes.backward_loop0_loop0_loop0
    refine spec_bind (halves_loop (b := 2) (F := fun l j => 2 * z * level rho (x l) β (2 * len.val) (i1.val + j))
      (G := fun l j => 2 * z * level rho (x l) β (2 * len.val) (i1.val + j + len.val)) _ len low high l1 l2 ?_ ?_) fun ⟨lo, hi⟩ ⟨g1, g2⟩ => ?_
    · intro j it it' lo hi hj e n1 n2 q1 q2
      simp only [inner.primes.backward_loop0_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (backward_cells lo hi j n' (f := fun l => z * level rho (x l) (β + 1) len.val (i1.val + j.val))
        (g := fun l => z * level rho (x l) (β + 1) len.val (i1.val + j.val + len.val)) (by omega) (by omega) (by omega) (by rw [q1, (hv _ hj).1]; exact old _ (by omega) (by omega))
        (by rw [q2, (hv _ hj).2]; exact old _ (by omega) (by omega))) fun ⟨lo', hi'⟩ ⟨kp, p1, p2⟩ => (spec_ok _).2 ⟨_, _, rfl, kp, p1.congr fun l _ => ?_, p2.congr fun l _ => ?_⟩
      all_goals
        obtain ⟨s1, s2⟩ := level_step rho_half (x l) hβ (show k.val < 2 ^ β by omega) hj
        rw [e1, s1, s2]
      · ring
      · linear_combination (-2 * z * level rho (x l) β (2 * len.val) (2 * len.val * k.val + j.val + len.val)) * inv
    · rintro it it' ⟨lo, hi⟩ e; simp [inner.primes.backward_loop0_loop0_loop0.body, e]
    · obtain ⟨r1, r2, r3⟩ := back lo hi g1.1 g2.1
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, r1, fun j hj => by rw [← e1, (r2 j hj).1, (r2 j hj).2]; exact ⟨g1.2 j hj, g2.2 j hj⟩, fun m hm => r3 m (by omega)⟩
  · rintro it it' ⟨t, n⟩ e; simp [inner.primes.backward_loop0_loop0.body, e]

theorem backward_rows (a : Row) {g : ℕ → ℕ → W} (h : Rows a.val 256 2 fun c => ntt (g c)) : inner.primes.backward a ⦃ r => Rows r.val 256 2 fun c i => 256 * g c i ⦄ := by
  have dv := degree_val
  unfold inner.primes.backward inner.primes.backward_loop0
  refine loop.spec_decr_nat (fun z => z.2.1.val) (fun z => ∃ δ ≤ 8, z.2.1.val = 2 ^ δ ∧ z.2.2.val = 256 / 2 ^ δ ∧
    Rows z.1.val 256 2 fun l n => 2 ^ (8 - δ) * level rho (g l) δ (256 / 2 ^ δ) n) _ _ _ ?_ ⟨8, le_rfl, dv, rfl, h.congr fun c _ i _ => by simp [ntt]⟩
  rintro ⟨s, m, len⟩ ⟨δ, h0, h1, h2, h3⟩
  dsimp only at h1 h2 h3
  unfold inner.primes.backward_loop0.body
  dsimp only
  split
  · next lt =>
    obtain ⟨β, rfl⟩ : ∃ β, δ = β + 1 := by
      cases δ with
      | zero => exact absurd (show len.val < params.DEGREE.val by scalar_tac) (by rw [h2, dv]; simp)
      | succ β => exact ⟨β, rfl⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := layer_facts β (by omega)
    rw [← f8] at h2 h3
    have := @usize_big
    step as ⟨i, hi⟩
    step as ⟨c, hc'⟩
    step with backward_layer s c m len (x := g) (β := β) (z := 2 ^ (8 - (β + 1))) (by omega) h2 (by rw [hc', dv, hi, h2, f4]) (by rw [h1]; ring) (by rw [h2]; exact h3) as ⟨t, m', ht, hm'⟩
    step as ⟨len', hl'⟩
    refine ⟨⟨β, by omega, hm', by rw [hl', h2, ← f7, mul_comm], ?_⟩, by rw [hm', h1, pow_succ]; have := Nat.two_pow_pos β; omega⟩
    rw [← f7, ← h2, show 8 - β = 8 - (β + 1) + 1 by omega, pow_succ' (2 : W)]; exact ht
  · next ge =>
    obtain rfl : δ = 0 := by
      by_contra c
      have : ∀ δ ≤ 8, δ ≠ 0 → 256 / 2 ^ δ < 256 := by decide
      have := this δ h0 c
      exact ge (by scalar_tac)
    exact (spec_ok _).2 (h3.congr fun c _ i hi => by rw [pow_zero, Nat.div_one, level_zero _ hi]; norm_num)

end Refine.GlazeSamples.Inner.Own
