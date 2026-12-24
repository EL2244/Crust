import Refine.GlazeSamples.Proof.Inner.Layers
/-! # The values of short elements -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset
open MoulinUnaided.Ring (big)
open ControlFlow
open GlazeLasting.Ring (level level_step level_zero)
open Refine.Moulin.Slots (brv)

/-- Two places of one list change. -/
def Both {T : Type} [Inhabited T] (s t : Slice (Four T)) (p q : ℕ) : Prop := t.val.length = s.val.length ∧ ∀ m, m ≠ p → m ≠ q → t.val[m]! = s.val[m]!
theorem both_put {T : Type} [Inhabited T] {s t : Slice (Four T)} (p q c : Usize) (u v : T) (h : Both s t p.val q.val) (ne : p.val ≠ q.val) (hp : p.val < t.val.length)
    (hq : q.val < t.val.length) (hc : c.val < 4) : let t' := put (put t p c u) q c v; Both s t' p.val q.val ∧
      (∀ k, (t'.val[p.val]!).val[k]! = if k = c.val then u else (t.val[p.val]!).val[k]!) ∧ ∀ k, (t'.val[q.val]!).val[k]! = if k = c.val then v else (t.val[q.val]!).val[k]! :=
  ⟨⟨by rw [put_len, put_len, h.1], fun m a b => by rw [put_other _ _ _ _ b, put_other _ _ _ _ a, h.2 m a b]⟩, fun k => by rw [put_other _ _ _ _ ne, put_at _ _ _ _ hp hc],
    fun k => by rw [put_at _ _ _ _ (by rw [put_len]; exact hq) hc, put_other _ _ _ _ ne.symm]⟩
theorem Eight.paired {b x f} {y : Two} (h : Eight b x f) (e : ∀ k < 8, half y k = x.val[k]!.val) : Paired b y f := fun k => by rw [e k k.2]; exact h k

theorem short_first (x : Slice I32) (at_ : Std.Array Usize 4#usize) (room : Row) (n : Usize) (hn : n.val = 128) (hr : room.length = 256)
    (ha : ∀ c < 4, at_.val[c]!.val + 256 ≤ x.length) (hx : ∀ v ∈ x.val, |v.val| ≤ 2 ^ 24) : inner.primes.short_loop0 ⟨0#usize, n⟩ x at_ room ⦃ r =>
      Rows r.val 256 4 fun c => level rho (fun t => (x.val[at_.val[c]!.val + t]!.val : W)) 1 128 ⦄ := by
  obtain ⟨tb, et, ht⟩ := spec_imp_exists forward_table
  have dv := degree_val
  have xl : x.length ≤ Usize.max := x.property
  let X : ℕ → ℕ → W := fun (c t : ℕ) => (x.val[at_.val[c]!.val + t]!.val : W)
  unfold inner.primes.short_loop0
  refine spec_mono (places_loop _ (fun t : Row => t.val.length = 256) (·.val[·]!) id (128 + ·) (fun j b => Good 4 b fun c => level rho (X c) 1 128 j)
    (fun j b => Good 4 b fun c => level rho (X c) 1 128 (128 + j)) n _ hr (fun i _ j _ h => by simp only [id]; omega) ?_ ?_) fun r ⟨a, k, _⟩ => ⟨a, fun i hi => ?_⟩
  · intro i it it' t hi e lt _ _
    simp only [inner.primes.short_loop0.body, e, bind_tc_ok, id]
    unfold inner.primes.short_loop0_loop0
    refine spec_bind (cells_loop _ (fun s : Row => Both t s i.val (128 + i.val)) (·.val[i.val]!) (·.val[128 + i.val]!) (fun c z => Eight 4 z (level rho (X c) 1 128 i.val))
      (fun c z => Eight 4 z (level rho (X c) 1 128 (128 + i.val))) _ ⟨rfl, fun _ _ _ => rfl⟩ ?_ ?_)
      fun r ⟨a, k⟩ => (spec_ok _).2 ⟨_, rfl, a.1.trans lt, fun c hc => (k c hc).1, fun c hc => (k c hc).2, a.2⟩
    · intro c it it' s hc e hs _ _
      have ls : s.val.length = 256 := hs.1.trans lt
      have := ha _ hc
      simp only [inner.primes.short_loop0_loop0.body, e, bind_tc_ok, apart_eq, et, lift]
      refine spec_bind (at_index at_ c hc) fun a ea => ?_
      rw [← ea] at this
      step as ⟨i2, e2⟩
      refine spec_bind (slice_at x i2 (by scalar_tac)) fun u eu => spec_bind (at_index at_ c hc) fun a' ea' => ?_
      obtain rfl : a = a' := ea.trans ea'.symm
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      have mem (j : Usize) (h : j.val < x.val.length) : |x.val[j.val]!.val| ≤ 2 ^ 24 := hx _ (by rw [getElem!_pos x.val _ h]; exact List.getElem_mem _)
      refine spec_bind (slice_at x i7 (by scalar_tac)) fun v ev => spec_bind (lifted_pair u v (eu ▸ mem _ (by scalar_tac)) (ev ▸ mem _ (by scalar_tac))) fun ⟨lo, hi⟩ ⟨h1, h2⟩ =>
        spec_bind (at_index tb 1#usize (by simp)) fun w ew => spec_bind (cross_spec h1 h2 (ew ▸ ht 1 (by omega)) (by omega)) fun ⟨p, q⟩ ⟨hp, hq⟩ =>
        put_spec s i c p (by omega) hc _ fun bk z ez => ?_
      step as ⟨i9, e9⟩
      step as ⟨i10, e10⟩
      have e10 : i10.val = 128 + i.val := by omega
      rw [ez]
      refine put_spec _ i10 c q (by rw [put_len]; omega) hc _ fun bk' z' ez' => (spec_ok _).2 ?_
      rw [ez', ← e10]
      obtain ⟨s1, s2⟩ := level_step rho_half (X c.val) (β := 0) (s := 128) (b := 0) (i := i.val) (by omega) (by omega) (by omega)
      simp only [mul_zero, zero_add, pow_zero, add_zero, level_zero (psi := rho) _ (show i.val < 256 by omega), level_zero (psi := rho) _ (show i.val + 128 < 256 by omega),
        show 2 * 128 = 256 by rfl] at s1 s2
      have xu : X c.val i.val = (u.val : W) := by rw [eu, e2, ea]
      have xv : X c.val (i.val + 128) = (v.val : W) := by rw [ev, show i7.val = a.val + (i.val + 128) by omega, ea]
      obtain ⟨b1, b2, b3⟩ := both_put i i10 c p q (e10 ▸ hs) (by omega) (by omega) (by omega) hc
      exact ⟨_, p, q, rfl, b1, by rw [s1, xu, xv]; exact hp, by rw [e10, add_comm, s2, xu, xv]; exact hq, b2, b3⟩
    · intro it it' t e; simp [inner.primes.short_loop0_loop0.body, e]
  · intro it it' t e; simp [inner.primes.short_loop0.body, e]
  · by_cases c : i < 128
    · exact (k i (by omega)).1
    · have := (k (i - 128) (by omega)).2; rwa [show 128 + (i - 128) = i by omega] at this

theorem short_last (room : Row) (out : Slice inner.primes.Pairs) (step n : Usize) {X : ℕ → ℕ → W} (hn : n.val = 128) (h : Rows room.val 256 16 fun c => level rho (X c) 7 2)
    (h1 : 1 ≤ step.val) (h2 : step.val ≤ 2 ^ 10) (ho : step.val * 255 < out.length) : inner.primes.short_loop1 ⟨0#usize, n⟩ room out step ⦃ r => r.length = out.length ∧
      (∀ i < 256, ∀ c < 4, Paired 18 (r.val[step.val * i]!).val[c]! (ntt (X c) i)) ∧ ∀ j, (∀ i < 256, j ≠ step.val * i) → r.val[j]! = out.val[j]! ⦄ := by
  obtain ⟨tb, et, ht⟩ := spec_imp_exists forward_table
  have dv := degree_val
  have big := @usize_big
  have inj {i j : ℕ} (h : i ≠ j) : step.val * i ≠ step.val * j := fun e => h (Nat.eq_of_mul_eq_mul_left (by omega) e)
  unfold inner.primes.short_loop1
  refine spec_mono (places_loop _ (fun t : Slice inner.primes.Pairs => t.val.length = out.val.length) (·.val[·]!) (fun i => step.val * (2 * i)) (fun i => step.val * (2 * i + 1))
    (fun j b => ∀ c < 4, Paired 18 b.val[c]! (ntt (X c) (2 * j))) (fun j b => ∀ c < 4, Paired 18 b.val[c]! (ntt (X c) (2 * j + 1))) n _ rfl
    (fun i _ j _ h => ⟨inj (by omega), inj (by omega), inj (by omega), inj (by omega)⟩) ?_ ?_)
    fun r ⟨a, k, o⟩ => ⟨a, fun i hi => ?_, fun j hj => o j fun i hi => ⟨hj _ (by omega), hj _ (by omega)⟩⟩
  · intro i it it' t hi e lt _ _
    simp only [inner.primes.short_loop1.body, e, bind_tc_ok]
    unfold inner.primes.short_loop1_loop0
    refine spec_bind (cells_loop _ (fun s : Slice inner.primes.Pairs => Both t s (step.val * (2 * i.val)) (step.val * (2 * i.val + 1))) (·.val[step.val * (2 * i.val)]!)
      (·.val[step.val * (2 * i.val + 1)]!) (fun c z => Paired 18 z (ntt (X c) (2 * i.val))) (fun c z => Paired 18 z (ntt (X c) (2 * i.val + 1))) _ ⟨rfl, fun _ _ _ => rfl⟩ ?_ ?_)
      fun r ⟨a, k⟩ => (spec_ok _).2 ⟨_, rfl, a.1.trans lt, fun c hc => (k c hc).1, fun c hc => (k c hc).2, a.2⟩
    · intro c it it' s hc e hs _ _
      have ls : s.val.length = out.val.length := hs.1.trans lt
      have lr := h.1
      have top : step.val * (2 * i.val + 1) ≤ step.val * 255 := Nat.mul_le_mul_left _ (by omega)
      have ex : step.val * (2 * i.val + 1) = step.val * (2 * i.val) + step.val := by ring
      have ol : out.length = out.val.length := rfl
      simp only [inner.primes.short_loop1_loop0.body, e, bind_tc_ok, apart_eq, et]
      step as ⟨i1, e1⟩
      refine spec_bind (slice_at room i1 (by omega)) fun b eb => spec_bind (at_index b c hc) fun a ea => ?_
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      refine spec_bind (slice_at room i3 (by omega)) fun b' eb' => spec_bind (at_index b' c hc) fun a' ea' => ?_
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      have g1 : Eight 16 a (level rho (X c.val) 7 2 (2 * i.val)) := by rw [ea, eb, e1]; exact h.2 _ (by omega) _ hc
      have g2 : Eight 16 a' (level rho (X c.val) 7 2 (2 * i.val + 1)) := by rw [ea', eb', e3, e2]; exact h.2 _ (by omega) _ hc
      refine spec_bind (at_index tb i5 (by simp; omega)) fun w ew => spec_bind (cross_spec g1 g2 (ew ▸ ht _ (by omega)) (by omega)) fun ⟨lo, hi⟩ ⟨hp, hq⟩ =>
        spec_bind (paired_spec lo) fun p ep => spec_bind (paired_spec hi) fun q eq => ?_
      step as ⟨i6, e6⟩
      have m7 : i6.val * i.val = step.val * (2 * i.val) := by rw [e6]; ring
      step as ⟨i7, e7⟩
      rw [m7] at e7
      refine put_spec s i7 c p (by omega) hc _ fun bk z ez => ?_
      step as ⟨i8, e8⟩
      step as ⟨i9, e9⟩
      have m10 : step.val * i9.val = step.val * (2 * i.val + 1) := by rw [e9, e8]
      step as ⟨i10, e10⟩
      rw [m10] at e10
      rw [ez]
      refine put_spec _ i10 c q (by rw [put_len]; omega) hc _ fun bk' z' ez' => (spec_ok _).2 ?_
      rw [ez', ← e10, ← e7]
      obtain ⟨s1, s2⟩ := level_step rho_half (X c.val) (β := 7) (s := 1) (b := i.val) (i := 0) (by omega) (by omega) (by omega)
      simp only [mul_one, add_zero, show 2 ^ 7 + i.val = i5.val by omega] at s1 s2
      obtain ⟨b1, b2, b3⟩ := both_put i7 i10 c p q (e10 ▸ e7 ▸ hs) (by omega) (by omega) (by omega) hc
      exact ⟨_, p, q, rfl, b1, by rw [ntt, s1]; exact hp.paired ep, by rw [ntt, s2]; exact hq.paired eq, b2, b3⟩
    · intro it it' t e; simp [inner.primes.short_loop1_loop0.body, e]
  · intro it it' t e; simp [inner.primes.short_loop1.body, e]
  · rcases Nat.mod_two_eq_zero_or_one i with c | c
    · have := (k (i / 2) (by omega)).1; rwa [show 2 * (i / 2) = i by omega] at this
    · have := (k (i / 2) (by omega)).2; rwa [show 2 * (i / 2) + 1 = i by omega] at this

theorem short_spec (x : Slice I32) (at_ : Std.Array Usize 4#usize) (room : Slice inner.primes.Batch) (out : Slice inner.primes.Pairs) (step : Usize)
    (hr : room.length = 256) (ha : ∀ c < 4, at_.val[c]!.val + 256 ≤ x.length) (hx : ∀ v ∈ x.val, |v.val| ≤ 2 ^ 24) (h1 : 1 ≤ step.val) (h2 : step.val ≤ 2 ^ 10)
    (ho : step.val * 255 < out.length) : inner.primes.short x at_ room out step ⦃ r => r.1.length = 256 ∧ r.2.length = out.length ∧
      (∀ i < 256, ∀ c < 4, Paired 18 (r.2.val[step.val * i]!).val[c]! (ntt (fun t => (x.val[at_.val[c]!.val + t]!.val : W)) i)) ∧
      ∀ j, (∀ i < 256, j ≠ step.val * i) → r.2.val[j]! = out.val[j]! ⦄ := by
  have dv := degree_val
  unfold inner.primes.short
  step as ⟨i, hi⟩
  refine spec_bind (short_first x at_ room i (by omega) hr ha hx) fun r1 g1 => ?_
  step as ⟨i1, hi1⟩
  refine spec_bind (forward_spec r1 i1 2#usize (β := 1) (γ := 7) (b := 4) (by omega) (by omega) (by omega) rfl (by omega) g1) fun r2 g2 => ?_
  step as ⟨i2, hi2⟩
  exact spec_bind (short_last r2 out step i2 (by omega) g2 h1 h2 ho) fun o ho => (spec_ok _).2 ⟨g2.1, ho⟩
end Refine.GlazeSamples.Inner.Own
