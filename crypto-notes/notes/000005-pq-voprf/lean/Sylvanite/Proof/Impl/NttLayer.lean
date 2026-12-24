import Sylvanite.Gen.Ntt
import Sylvanite.Proof.Impl.Zq
import Sylvanite.Proof.Impl.NttMath
/-! The butterfly layers and the entrywise passes of ntt.rs. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
open NttMath
variable {z : zq.Zq} {q B : ℕ}

/-- (x', y') is (f, g) of (x, y) entry by entry, below C. -/
structure Pair (q C : ℕ) (f g : ZMod q → ZMod q → ZMod q) (x y x' y' : List U64) : Prop where
  lx : x'.length = x.length
  ly : y'.length = x.length
  val : ∀ j < x.length, x'[j]!.val < C ∧ y'[j]!.val < C ∧
    vw q x' j = f (vw q x j) (vw q y j) ∧ vw q y' j = g (vw q x j) (vw q y j)

structure Part (q C : ℕ) (f g : ZMod q → ZMod q → ZMod q) (x y x' y' : List U64) (n : ℕ) : Prop where
  lx : x'.length = x.length
  ly : y'.length = x.length
  rest : ∀ j, n ≤ j → x'[j]! = x[j]! ∧ y'[j]! = y[j]!
  val : ∀ j < n, x'[j]!.val < C ∧ y'[j]!.val < C ∧
    vw q x' j = f (vw q x j) (vw q y j) ∧ vw q y' j = g (vw q x j) (vw q y j)

theorem Part.start {C f g} {x y : List U64} (h : y.length = x.length) : Part q C f g x y x y 0 :=
  ⟨rfl, h, fun _ _ => ⟨rfl, rfl⟩, by simp⟩

theorem Part.done {C f g n} {x y x' y' : List U64} (h : Part q C f g x y x' y' n) (hn : x.length ≤ n) :
    Pair q C f g x y x' y' := ⟨h.lx, h.ly, fun j hj => h.val j (by omega)⟩

theorem Part.step {C f g n} {x y x' y' : List U64} (h : Part q C f g x y x' y' n) (hn : n < x.length)
    {u v : U64} (hu : u.val < C) (hv : v.val < C) (eu : (u.val : ZMod q) = f (vw q x n) (vw q y n))
    (ev : (v.val : ZMod q) = g (vw q x n) (vw q y n)) :
    Part q C f g x y (x'.set n u) (y'.set n v) (n + 1) := by
  have l1 : n < x'.length := h.lx ▸ hn
  have l2 : n < y'.length := h.ly ▸ hn
  refine ⟨by simp [h.lx], by simp [h.ly], fun j hj => ?_, fun j hj => ?_⟩
  · rw [get_set _ _ l1, get_set _ _ l2, if_neg (by omega), if_neg (by omega)]; exact h.rest j (by omega)
  · rw [get_set _ _ l1, get_set _ _ l2, vw_set _ _ _ l1, vw_set _ _ _ l2]
    split_ifs with e
    · subst e; exact ⟨hu, hv, eu, ev⟩
    · exact h.val j (by omega)

/-- The first n blocks of 2k entries are done. -/
structure Upto (q C : ℕ) (f g : ℕ → ZMod q → ZMod q → ZMod q) (k : ℕ) (a d : List U64) (n : ℕ) : Prop where
  len : d.length = a.length
  rest : ∀ t, 2 * k * n ≤ t → d[t]! = a[t]!
  bd : ∀ t < 2 * k * n, d[t]!.val < C
  val : ∀ b < n, ∀ j < k,
    vw q d (2 * k * b + j) = f b (vw q a (2 * k * b + j)) (vw q a (2 * k * b + k + j)) ∧
    vw q d (2 * k * b + k + j) = g b (vw q a (2 * k * b + j)) (vw q a (2 * k * b + k + j))

theorem Upto.start {C f g k} {a : List U64} : Upto q C f g k a a 0 := ⟨rfl, fun _ _ => rfl, by simp, by simp⟩

theorem Upto.step {C f g k n} {a c x y x' y' : List U64} (h : Upto q C f g k a c n)
    (hn : 2 * k * n + 2 * k ≤ a.length) (lx : x.length = k)
    (gx : ∀ j < k, x[j]! = a[2 * k * n + j]!) (gy : ∀ j < k, y[j]! = a[2 * k * n + k + j]!)
    (p : Pair q C (f n) (g n) x y x' y') : Upto q C f g k a (c.setSlice! (2 * k * n) (x' ++ y')) (n + 1) := by
  have l1 := p.lx; have l2 := p.ly; have l3 := h.len
  have lo : ∀ j < k, (c.setSlice! (2 * k * n) (x' ++ y'))[2 * k * n + j]! = x'[j]! := fun j hj => by
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), Nat.add_sub_cancel_left]; simp_lists
  have hi : ∀ j < k, (c.setSlice! (2 * k * n) (x' ++ y'))[2 * k * n + k + j]! = y'[j]! := fun j hj => by
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), add_assoc, Nat.add_sub_cancel_left]
    simp_lists; congr 1; omega
  refine ⟨by rw [List.length_setSlice!, l3], fun t ht => ?_, fun t ht => ?_, fun b hb j hj => ?_⟩
  · rw [mul_add] at ht
    rw [List.getElem!_setSlice!_suffix _ _ _ _ (by simp; omega), h.rest _ (by omega)]
  · rw [mul_add] at ht
    by_cases c1 : t < 2 * k * n
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c1]; exact h.bd t c1
    by_cases c2 : t < 2 * k * n + k
    · obtain ⟨j, rfl⟩ : ∃ j, t = 2 * k * n + j := ⟨t - 2 * k * n, by omega⟩
      rw [lo j (by omega)]; exact (p.val j (by omega)).1
    · obtain ⟨j, rfl⟩ : ∃ j, t = 2 * k * n + k + j := ⟨t - 2 * k * n - k, by omega⟩
      rw [hi j (by omega)]; exact (p.val j (by omega)).2.1
  · by_cases c1 : b = n
    · subst c1
      obtain ⟨-, -, e1, e2⟩ := p.val j (by omega)
      unfold vw at e1 e2 ⊢
      rw [lo j hj, hi j hj, ← gx j hj, ← gy j hj]; exact ⟨e1, e2⟩
    · have : 2 * k * b + 2 * k ≤ 2 * k * n := by
        rw [← mul_add_one]; exact Nat.mul_le_mul_left _ (by omega)
      have e := h.val b (by omega) j hj
      unfold vw at e ⊢
      rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
      exact e

theorem ct_block_spec (h : Zq.WF z q) {t : zq.Tw} {w : ZMod q} (ht : Tw.Rep q t w) (hB : B ≤ 32 * q)
    (x y : Slice U64) (hl : y.val.length = x.val.length) (hx : Bd B x.val) (hy : Bd B y.val) :
    ntt.ct_block z t x y ⦃ x' y' => Pair q (B + 2 * q) (fun u v => u + w * v) (fun u v => u - w * v) x.val y.val x'.val y'.val ⦄ := by
  unfold ntt.ct_block
  have := h.lt; have hq := h.q_eq; have := u64_max
  step as ⟨y1, back, hy1, hy1l, hback⟩
  have e1 : y1.val = y.val := by rw [hy1]; simp [List.slice, ← hl]
  have : ntt.ct_block_loop z t x x.len y1 0#usize ⦃ x' y' => Pair q (B + 2 * q) (fun u v => u + w * v) (fun u v => u - w * v) x.val y.val x'.val y'.val ⦄ := by
    unfold ntt.ct_block_loop
    apply loop.spec_decr_nat (fun (p : Slice U64 × Slice U64 × Usize) => x.val.length - p.2.2.val)
      (fun p => p.2.2.val ≤ x.val.length ∧ Part q (B + 2 * q) (fun u v => u + w * v) (fun u v => u - w * v) x.val y.val p.1.val p.2.1.val p.2.2.val)
    · rintro ⟨a, b, j⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold ntt.ct_block_loop.body
      have := h2.lx; have := h2.ly
      split
      · have hj : j.val < x.val.length := by scalar_tac
        have ea : a.val[j.val] = x.val[j.val] := by
          rw [← getElem!_pos a.val, ← getElem!_pos x.val]; exact (h2.rest _ le_rfl).1
        have eb : b.val[j.val] = y.val[j.val] := by
          rw [← getElem!_pos b.val, ← getElem!_pos y.val]; exact (h2.rest _ le_rfl).2
        have bx := hx.get hj
        have by' := hy.get (i := j.val) (by omega)
        step as ⟨v, hv⟩
        rw [eb] at hv; rw [← hv] at by'
        step with mul_lazy_spec h ht as ⟨m, bm, em⟩
        step as ⟨u, hu⟩
        rw [ea] at hu; rw [← hu] at bx
        step as ⟨i1, hi1⟩
        step as ⟨s, hs⟩
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨s1, hs1⟩
        step as ⟨j1, hj1⟩
        subst hs hs1
        simp only [Slice.set_val_eq, hj1]
        refine ⟨by omega, h2.step hj (by omega) (by omega) ?_ ?_, by omega⟩
        · rw [hi1, Nat.cast_add, em, hu, hv, vw_get, vw_get]
        · have : ((i4.val + m.val : ℕ) : ZMod q) = u.val := cast_of_eq (k := 0) (l := 2) (by omega)
          rw [← vw_get q hj, ← vw_get q (l := y.val) (by omega), ← hu, ← hv, ← this, ← em]; push_cast; ring
      · simp only [WP.spec_ok]
        exact h2.done (by scalar_tac)
    · exact ⟨by simp, by dsimp only; rw [e1]; exact Part.start hl⟩
  step with this as ⟨x', y', hp⟩
  have e : (back y').val = y'.val := by
    rw [hback]; have := hp.ly; simp [List.setSlice!, this, hl]
  rw [e]; exact hp

theorem gs_block_spec (h : Zq.WF z q) {t : zq.Tw} {w : ZMod q} (ht : Tw.Rep q t w) (off : U64) (ho : off.val = B) (hB : B ≤ 16 * q) (hq2 : q ∣ B ∧ q ≤ B)
    (x y : Slice U64) (hl : y.val.length = x.val.length) (hx : Bd B x.val) (hy : Bd B y.val) :
    ntt.gs_block z t off x y ⦃ x' y' => Pair q (2 * B) (fun u v => u + v) (fun u v => w * (u - v)) x.val y.val x'.val y'.val ⦄ := by
  unfold ntt.gs_block
  have := h.lt; have hq := h.q_eq; have := u64_max
  step as ⟨y1, back, hy1, hy1l, hback⟩
  have e1 : y1.val = y.val := by rw [hy1]; simp [List.slice, ← hl]
  have : ntt.gs_block_loop z t off x x.len y1 0#usize ⦃ x' y' => Pair q (2 * B) (fun u v => u + v) (fun u v => w * (u - v)) x.val y.val x'.val y'.val ⦄ := by
    unfold ntt.gs_block_loop
    apply loop.spec_decr_nat (fun (p : Slice U64 × Slice U64 × Usize) => x.val.length - p.2.2.val)
      (fun p => p.2.2.val ≤ x.val.length ∧ Part q (2 * B) (fun u v => u + v) (fun u v => w * (u - v)) x.val y.val p.1.val p.2.1.val p.2.2.val)
    · rintro ⟨a, b, j⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold ntt.gs_block_loop.body
      have := h2.lx; have := h2.ly
      split
      · have hj : j.val < x.val.length := by scalar_tac
        have ea : a.val[j.val] = x.val[j.val] := by
          rw [← getElem!_pos a.val, ← getElem!_pos x.val]; exact (h2.rest _ le_rfl).1
        have eb : b.val[j.val] = y.val[j.val] := by
          rw [← getElem!_pos b.val, ← getElem!_pos y.val]; exact (h2.rest _ le_rfl).2
        have bx := hx.get hj
        have by' := hy.get (i := j.val) (by omega)
        step as ⟨u, hu⟩
        rw [ea] at hu; rw [← hu] at bx
        step as ⟨v, hv⟩
        rw [eb] at hv; rw [← hv] at by'
        step as ⟨i, hi⟩
        step as ⟨s, hs⟩
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step with mul_lazy_spec h ht as ⟨m, bm, em⟩
        step as ⟨s1, hs1⟩
        step as ⟨j1, hj1⟩
        subst hs hs1
        simp only [Slice.set_val_eq, hj1]
        refine ⟨by omega, h2.step hj (by omega) (by omega) ?_ ?_, by omega⟩
        · rw [hi, Nat.cast_add, hu, hv, vw_get, vw_get]
        · obtain ⟨⟨k, hk⟩, -⟩ := hq2
          have : ((i2.val + v.val : ℕ) : ZMod q) = u.val := cast_of_eq (k := 0) (l := k) (by rw [mul_comm k]; omega)
          rw [← vw_get q hj, ← vw_get q (l := y.val) (by omega), ← hu, ← hv, ← this, em]; push_cast; ring
      · simp only [WP.spec_ok]
        exact h2.done (by scalar_tac)
    · exact ⟨by simp, by dsimp only; rw [e1]; exact Part.start hl⟩
  step with this as ⟨x', y', hp⟩
  have e : (back y').val = y'.val := by
    rw [hback]; have := hp.ly; simp [List.setSlice!, this, hl]
  rw [e]; exact hp

theorem ct_layer_spec (h : Zq.WF z q) (t : Slice zq.Tw) {T : ℕ → ZMod q} (hB : B ≤ 32 * q)
    (a : Slice U64) (nb k : Usize) (ht : ∀ b < nb.val, ∃ hb : nb.val + b < t.val.length, Tw.Rep q t.val[nb.val + b] (T (nb.val + b)))
    (hl : a.val.length = 2 * k.val * nb.val) (ha : Bd B a.val) :
    ntt.ct_layer z t a nb k ⦃ r => r.val.length = a.val.length ∧ Bd (B + 2 * q) r.val ∧
      Fwd (fun b => T (nb.val + b)) nb.val k.val (vw q a.val) (vw q r.val) ⦄ := by
  unfold ntt.ct_layer ntt.ct_layer_loop
  apply loop.spec_decr_nat (fun (p : Slice U64 × Usize) => nb.val - p.2.val)
    (fun p => p.2.val ≤ nb.val ∧ Upto q (B + 2 * q) (fun b => fun u v => u + T (nb.val + b) * v) (fun b => fun u v => u - T (nb.val + b) * v) k.val a.val p.1.val p.2.val)
  · rintro ⟨c, b⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold ntt.ct_layer_loop.body
    have := h2.len
    split
    · have hb : b.val < nb.val := by scalar_tac
      have b1 : 2 * k.val * b.val + 2 * k.val ≤ a.val.length := by rw [hl]; nlinarith
      have : a.val.length ≤ Usize.max := a.property
      obtain ⟨b2, hw⟩ := ht _ hb
      have := t.property
      step as ⟨i, hi⟩
      have : i.val * b.val ≤ Usize.max := by rw [hi]; omega
      step as ⟨s, hs⟩
      rw [hi] at hs
      step as ⟨i1, hi1⟩
      step as ⟨s1, back, hs1, hs1l, hback⟩
      have : k.val ≤ s1.length := by omega
      step as ⟨x, y, back2, lx, ly, ex, ey, hback2⟩
      step as ⟨i2, hi2⟩
      step as ⟨t1, ht1⟩
      have hw' : Tw.Rep q t1 (T (nb.val + b.val)) := by rw [ht1]; simpa only [hi2] using hw
      have gx : ∀ j < k.val, x.val[j]! = a.val[2 * k.val * b.val + j]! := fun j hj => by
        rw [← h2.rest _ (by omega), ex, hs1, ← hs]; simp_lists
      have gy : ∀ j < k.val, y.val[j]! = a.val[2 * k.val * b.val + k.val + j]! := fun j hj => by
        rw [← h2.rest _ (by omega), ey, hs1, ← hs, add_assoc]; simp_lists
      have lx' : x.val.length = k.val := lx
      have ly' : y.val.length = k.val := by scalar_tac
      have bx : Bd B x.val := fun j hj => by rw [gx j (by omega)]; exact ha _ (by omega)
      have by' : Bd B y.val := fun j hj => by rw [gy j (by omega)]; exact ha _ (by omega)
      step with ct_block_spec h hw' hB x y (by omega) bx by' as ⟨x1, y1, hp⟩
      step as ⟨b1, hb1⟩
      refine ⟨by omega, ?_, by omega⟩
      have := hp.lx; have := hp.ly
      rw [hback, Slice.setSlice!_val, (hback2 x1 y1 (by scalar_tac) (by scalar_tac)).1, hb1, hs]
      exact h2.step (by omega) lx' gx gy hp
    · simp only [WP.spec_ok]
      obtain rfl : b = nb := by scalar_tac
      exact ⟨h2.len, fun i hi => h2.bd i (by omega), h2.val⟩
  · exact ⟨by simp, Upto.start⟩

theorem gs_layer_spec (h : Zq.WF z q) (t : Slice zq.Tw) {T : ℕ → ZMod q} (off : U64) (ho : off.val = B) (hB : B ≤ 16 * q) (hq2 : q ∣ B ∧ q ≤ B)
    (a : Slice U64) (nb k : Usize) (ht : ∀ b < nb.val, ∃ hb : nb.val + b < t.val.length, Tw.Rep q t.val[nb.val + b] (T (nb.val + b)))
    (hl : a.val.length = 2 * k.val * nb.val) (ha : Bd B a.val) :
    ntt.gs_layer z t off a nb k ⦃ r => r.val.length = a.val.length ∧ Bd (2 * B) r.val ∧
      Inv (fun b => T (nb.val + b)) nb.val k.val (vw q a.val) (vw q r.val) ⦄ := by
  unfold ntt.gs_layer ntt.gs_layer_loop
  apply loop.spec_decr_nat (fun (p : Slice U64 × Usize) => nb.val - p.2.val)
    (fun p => p.2.val ≤ nb.val ∧ Upto q (2 * B) (fun b => fun u v => u + v) (fun b => fun u v => T (nb.val + b) * (u - v)) k.val a.val p.1.val p.2.val)
  · rintro ⟨c, b⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold ntt.gs_layer_loop.body
    have := h2.len
    split
    · have hb : b.val < nb.val := by scalar_tac
      have b1 : 2 * k.val * b.val + 2 * k.val ≤ a.val.length := by rw [hl]; nlinarith
      have : a.val.length ≤ Usize.max := a.property
      obtain ⟨b2, hw⟩ := ht _ hb
      have := t.property
      step as ⟨i, hi⟩
      have : i.val * b.val ≤ Usize.max := by rw [hi]; omega
      step as ⟨s, hs⟩
      rw [hi] at hs
      step as ⟨i1, hi1⟩
      step as ⟨s1, back, hs1, hs1l, hback⟩
      have : k.val ≤ s1.length := by omega
      step as ⟨x, y, back2, lx, ly, ex, ey, hback2⟩
      step as ⟨i2, hi2⟩
      step as ⟨t1, ht1⟩
      have hw' : Tw.Rep q t1 (T (nb.val + b.val)) := by rw [ht1]; simpa only [hi2] using hw
      have gx : ∀ j < k.val, x.val[j]! = a.val[2 * k.val * b.val + j]! := fun j hj => by
        rw [← h2.rest _ (by omega), ex, hs1, ← hs]; simp_lists
      have gy : ∀ j < k.val, y.val[j]! = a.val[2 * k.val * b.val + k.val + j]! := fun j hj => by
        rw [← h2.rest _ (by omega), ey, hs1, ← hs, add_assoc]; simp_lists
      have lx' : x.val.length = k.val := lx
      have ly' : y.val.length = k.val := by scalar_tac
      have bx : Bd B x.val := fun j hj => by rw [gx j (by omega)]; exact ha _ (by omega)
      have by' : Bd B y.val := fun j hj => by rw [gy j (by omega)]; exact ha _ (by omega)
      step with gs_block_spec h hw' off ho hB hq2 x y (by omega) bx by' as ⟨x1, y1, hp⟩
      step as ⟨b1, hb1⟩
      refine ⟨by omega, ?_, by omega⟩
      have := hp.lx; have := hp.ly
      rw [hback, Slice.setSlice!_val, (hback2 x1 y1 (by scalar_tac) (by scalar_tac)).1, hb1, hs]
      exact h2.step (by omega) lx' gx gy hp
    · simp only [WP.spec_ok]
      obtain rfl : b = nb := by scalar_tac
      exact ⟨h2.len, fun i hi => h2.bd i (by omega), h2.val⟩
  · exact ⟨by simp, Upto.start⟩

theorem trim_all_spec (h : Zq.WF z q)  (a : Slice U64) (ha : Bd (32 * q) a.val) :
    ntt.trim_all z a ⦃ r => r.val.length = a.val.length ∧ Bd (2 * q) r.val ∧ ∀ i, vw q r.val i = vw q a.val i ⦄ := by
  unfold ntt.trim_all ntt.trim_all_loop
  have := h.lt
  apply loop.spec_decr_nat (fun (p : Slice U64 × Usize) => a.val.length - p.2.val)
    (fun p => p.1.val.length = a.val.length ∧ (∀ i, p.2.val ≤ i → p.1.val[i]! = a.val[i]!) ∧
      ∀ i < p.2.val, p.1.val[i]!.val < (2 * q) ∧ vw q p.1.val i = vw q a.val i)
  · rintro ⟨c, j⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold ntt.trim_all_loop.body
    dsimp only
    split
    · have hj : j.val < c.val.length := by scalar_tac
      step as ⟨u, hu⟩
      have eu : u = a.val[j.val]! := by rw [hu, ← getElem!_pos c.val, h2 _ le_rfl]
      have bu : u.val < (32 * q) := eu ▸ ha _ (by omega)
      step with trim_spec h as ⟨v, bv, ev⟩
      step as ⟨s, hs⟩
      step as ⟨j1, hj1⟩
      subst hs
      simp only [Slice.set_val_eq, List.length_set]
      refine ⟨h1, fun i hi => ?_, fun i hi => ?_, by omega⟩
      · rw [get_set _ _ hj, if_neg (by omega), h2 _ (by omega)]
      · rw [get_set _ _ hj, vw_set _ _ _ hj]
        split_ifs with e
        · exact ⟨bv, by rw [ev, eu, e]; rfl⟩
        · exact h3 i (by omega)
    · have hj : c.val.length ≤ j.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨h1, fun i hi => (h3 i (by omega)).1, fun i => ?_⟩
      by_cases hi : i < j.val
      · exact (h3 i hi).2
      · rw [vw_of_le (by omega), vw_of_le (by omega)]; try simp
  · exact ⟨rfl, fun _ _ => rfl, by simp⟩

theorem canon_all_spec (h : Zq.WF z q)  (a : Slice U64) (ha : Bd (32 * q) a.val) :
    ntt.canon_all z a ⦃ r => r.val.length = a.val.length ∧ Bd q r.val ∧ ∀ i, vw q r.val i = vw q a.val i ⦄ := by
  unfold ntt.canon_all ntt.canon_all_loop
  have := h.lt
  apply loop.spec_decr_nat (fun (p : Slice U64 × Usize) => a.val.length - p.2.val)
    (fun p => p.1.val.length = a.val.length ∧ (∀ i, p.2.val ≤ i → p.1.val[i]! = a.val[i]!) ∧
      ∀ i < p.2.val, p.1.val[i]!.val < q ∧ vw q p.1.val i = vw q a.val i)
  · rintro ⟨c, j⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold ntt.canon_all_loop.body
    dsimp only
    split
    · have hj : j.val < c.val.length := by scalar_tac
      step as ⟨u, hu⟩
      have eu : u = a.val[j.val]! := by rw [hu, ← getElem!_pos c.val, h2 _ le_rfl]
      have bu : u.val < (32 * q) := eu ▸ ha _ (by omega)
      step with trim_spec h as ⟨v0, bv0, ev0⟩
      step with csub_spec h as ⟨v, bv, ev⟩
      rw [ev0] at ev
      step as ⟨s, hs⟩
      step as ⟨j1, hj1⟩
      subst hs
      simp only [Slice.set_val_eq, List.length_set]
      refine ⟨h1, fun i hi => ?_, fun i hi => ?_, by omega⟩
      · rw [get_set _ _ hj, if_neg (by omega), h2 _ (by omega)]
      · rw [get_set _ _ hj, vw_set _ _ _ hj]
        split_ifs with e
        · exact ⟨bv, by rw [ev, eu, e]; rfl⟩
        · exact h3 i (by omega)
    · have hj : c.val.length ≤ j.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨h1, fun i hi => (h3 i (by omega)).1, fun i => ?_⟩
      by_cases hi : i < j.val
      · exact (h3 i hi).2
      · rw [vw_of_le (by omega), vw_of_le (by omega)]; try simp
  · exact ⟨rfl, fun _ _ => rfl, by simp⟩

theorem scale_all_spec (h : Zq.WF z q) {t : zq.Tw} {w : ZMod q} (ht : Tw.Rep q t w) (a : Slice U64) (ha : Bd (32 * q) a.val) :
    ntt.scale_all z t a ⦃ r => r.val.length = a.val.length ∧ Bd q r.val ∧ ∀ i, vw q r.val i = w * vw q a.val i ⦄ := by
  unfold ntt.scale_all ntt.scale_all_loop
  have := h.lt
  apply loop.spec_decr_nat (fun (p : Slice U64 × Usize) => a.val.length - p.2.val)
    (fun p => p.1.val.length = a.val.length ∧ (∀ i, p.2.val ≤ i → p.1.val[i]! = a.val[i]!) ∧
      ∀ i < p.2.val, p.1.val[i]!.val < q ∧ vw q p.1.val i = w * vw q a.val i)
  · rintro ⟨c, j⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold ntt.scale_all_loop.body
    dsimp only
    split
    · have hj : j.val < c.val.length := by scalar_tac
      step as ⟨u, hu⟩
      have eu : u = a.val[j.val]! := by rw [hu, ← getElem!_pos c.val, h2 _ le_rfl]
      have bu : u.val < (32 * q) := eu ▸ ha _ (by omega)
      step with mul_tw_spec h ht as ⟨v, bv, ev⟩
      step as ⟨s, hs⟩
      step as ⟨j1, hj1⟩
      subst hs
      simp only [Slice.set_val_eq, List.length_set]
      refine ⟨h1, fun i hi => ?_, fun i hi => ?_, by omega⟩
      · rw [get_set _ _ hj, if_neg (by omega), h2 _ (by omega)]
      · rw [get_set _ _ hj, vw_set _ _ _ hj]
        split_ifs with e
        · exact ⟨bv, by rw [ev, eu, e]; rfl⟩
        · exact h3 i (by omega)
    · have hj : c.val.length ≤ j.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨h1, fun i hi => (h3 i (by omega)).1, fun i => ?_⟩
      by_cases hi : i < j.val
      · exact (h3 i hi).2
      · rw [vw_of_le (by omega), vw_of_le (by omega)]; try simp
  · exact ⟨rfl, fun _ _ => rfl, by simp⟩

end Sylvanite.Impl
