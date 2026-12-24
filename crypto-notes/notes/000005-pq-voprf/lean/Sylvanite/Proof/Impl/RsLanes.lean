import Sylvanite.Spec.Lemmas.Code.RsLanes
import Sylvanite.Gen.Rs
import Sylvanite.Proof.Impl.Zq
/-! The lane kernels and layers of rs.rs. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Rs
variable {z : zq.Zq} {q : ℕ} {W : Usize}

abbrev Lanes (W : Usize) := Array U64 W

/-- Lane l of x. -/
def ln (x : Lanes W) (l : ℕ) : ℕ := x.val[l]!.val

/-- t holds the multiplier for w l in lane l. -/
def TwRep (q : ℕ) (t : rs.TwW W) (w : ℕ → ZMod q) : Prop :=
  ∀ l < W.val, Tw.Rep q ⟨t.a.val[l]!, t.b.val[l]!⟩ (w l)

def Lt (B : ℕ) (x : Lanes W) : Prop := ∀ l < W.val, ln x l < B

/-- (u, v) is the butterfly of (x, y), with entries below C. -/
def Bf (q C : ℕ) (w : ℕ → ZMod q) (x y u v : Lanes W) : Prop := Lt C u ∧ Lt C v ∧ ∀ l < W.val,
  (ln u l : ZMod q) = ln x l + w l * ln y l ∧ (ln v l : ZMod q) = ln x l - w l * ln y l

theorem gset {α} [Inhabited α] (l : List α) {i : ℕ} (x : α) (hi : i < l.length) (j : ℕ) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with h
  · subst h; simp [hi]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem ln_set (x : Lanes W) (i : Usize) (v : U64) (hi : i.val < W.val) (l : ℕ) :
    ln (x.set i v) l = if l = i.val then v.val else ln x l := by
  unfold ln; rw [Array.set_val_eq, gset _ _ (by simpa using hi)]; split_ifs <;> rfl

theorem ln_repeat (v : U64) {l : ℕ} (hl : l < W.val) : ln (Array.repeat W v) l = v.val := by
  unfold ln; rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hl), List.getElem_replicate]

theorem aidx (x : Lanes W) (i : Usize) (hi : i.val < W.val) : x.index_usize i ⦃ v => v = x.val[i.val]! ⦄ := by
  step as ⟨v, hv⟩
  rw [hv, getElem!_pos]

theorem sidx {α} [Inhabited α] (a : Slice α) (i : Usize) (hi : i.val < a.val.length) :
    a.index_usize i ⦃ v => v = a.val[i.val]! ⦄ := by
  step as ⟨v, hv⟩
  rw [hv, getElem!_pos]

@[step] theorem hold_spec (i : Usize) : rs.hold i ⦃ j => j = i ⦄ := by
  unfold rs.hold sylvanite_ct.barrier64
  simp only [lift, bind_tc_ok, WP.spec_ok]
  apply UScalar.eq_of_val_eq
  have h1 : (UScalar.cast .U64 i).val = i.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by cases System.Platform.numBits_eq <;> simp [*])
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [h1]; exact i.hBounds), h1]

theorem ct_lanes_spec (h : Zq.WF z q) {t : rs.TwW W} {w} (ht : TwRep q t w) (x y : Lanes W) {B : ℕ}
    (hB : B ≤ 2 ^ 53) (hx : Lt B x) (hy : Lt B y) :
    rs.ct_lanes z t x y ⦃ u v => Bf q (B + 2 * q) w x y u v ⦄ := by
  unfold rs.ct_lanes rs.ct_lanes_loop
  have := h.lt; have hq := h.q_eq; have := u64_max
  apply loop.spec_decr_nat (fun (p : Lanes W × Lanes W × Usize) => W.val - p.2.2.val)
    (fun p => ∀ l < p.2.2.val, l < W.val → (ln p.1 l < B + 2 * q ∧ ln p.2.1 l < B + 2 * q) ∧
      (ln p.1 l : ZMod q) = ln x l + w l * ln y l ∧ (ln p.2.1 l : ZMod q) = ln x l - w l * ln y l)
  · rintro ⟨u, v, l⟩ hi
    dsimp only at hi ⊢
    unfold rs.ct_lanes_loop.body sylvanite_ct.wasm_barrier64
    simp only [bind_tc_ok]
    split
    · have hl : l.val < W.val := by scalar_tac
      have bx := hx _ hl; have bv := hy _ hl
      step with aidx as ⟨a, ha⟩
      step with aidx as ⟨b, hb⟩
      step with aidx as ⟨c, hc⟩
      have ec : c.val = ln y l.val := by rw [hc]; rfl
      have := ht _ hl
      rw [← ha, ← hb] at this
      step with mul_lazy_spec h this as ⟨m, m1, m2⟩
      step with aidx as ⟨d, hd⟩
      have ed : d.val = ln x l.val := by rw [hd]; rfl
      step as ⟨s, hs⟩
      step as ⟨u1, hu1⟩
      step as ⟨e, he⟩
      step as ⟨f, hf⟩
      step as ⟨g, hg⟩
      step as ⟨v1, hv1⟩
      step as ⟨l1, hl1⟩
      subst hu1 hv1
      refine ⟨fun k hk hW => ?_, by omega⟩
      rw [ln_set _ _ _ hl, ln_set _ _ _ hl]
      split_ifs with e
      · subst e
        refine ⟨by omega, by omega, by rw [hs, Nat.cast_add, m2, ec, ed], ?_⟩
        rw [← ec, ← ed, ← m2, eq_sub_iff_add_eq, ← Nat.cast_add]
        exact cast_of_eq (q := q) (k := 0) (l := 2) (by omega)
      · have := hi k (by omega) hW
        exact ⟨this.1.1, this.1.2, this.2⟩
    · simp only [WP.spec_ok]
      have hl : W.val ≤ l.val := by scalar_tac
      exact ⟨fun k hk => (hi k (by omega) hk).1.1, fun k hk => (hi k (by omega) hk).1.2,
        fun k hk => (hi k (by omega) hk).2⟩
  · simp

theorem canon_lanes_spec (h : Zq.WF z q) (x : Lanes W) (hx : Lt (32 * q) x) :
    rs.canon_lanes z x ⦃ u => Lt q u ∧ ∀ l < W.val, (ln u l : ZMod q) = ln x l ⦄ := by
  unfold rs.canon_lanes rs.canon_lanes_loop
  apply loop.spec_decr_nat (fun (p : Lanes W × Usize) => W.val - p.2.val)
    (fun p => ∀ l < p.2.val, l < W.val → ln p.1 l < q ∧ (ln p.1 l : ZMod q) = ln x l)
  · rintro ⟨u, l⟩ hi
    dsimp only at hi ⊢
    unfold rs.canon_lanes_loop.body sylvanite_ct.wasm_barrier64
    simp only [bind_tc_ok]
    split
    · have hl : l.val < W.val := by scalar_tac
      have bx := hx _ hl
      step with aidx as ⟨c, hc⟩
      have ec : c.val = ln x l.val := by rw [hc]; rfl
      step with trim_spec h as ⟨m, m1, m2⟩
      step with csub_spec h as ⟨r, r1, r2⟩
      step as ⟨u1, hu1⟩
      step as ⟨l1, hl1⟩
      subst hu1
      refine ⟨fun k hk hW => ?_, by omega⟩
      rw [ln_set _ _ _ hl]
      split_ifs with e
      · subst e; exact ⟨r1, by rw [r2, m2, ec]⟩
      · exact hi k (by omega) hW
    · simp only [WP.spec_ok]
      have hl : W.val ≤ l.val := by scalar_tac
      exact ⟨fun k hk => (hi k (by omega) hk).1, fun k hk => (hi k (by omega) hk).2⟩
  · simp

theorem ct_block_spec (h : Zq.WF z q) {t : rs.TwW W} {w} (ht : TwRep q t w) (a : Slice (Lanes W))
    (s e d : Usize) {B : ℕ} (hB : B ≤ 2 ^ 53) (h1 : s.val ≤ e.val) (h2 : e.val ≤ s.val + d.val)
    (h3 : e.val + d.val ≤ a.val.length)
    (hb : ∀ j, s.val ≤ j → j < e.val → Lt B a.val[j]! ∧ Lt B a.val[j + d.val]!) :
    rs.ct_block_w z t a s e d ⦃ r => r.val.length = a.val.length ∧
      (∀ j, s.val ≤ j → j < e.val →
        Bf q (B + 2 * q) w a.val[j]! a.val[j + d.val]! r.val[j]! r.val[j + d.val]!) ∧
      ∀ k, ¬ (s.val ≤ k ∧ k < e.val) → ¬ (s.val + d.val ≤ k ∧ k < e.val + d.val) → r.val[k]! = a.val[k]! ⦄ := by
  unfold rs.ct_block_w rs.ct_block_w_loop
  apply loop.spec_decr_nat (fun (p : Slice (Lanes W) × Usize) => e.val - p.2.val)
    (fun p => s.val ≤ p.2.val ∧ p.2.val ≤ e.val ∧ p.1.val.length = a.val.length ∧
      (∀ j, s.val ≤ j → j < p.2.val →
        Bf q (B + 2 * q) w a.val[j]! a.val[j + d.val]! p.1.val[j]! p.1.val[j + d.val]!) ∧
      ∀ k, ¬ (s.val ≤ k ∧ k < p.2.val) → ¬ (s.val + d.val ≤ k ∧ k < p.2.val + d.val) → p.1.val[k]! = a.val[k]!)
  · rintro ⟨x, j⟩ ⟨i1, i2, i3, i4, i5⟩
    dsimp only at i1 i2 i3 i4 i5 ⊢
    unfold rs.ct_block_w_loop.body
    split
    · have hj : j.val < e.val := by scalar_tac
      step with sidx as ⟨u, hu⟩
      step as ⟨i, hi⟩
      step with sidx as ⟨v, hv⟩
      rw [i5 _ (by omega) (by omega)] at hu
      rw [hi, i5 _ (by omega) (by omega)] at hv
      obtain ⟨b1, b2⟩ := hb _ i1 hj
      step with ct_lanes_spec h ht u v hB (hu ▸ b1) (hv ▸ b2) as ⟨u1, v1, hf⟩
      step as ⟨x1, hx1⟩
      have l1 : x1.val.length = x.val.length := by simp [hx1]
      step as ⟨x2, hx2⟩
      step as ⟨j0, hj0⟩
      step as ⟨j1, hj1⟩
      subst hj1
      have g : ∀ k, x2.val[k]! = if k = j.val + d.val then v1 else if k = j.val then u1 else x.val[k]! := by
        intro k
        rw [hx2, Slice.set_val_eq, gset _ _ (by omega), hx1, Slice.set_val_eq, gset _ _ (by omega), hi]
      refine ⟨by omega, by omega, by simp [hx2, l1, i3], fun k k1 k2 => ?_, fun k k1 k2 => ?_, by omega⟩
      · rw [g, g]
        by_cases c : k = j.val
        · subst c; rw [if_neg (by omega), if_pos rfl, if_pos rfl, ← hu, ← hv]; exact hf
        · rw [if_neg (by omega), if_neg c, if_neg (by omega), if_neg (by omega)]; exact i4 k k1 (by omega)
      · rw [g, if_neg (by omega), if_neg (by omega)]; exact i5 k (by omega) (by omega)
    · simp only [WP.spec_ok]
      obtain e1 : j.val = e.val := by scalar_tac
      exact ⟨i3, e1 ▸ i4, e1 ▸ i5⟩
  · exact ⟨le_rfl, h1, rfl, fun j a b => absurd b (not_lt.2 a), fun _ _ _ => rfl⟩

/-- Every entry of a is below B. -/
def All (B : ℕ) (a : List (Lanes W)) : Prop := ∀ k < a.length, Lt B a[k]!

/-- r is a after butterflies on the first nb blocks of 2d entries. -/
def Lay (q C : ℕ) (w : ℕ → ℕ → ZMod q) (nb d : ℕ) (a r : List (Lanes W)) : Prop :=
  ∀ b < nb, ∀ j < d, Bf q C (w b) a[2 * d * b + j]! a[2 * d * b + j + d]! r[2 * d * b + j]! r[2 * d * b + j + d]!

theorem Lay.all {C w nb d} {a r : List (Lanes W)} (h : Lay q C w nb d a r) (hl : r.length = 2 * d * nb) :
    All C r := by
  intro k hk
  have hd : 0 < 2 * d := by rcases d with _ | d <;> omega
  have hb : k / (2 * d) < nb := Nat.div_lt_of_lt_mul (hl ▸ hk)
  have e := Nat.div_add_mod k (2 * d)
  have m := Nat.mod_lt k hd
  by_cases c : k % (2 * d) < d
  · have := (h _ hb _ c).1; rwa [e] at this
  · have := (h _ hb (k % (2 * d) - d) (by omega)).2.1
    rwa [show 2 * d * (k / (2 * d)) + (k % (2 * d) - d) + d = k by omega] at this

theorem ct_layer_spec (h : Zq.WF z q) (t : Slice (rs.TwW W)) (a : Slice (Lanes W)) (nb d : Usize)
    {w : ℕ → ℕ → ZMod q} {B : ℕ} (hB : B ≤ 2 ^ 53) (hn : 0 < nb.val) (ht : 2 * nb.val ≤ t.val.length)
    (hw : ∀ b < nb.val, TwRep q t.val[nb.val + b]! (w b)) (hl : a.val.length = 2 * d.val * nb.val)
    (ha : All B a.val) :
    rs.ct_layer_w z t a nb d ⦃ r => r.val.length = a.val.length ∧ Lay q (B + 2 * q) w nb.val d.val a.val r.val ⦄ := by
  unfold rs.ct_layer_w rs.ct_layer_w_loop
  apply loop.spec_decr_nat (fun (p : Slice (Lanes W) × Usize) => nb.val - p.2.val)
    (fun p => p.2.val ≤ nb.val ∧ p.1.val.length = a.val.length ∧
      Lay q (B + 2 * q) w p.2.val d.val a.val p.1.val ∧ ∀ k, 2 * d.val * p.2.val ≤ k → p.1.val[k]! = a.val[k]!)
  · rintro ⟨x, b⟩ ⟨i1, i2, i3, i4⟩
    dsimp only at i1 i2 i3 i4 ⊢
    unfold rs.ct_layer_w_loop.body
    split
    · have hb : b.val < nb.val := by scalar_tac
      have m1 : 2 * d.val * b.val + 2 * d.val ≤ a.val.length := by rw [hl]; nlinarith
      have := a.property; have := t.property
      step as ⟨i, hi⟩
      step as ⟨s, hs⟩
      · rw [hi]; omega
      rw [hi] at hs
      step as ⟨k, hk⟩
      step with sidx as ⟨tw, htw⟩
      step as ⟨e, he⟩
      have hr := hw _ hb
      rw [← hk, ← htw] at hr
      step with ct_block_spec h hr x s e d hB (by omega) (by omega) (by omega) (fun j j1 j2 => by
        rw [i4 _ (by omega), i4 _ (by omega)]; exact ⟨ha _ (by omega), ha _ (by omega)⟩) as ⟨y, y1, y2, y3⟩
      step as ⟨b1, hb1⟩
      refine ⟨by omega, by omega, fun c hc j hj => ?_, fun k hk => ?_, by omega⟩
      · by_cases e1 : c = b.val
        · subst e1
          have := y2 (2 * d.val * b.val + j) (by omega) (by omega)
          rwa [i4 _ (by omega), i4 _ (by omega)] at this
        · have : 2 * d.val * c + 2 * d.val ≤ 2 * d.val * b.val := by
            have : c + 1 ≤ b.val := by omega
            nlinarith
          rw [y3 _ (by omega) (by omega), y3 _ (by omega) (by omega)]
          exact i3 c (by omega) j hj
      · rw [hb1, mul_add] at hk
        rw [y3 _ (by omega) (by omega)]; exact i4 _ (by omega)
    · simp only [WP.spec_ok]
      obtain e1 : b.val = nb.val := by scalar_tac
      exact ⟨i2, e1 ▸ i3⟩
  · exact ⟨by simp, rfl, fun b hb => by simp at hb, fun _ _ => rfl⟩

theorem last_layer_spec (h : Zq.WF z q) (t : Slice (rs.TwW W)) (a : Slice (Lanes W)) (nb : Usize)
    {w : ℕ → ℕ → ZMod q} (ht : 2 * nb.val ≤ t.val.length)
    (hw : ∀ b < nb.val, TwRep q t.val[nb.val + b]! (w b)) (hl : a.val.length = 2 * nb.val)
    (ha : All (30 * q) a.val) :
    rs.last_layer z t a nb ⦃ r => r.val.length = a.val.length ∧ Lay q q w nb.val 1 a.val r.val ⦄ := by
  unfold rs.last_layer rs.last_layer_loop
  have := h.lt
  apply loop.spec_decr_nat (fun (p : Slice (Lanes W) × Usize) => nb.val - p.2.val)
    (fun p => p.2.val ≤ nb.val ∧ p.1.val.length = a.val.length ∧
      Lay q q w p.2.val 1 a.val p.1.val ∧ ∀ k, 2 * p.2.val ≤ k → p.1.val[k]! = a.val[k]!)
  · rintro ⟨x, b⟩ ⟨i1, i2, i3, i4⟩
    dsimp only at i1 i2 i3 i4 ⊢
    unfold rs.last_layer_loop.body
    split
    · have hb : b.val < nb.val := by scalar_tac
      have := a.property; have := t.property
      step as ⟨k, hk⟩
      step with sidx as ⟨tw, htw⟩
      have hr := hw _ hb
      rw [← hk, ← htw] at hr
      step as ⟨i, hi⟩
      step with sidx as ⟨u, hu⟩
      step as ⟨i', hi'⟩
      step with sidx as ⟨v, hv⟩
      rw [i4 _ (by omega), hi] at hu
      rw [i4 _ (by omega), hi', hi] at hv
      step with ct_lanes_spec h hr u v (B := 30 * q) (by omega) (hu ▸ ha _ (by omega)) (hv ▸ ha _ (by omega))
        as ⟨u1, v1, ff⟩
      obtain ⟨f1, f2, f3⟩ := ff
      rw [show 30 * q + 2 * q = 32 * q by ring] at f1 f2
      step with canon_lanes_spec h u1 f1 as ⟨u2, c1, c2⟩
      step as ⟨x1, hx1⟩
      have l1 : x1.val.length = x.val.length := by simp [hx1]
      step with canon_lanes_spec h v1 f2 as ⟨v2, c3, c4⟩
      step as ⟨i3', hi3⟩
      step as ⟨x2, hx2⟩
      step as ⟨j0, hj0⟩
      step as ⟨j1, hj1⟩
      subst hj1
      have g : ∀ k, x2.val[k]! = if k = 2 * b.val + 1 then v2 else if k = 2 * b.val then u2 else x.val[k]! := by
        intro k
        rw [hx2, Slice.set_val_eq, gset _ _ (by omega), hx1, Slice.set_val_eq, gset _ _ (by omega), hi3, hi]
      refine ⟨by omega, by simp [hx2, l1, i2], fun c hc j hj => ?_, fun k hk => ?_, by omega⟩
      · obtain rfl : j = 0 := by omega
        have := fun hh => i3 c hh 0 hj
        simp only [mul_one, add_zero] at this ⊢
        rw [g, g]
        by_cases e1 : c = b.val
        · subst e1
          rw [if_neg (by omega), if_pos rfl, if_pos rfl, ← hu, ← hv]
          exact ⟨c1, c3, fun l hl => by rw [c2 l hl, c4 l hl]; exact f3 l hl⟩
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact this (by omega)
      · rw [g, if_neg (by omega), if_neg (by omega)]; exact i4 _ (by omega)
    · simp only [WP.spec_ok]
      obtain e1 : b.val = nb.val := by scalar_tac
      exact ⟨i2, e1 ▸ i3⟩
  · exact ⟨by simp, rfl, fun b hb => by simp at hb, fun _ _ => rfl⟩

end Sylvanite.Impl.Rs
