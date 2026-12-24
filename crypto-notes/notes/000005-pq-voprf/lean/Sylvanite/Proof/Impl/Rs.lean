import Sylvanite.Proof.Impl.RsLanes
import Sylvanite.Proof.Impl.NttMath
import Sylvanite.Proof.Impl.Ntt
/-! The Reed-Solomon encoder evaluates a row at the points of W cosets. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Rs
open NttMath
variable {z : zq.Zq} {q : ℕ} {W : Usize}

theorem spread_spec (row : Slice U64) (a : Slice (Lanes W)) {d : ℕ} (hl : a.val.length = 2 * d) :
    rs.spread row a ⦃ r => r.val.length = a.val.length ∧ ∀ j < d, ∀ l < W.val,
      ln r.val[j]! l = row.val[j]!.val ∧ ln r.val[j + d]! l = row.val[j]!.val ⦄ := by
  unfold rs.spread rs.spread_loop
  step as ⟨h, hh⟩
  have hh : h.val = d := by scalar_tac
  apply loop.spec_decr_nat (fun (p : Slice (Lanes W) × Usize) => d - p.2.val)
    (fun p => p.2.val ≤ d ∧ p.1.val.length = a.val.length ∧ ∀ j < p.2.val, ∀ l < W.val,
      ln p.1.val[j]! l = row.val[j]!.val ∧ ln p.1.val[j + d]! l = row.val[j]!.val)
  · rintro ⟨x, j⟩ ⟨i1, i2, i3⟩
    dsimp only at i1 i2 i3 ⊢
    unfold rs.spread_loop.body
    split
    · have hj : j.val < d := by scalar_tac
      have := a.property
      have hv : (if j < row.len then row.index_usize j else .ok 0#u64) ⦃ v => v = row.val[j.val]! ⦄ := by
        split
        · exact sidx _ _ (by scalar_tac)
        · rw [WP.spec_ok, getElem!_neg row.val j.val (by scalar_tac)]; rfl
      step with hv as ⟨v, hv⟩
      step as ⟨x1, hx1⟩
      have l1 : x1.val.length = x.val.length := by simp [hx1]
      step as ⟨i, hi⟩
      step as ⟨x2, hx2⟩
      step as ⟨j0, hj0⟩
      step as ⟨j1, hj1⟩
      subst hj1
      have g : ∀ k, x2.val[k]! = if k = j.val + d ∨ k = j.val then Array.repeat W v else x.val[k]! := by
        intro k
        rw [hx2, Slice.set_val_eq, gset _ _ (by omega), hx1, Slice.set_val_eq, gset _ _ (by omega), hi, hh]
        split_ifs <;> first | rfl | omega
      refine ⟨by omega, by simp [hx2, l1, i2], fun k hk l hl => ?_, by omega⟩
      rw [g, g]
      by_cases c : k = j.val
      · subst c; rw [if_pos (by omega), if_pos (by omega), ln_repeat _ hl, hv]; exact ⟨rfl, rfl⟩
      · rw [if_neg (by omega), if_neg (by omega)]; exact i3 k (by omega) l hl
    · simp only [WP.spec_ok]
      obtain e1 : j.val = d := by scalar_tac
      exact ⟨i2, e1 ▸ i3⟩
  · exact ⟨by simp, rfl, fun j hj => by simp at hj⟩

theorem fill_spec (row : Slice U64) (a : Slice (Lanes W)) (h : Usize) (hr : row.val.length ≤ a.val.length) :
    rs.first_layer_loop row a h ⦃ r => r.val.length = a.val.length ∧ ∀ k,
      r.val[k]! = if h.val ≤ k ∧ k < row.val.length then Array.repeat W row.val[k]! else a.val[k]! ⦄ := by
  unfold rs.first_layer_loop
  apply loop.spec_decr_nat (fun (p : Slice (Lanes W) × Usize) => row.val.length - p.2.val)
    (fun p => h.val ≤ p.2.val ∧ p.1.val.length = a.val.length ∧ ∀ k,
      p.1.val[k]! = if h.val ≤ k ∧ k < p.2.val ∧ k < row.val.length then Array.repeat W row.val[k]! else a.val[k]!)
  · rintro ⟨x, j⟩ ⟨i1, i2, i3⟩
    dsimp only at i1 i2 i3 ⊢
    unfold rs.first_layer_loop.body
    dsimp only
    split
    · have hj : j.val < row.val.length := by scalar_tac
      have := a.property
      step with sidx as ⟨v, hv⟩
      step as ⟨x1, hx1⟩
      step as ⟨j0, hj0⟩
      step as ⟨j1, hj1⟩
      subst hj1
      refine ⟨by omega, by simp [hx1, i2], fun k => ?_, by omega⟩
      rw [hx1, Slice.set_val_eq, gset _ _ (by omega), i3]
      split_ifs <;> first | rfl | omega | (subst_vars; rfl)
    · simp only [WP.spec_ok]
      have e1 : row.val.length ≤ j.val := by scalar_tac
      refine ⟨i2, fun k => ?_⟩
      rw [i3]; split_ifs <;> first | rfl | omega
  · refine ⟨le_rfl, rfl, fun k => ?_⟩
    rw [if_neg (by dsimp only; omega)]

/-- Lane l of a as a sequence. -/
def lane (q : ℕ) (a : List (Lanes W)) (l k : ℕ) : ZMod q := ln a[k]! l

theorem bd_get {row : List U64} (h : Zq.WF z q) (hb : Bd q row) (j : ℕ) : row[j]!.val < q := by
  by_cases c : j < row.length
  · exact hb j c
  · rw [getElem!_neg row j c]; exact lt_trans (by decide) h.gt

theorem first_layer_spec (h : Zq.WF z q) {t : rs.TwW W} {w} (ht : TwRep q t w) (row : Slice U64)
    (a : Slice (Lanes W)) {d : ℕ} (hl : a.val.length = 2 * d) (hr : row.val.length ≤ 2 * d) (hb : Bd q row.val)
    (ha : ∀ j < d, ∀ l < W.val, ln a.val[j]! l = row.val[j]!.val ∧ ln a.val[j + d]! l = row.val[j]!.val) :
    rs.first_layer z t row a ⦃ r => r.val.length = a.val.length ∧ All (3 * q) r.val ∧
      ∀ l < W.val, Fwd (fun _ => w l) 1 d (vw q row.val) (lane q r.val l) ⦄ := by
  have := h.lt
  have fin : ∀ r : List (Lanes W), r.length = 2 * d → (∀ j < d, ∀ l < W.val,
      (ln r[j]! l < 3 * q ∧ ln r[j + d]! l < 3 * q) ∧
      (ln r[j]! l : ZMod q) = vw q row.val j + w l * vw q row.val (j + d) ∧
      (ln r[j + d]! l : ZMod q) = vw q row.val j - w l * vw q row.val (j + d)) →
      All (3 * q) r ∧ ∀ l < W.val, Fwd (fun _ => w l) 1 d (vw q row.val) (lane q r l) := by
    intro r h1 h2
    refine ⟨fun k hk l hl => ?_, fun l hl b hb j hj => ?_⟩
    · by_cases c : k < d
      · exact (h2 k c l hl).1.1
      · have := (h2 (k - d) (by omega) l hl).1.2
        rwa [show k - d + d = k by omega] at this
    · obtain rfl : b = 0 := by omega
      simpa [lane, add_comm d j] using (h2 j hj l hl).2
  have plain : ∀ r : List (Lanes W), ∀ j < d, row.val.length ≤ j + d → r[j]! = a.val[j]! → r[j + d]! = a.val[j + d]! →
      ∀ l < W.val, (ln r[j]! l < 3 * q ∧ ln r[j + d]! l < 3 * q) ∧
      (ln r[j]! l : ZMod q) = vw q row.val j + w l * vw q row.val (j + d) ∧
      (ln r[j + d]! l : ZMod q) = vw q row.val j - w l * vw q row.val (j + d) := by
    intro r j hj h1 e1 e2 l hl
    have := bd_get h hb j
    rw [e1, e2, (ha j hj l hl).1, (ha j hj l hl).2, vw_of_le h1]
    exact ⟨by omega, by simp [vw], by simp [vw]⟩
  unfold rs.first_layer
  step as ⟨e, he⟩
  have he : e.val = d := by scalar_tac
  step with fill_spec as ⟨x, x1, x2⟩
  rw [he] at x2
  split
  · have c : d < row.val.length := by scalar_tac
    step as ⟨n, hn⟩
    have hn : n.val = row.val.length - d := by scalar_tac
    step with ct_block_spec h ht x 0#usize n e (B := q) (by omega) (by simp) (by simp; omega) (by omega)
      (fun j _ j2 => by
        rw [he, x2, x2, if_neg (by omega), if_pos (by omega)]
        exact ⟨fun l hl => by rw [(ha j (by omega) l hl).1]; exact bd_get h hb _,
          fun l hl => by rw [ln_repeat _ hl]; exact bd_get h hb _⟩) as ⟨y, y1, y2, y3⟩
    simp only [he] at y2 y3
    refine ⟨by omega, fin _ (by omega) fun j hj => ?_⟩
    by_cases c : j < n.val
    · obtain ⟨f1, f2, f3⟩ := y2 j (by omega) c
      intro l hl
      have := f3 l hl
      rw [x2, x2, if_neg (by omega), if_pos (by omega), (ha j hj l hl).1, ln_repeat _ hl] at this
      exact ⟨⟨by have := f1 l hl; omega, by have := f2 l hl; omega⟩, this⟩
    · exact plain _ j hj (by omega) (by rw [y3 _ (by omega) (by omega), x2, if_neg (by omega)])
        (by rw [y3 _ (by omega) (by omega), x2, if_neg (by omega)])
  · have c : row.val.length ≤ d := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨x1, fin _ (by omega) fun j hj => plain _ j hj (by omega) (by rw [x2, if_neg (by omega)])
      (by rw [x2, if_neg (by omega)])⟩

/-- t holds the multipliers of the subtrees below nodes k0, k0 + 1, ..., to depth lc. -/
def Tab (q : ℕ) (t : List (rs.TwW W)) (T : ℕ → ZMod q) (k0 lc : ℕ) : Prop :=
  t.length = 2 ^ lc ∧ ∀ s < lc, ∀ g < 2 ^ s, TwRep q t[2 ^ s + g]! fun l => T ((k0 + l) * 2 ^ s + g)

theorem Lay.fwd {C w nb d} {a r : List (Lanes W)} (h : Lay q C w nb d a r) {l} (hl : l < W.val) :
    Fwd (fun b => w b l) nb (d * 1) (lane q a l) (lane q r l) := by
  intro b hb j hj
  rw [mul_one] at hj ⊢
  rw [add_right_comm _ d j]
  exact (h b hb j hj).2.2 l hl

theorem encode_spec (h : Zq.WF z q) (t : Slice (rs.TwW W)) (row : Slice U64) (a : Slice (Lanes W))
    {T : ℕ → ZMod q} {N k0 lc : ℕ} (tr : Tree T N) (ht : Tab q t.val T k0 lc) (h2 : 2 ≤ lc) (h15 : lc ≤ 15)
    (h0 : 1 ≤ k0) (hN : (k0 + W.val) * 2 ^ lc ≤ 2 * N) (hl : a.val.length = 2 ^ lc)
    (hr : row.val.length ≤ 2 ^ lc) (hb : Bd q row.val) :
    rs.encode z t row a ⦃ r => r.val.length = 2 ^ lc ∧ All q r.val ∧ ∀ l < W.val, ∀ x < 2 ^ lc,
      lane q r.val l x = ∑ j ∈ Finset.range (2 ^ lc), vw q row.val j * nd T ((k0 + l) * 2 ^ lc + x) ^ j ⦄ := by
  obtain ⟨n, rfl⟩ : ∃ n, lc = n + 2 := ⟨lc - 2, by omega⟩
  have := h.lt
  have p2 : 2 ^ (n + 2) = 2 * (2 * 2 ^ n) := by ring
  have pn : 0 < 2 ^ n := by positivity
  have room : ∀ l < W.val, ∀ s ≤ n + 1, (k0 + l + 1) * 2 ^ s ≤ N := fun l hl s hs => by
    have : (k0 + l + 1) * 2 ^ s ≤ (k0 + W.val) * 2 ^ (n + 1) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hs)
    rw [pow_succ 2 (n + 1), ← mul_assoc] at hN; omega
  have tl := ht.1
  unfold rs.encode
  step with spread_spec row a (d := 2 * 2 ^ n) (by omega) as ⟨x, x1, x2⟩
  step with sidx as ⟨tw, htw⟩
  have r1 := ht.2 0 (by omega) 0 (by omega)
  simp only [pow_zero, add_zero, mul_one] at r1
  step with first_layer_spec h (t := tw) (htw ▸ r1) row x (d := 2 * 2 ^ n) (by omega) (by omega) hb x2 as ⟨y, y1, y2, y3⟩
  step as ⟨d, hd⟩
  have hd : d.val = 2 ^ n := by scalar_tac
  set P : ZMod q → ZMod q := fun x => ∑ j ∈ Finset.range (2 ^ (n + 2)), vw q row.val (j * 1 + 0) * x ^ j with hP
  have key : rs.encode_loop z t y d 2#usize ⦃ r nb => nb.val = 2 ^ (n + 1) ∧ r.val.length = 2 ^ (n + 2) ∧
      All (30 * q) r.val ∧ ∀ l < W.val, Good T (k0 + l) P (lane q r.val l) 1 0 (2 ^ (n + 1)) (2 * 1) ⦄ := by
    unfold rs.encode_loop
    apply loop.spec_decr_nat (fun (p : Slice (Lanes W) × Usize × Usize) => p.2.1.val)
      (fun p => ∃ s u, s + u = n + 1 ∧ 1 ≤ s ∧ p.2.2.val = 2 ^ s ∧ p.2.1.val = 2 ^ u ∧ p.1.val.length = 2 ^ (n + 2) ∧
        All ((2 * s + 1) * q) p.1.val ∧ ∀ l < W.val, Good T (k0 + l) P (lane q p.1.val l) 1 0 (2 ^ s) (2 * 2 ^ u))
    · rintro ⟨b, e, nb⟩ ⟨s, u, i1, i0, i2, i3, i4, i5, i6⟩
      dsimp only at i2 i3 i4 i5 i6 ⊢
      unfold rs.encode_loop.body
      have ps : 0 < 2 ^ s := by positivity
      have bq : (2 * s + 1) * q ≤ 30 * q := Nat.mul_le_mul_right _ (by omega)
      split
      · have c : 1 < e.val := by scalar_tac
        obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by rcases u with _ | u <;> omega⟩
        have le : 2 * 2 ^ s ≤ 2 ^ (n + 2) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
        have := t.property
        step with ct_layer_spec h t b nb e (w := fun g l => T ((k0 + l) * 2 ^ s + g)) (B := (2 * s + 1) * q)
          (by omega) (by omega) (by omega) (fun g hg => i2 ▸ ht.2 s (by omega) g (i2 ▸ hg))
          (by rw [i4, i2, i3, show n + 2 = s + (u + 1) + 1 by omega]; ring) i5 as ⟨c, c1, c2⟩
        step as ⟨e1, he1⟩
        step as ⟨nb1, hnb1⟩
        have pu : 0 < 2 ^ u := by positivity
        refine ⟨⟨s + 1, u, by omega, by omega, by rw [pow_succ]; omega, by rw [pow_succ] at i3; omega, by omega,
          ?_, fun l hl => ?_⟩, by omega⟩
        · rw [show (2 * (s + 1) + 1) * q = (2 * s + 1) * q + 2 * q by ring]
          exact c2.all (by rw [c1, i4, i2, i3, show n + 2 = s + (u + 1) + 1 by omega]; ring)
        · rw [i2, i3] at c2
          rw [pow_succ' 2 s, ← pow_succ' 2 u]
          exact (i6 l hl).step tr (by omega) (by omega) (room l hl s (by omega)) (c2.fwd hl)
      · have c : e.val ≤ 1 := by scalar_tac
        obtain rfl : u = 0 := by
          rcases u with _ | u; · rfl
          have : 0 < 2 ^ u := by positivity
          rw [pow_succ] at i3; omega
        obtain rfl : s = n + 1 := by omega
        simp only [WP.spec_ok]
        exact ⟨i2, i4, fun k hk l hl => (i5 k hk l hl).trans_le bq, i6⟩
    · refine ⟨1, n, by omega, le_rfl, rfl, hd, by dsimp only; omega, y2, fun l hl => ?_⟩
      have g := Good.start T (k0 + l) (vw q row.val) 1 0 (2 ^ (n + 2))
      rw [← hP, p2] at g
      exact g.step tr (by omega) (by omega) (room l hl 0 (by omega)) (fun b hb => by
        obtain rfl : b = 0 := by omega
        simpa using y3 l hl 0 hb)
  step with key as ⟨b, nb, k1, k2, k3, k4⟩
  step with last_layer_spec h t b nb (w := fun g l => T ((k0 + l) * 2 ^ (n + 1) + g)) (by rw [k1, tl]; omega)
    (fun g hg => k1 ▸ ht.2 (n + 1) (by omega) g (k1 ▸ hg)) (by rw [k1, k2]; ring) k3 as ⟨r, r1, r2⟩
  refine ⟨by omega, r2.all (by rw [r1, k1, k2]; ring), fun l hl x hx => ?_⟩
  rw [k1] at r2
  have g := (k4 l hl).step tr (by omega) (by omega) (room l hl _ le_rfl) (r2.fwd hl)
  rw [← pow_succ'] at g
  simpa [hP] using g.done hx

theorem tw_lanes_spec (h : Zq.WF z q) (r : Slice U64) (hb : Bd q r.val) (base st : Usize)
    (hi : ∀ l < W.val, base.val + l * st.val < r.val.length) :
    rs.tw_lanes W z r base st ⦃ t => TwRep q t fun l => vw q r.val (base.val + l * st.val) ⦄ := by
  unfold rs.tw_lanes
  have := h.lt; have := r.property
  have key : rs.tw_lanes_loop z r base st (Array.repeat W 0#u64) (Array.repeat W 0#u64) 0#usize ⦃ a b =>
      ∀ l < W.val, Tw.Rep q ⟨a.val[l]!, b.val[l]!⟩ (vw q r.val (base.val + l * st.val)) ⦄ := by
    unfold rs.tw_lanes_loop
    apply loop.spec_decr_nat (fun (p : Lanes W × Lanes W × Usize) => W.val - p.2.2.val)
      (fun p => ∀ l < p.2.2.val, l < W.val →
        Tw.Rep q ⟨p.1.val[l]!, p.2.1.val[l]!⟩ (vw q r.val (base.val + l * st.val)))
    · rintro ⟨a, b, l⟩ i1
      dsimp only at i1 ⊢
      unfold rs.tw_lanes_loop.body
      split
      · have hl : l.val < W.val := by scalar_tac
        have := hi _ hl
        step as ⟨i, e1⟩
        step as ⟨j, e2⟩
        step with sidx as ⟨v, hv⟩
        have bv : v.val < q := hv ▸ hb _ (by omega)
        step with tw_spec h as ⟨t, ht⟩
        step as ⟨a1, ha⟩
        step as ⟨b1, hb1⟩
        step as ⟨l1, hl1⟩
        refine ⟨fun k hk hW => ?_, by omega⟩
        rw [ha, hb1, Array.set_val_eq, Array.set_val_eq, gset _ _ (by simpa using hl), gset _ _ (by simpa using hl)]
        split_ifs with e
        · subst e; rw [hv, e2, e1] at ht; exact ht
        · exact i1 k (by omega) hW
      · simp only [WP.spec_ok]
        exact fun k hk => i1 k (by scalar_tac) hk
    · simp
  step with key as ⟨a, b, hk⟩
  exact hk

theorem coset_fill_spec (h : Zq.WF z q) (r : Slice U64) (hb : Bd q r.val) (t : alloc.vec.Vec (rs.TwW W))
    (k0 nb : Usize) (hW : 0 < W.val) (ht : 2 * nb.val ≤ t.val.length) (hr : (k0.val + W.val) * nb.val ≤ r.val.length) :
    rs.coset_fill z r t k0 nb ⦃ u => u.val.length = t.val.length ∧ (∀ k < nb.val, u.val[k]! = t.val[k]!) ∧
      ∀ g < nb.val, TwRep q u.val[nb.val + g]! fun l => vw q r.val ((k0.val + l) * nb.val + g) ⦄ := by
  unfold rs.coset_fill rs.coset_fill_loop
  have := r.property; have := t.property
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec (rs.TwW W) × Usize) => nb.val - p.2.val)
    (fun p => p.1.val.length = t.val.length ∧ (∀ k < nb.val, p.1.val[k]! = t.val[k]!) ∧
      ∀ g < p.2.val, g < nb.val → TwRep q p.1.val[nb.val + g]! fun l => vw q r.val ((k0.val + l) * nb.val + g))
  · rintro ⟨x, g⟩ ⟨i1, i2, i3⟩
    dsimp only at i1 i2 i3 ⊢
    unfold rs.coset_fill_loop.body
    split
    · have hg : g.val < nb.val := by scalar_tac
      have : k0.val * nb.val + nb.val ≤ r.val.length := by nlinarith
      step as ⟨i, e1⟩
      step as ⟨j, e2⟩
      step with tw_lanes_spec (W := W) h r hb j nb (fun l hl => by rw [e2, e1]; nlinarith) as ⟨w, hw⟩
      step as ⟨k, e3⟩
      step as ⟨_, back, _, hback⟩
      step as ⟨g1, e4⟩
      subst hback
      have s : ∀ m, (x.set k w).val[m]! = if m = nb.val + g.val then w else x.val[m]! := fun m => by
        rw [alloc.vec.Vec.set_val_eq, gset _ _ (by omega), e3]
      refine ⟨by simp [i1], fun m hm => by rw [s, if_neg (by omega), i2 m hm], fun m hm h2 => ?_, by omega⟩
      rw [s]
      split_ifs with e
      · obtain rfl : m = g.val := by omega
        intro l hl
        have := hw l hl
        dsimp only at this ⊢
        rwa [e2, e1, show k0.val * nb.val + g.val + l * nb.val = (k0.val + l) * nb.val + g.val by ring] at this
      · exact i3 m (by omega) h2
    · simp only [WP.spec_ok]
      exact ⟨i1, i2, fun m hm => i3 m (by scalar_tac) hm⟩
  · exact ⟨rfl, fun _ _ => rfl, by simp⟩

theorem tw_table_spec (h : Zq.WF z q) (r : Slice U64) (t : alloc.vec.Vec (rs.TwW W)) (k0 nc : Usize)
    {ψ : ZMod q} {logn lc : ℕ} (hl : r.val.length = 2 ^ logn) (hb : Bd q r.val)
    (hr : ∀ k < 2 ^ logn, vw q r.val k = ψ ^ brv logn k) (hW : 0 < W.val) (hnc : nc.val = 2 ^ lc) (h15 : lc ≤ 15)
    (ht : t.val.length = 2 ^ lc) (hc : (k0.val + W.val) * 2 ^ lc ≤ 2 * 2 ^ logn) :
    rs.tw_table z r t k0 nc ⦃ u => Tab q u.val (fun k => ψ ^ brv logn k) k0.val lc ⦄ := by
  unfold rs.tw_table rs.tw_table_loop
  have b15 : 2 ^ lc ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) h15
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec (rs.TwW W) × Usize) => 2 ^ lc - p.2.val)
    (fun p => ∃ m ≤ lc, p.2.val = 2 ^ m ∧ p.1.val.length = 2 ^ lc ∧ ∀ s < m, ∀ g < 2 ^ s,
      TwRep q p.1.val[2 ^ s + g]! fun l => ψ ^ brv logn ((k0.val + l) * 2 ^ s + g))
  · rintro ⟨x, nb⟩ ⟨m, i0, i1, i2, i3⟩
    dsimp only at i1 i2 i3 ⊢
    unfold rs.tw_table_loop.body
    have pm : 0 < 2 ^ m := by positivity
    split
    · have c : m < lc := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 (by scalar_tac)
      have le : 2 * 2 ^ m ≤ 2 ^ lc := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) c
      have room : (k0.val + W.val) * nb.val ≤ 2 ^ logn := by
        have : (k0.val + W.val) * (2 * 2 ^ m) ≤ (k0.val + W.val) * 2 ^ lc := Nat.mul_le_mul_left _ le
        rw [mul_left_comm] at this
        rw [i1]; omega
      step with coset_fill_spec h r hb x k0 nb hW (by omega) (by omega) as ⟨y, y1, y2, y3⟩
      step as ⟨n1, hn1⟩
      refine ⟨⟨m + 1, by omega, by rw [pow_succ]; omega, by omega, fun s hs g hg => ?_⟩, by omega⟩
      by_cases e : s = m
      · subst e
        intro l hl'
        have := y3 g (by omega) l hl'
        dsimp only at this ⊢
        rw [hr _ (by nlinarith), i1] at this
        exact this
      · have : 2 * 2 ^ s ≤ 2 ^ m := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
        rw [y2 _ (by omega)]; exact i3 s (by omega) g hg
    · simp only [WP.spec_ok]
      obtain rfl : m = lc := le_antisymm i0 ((Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 (by scalar_tac))
      exact ⟨i2, i3⟩
  · exact ⟨0, by omega, rfl, ht, fun s hs => by omega⟩

/-- t is the table for cosets c0, ..., c0 + W - 1 of size 2^lc in the transform of size 2^logn with root ψ. -/
def CosetTab (q : ℕ) (t : List (rs.TwW W)) (ψ : ZMod q) (logn lc c0 : ℕ) : Prop :=
  Tab q t (fun k => ψ ^ brv logn k) (2 ^ (logn - lc) + c0) lc

theorem coset_tw_spec (h : Zq.WF z q) (r : Slice U64) (lc c0 : Usize) {ψ : ZMod q} {logn : ℕ}
    (hl : r.val.length = 2 ^ logn) (hb : Bd q r.val) (hr : ∀ k < 2 ^ logn, vw q r.val k = ψ ^ brv logn k)
    (h1 : 1 ≤ lc.val) (h15 : lc.val ≤ 15) (h16 : logn ≤ 16) (hW : 0 < W.val)
    (hc : (c0.val + W.val) * 2 ^ lc.val ≤ 2 ^ logn) :
    rs.coset_tw W z r lc c0 ⦃ t => CosetTab q t.val ψ logn lc.val c0.val ⦄ := by
  unfold rs.coset_tw
  have pl : 2 ^ 1 ≤ 2 ^ lc.val := Nat.pow_le_pow_right (by omega) h1
  have hle : lc.val ≤ logn := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 (by nlinarith)
  have e0 : 2 ^ logn = 2 ^ (logn - lc.val) * 2 ^ lc.val := by rw [← pow_add]; congr 1; omega
  have b15 : 2 ^ lc.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) h15
  have b16 : 2 ^ logn ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) h16
  have nb32 : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨nc, hnc⟩
  have hnc : nc.val = 2 ^ lc.val := by
    rw [hnc, Nat.one_shiftLeft]; apply Nat.mod_eq_of_lt; scalar_tac
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ (logn - lc.val) := by
    rw [hi, Nat.shiftRight_eq_div_pow, Slice.len_val, Slice.length, hl, e0, Nat.mul_div_cancel _ (by omega)]
  have : i.val ≤ 2 ^ 16 ∧ c0.val ≤ 2 ^ 16 := ⟨by nlinarith, by nlinarith⟩
  step as ⟨k0, hk0⟩
  have room : (k0.val + W.val) * 2 ^ lc.val ≤ 2 * 2 ^ logn := by
    rw [hk0, hi, add_assoc, add_mul _ _ (2 ^ lc.val), ← e0]; omega
  step with alloc.vec.from_elem_spec (rs.TwW.Insts.CoreCloneClone W) _ nc rfl as ⟨t, ht', ht⟩
  have ht : t.val.length = 2 ^ lc.val := by scalar_tac
  unfold CosetTab
  rw [← hi, ← hk0]
  exact tw_table_spec h r t k0 nc hl hb hr hW hnc h15 ht room

theorem eval_poly (l : List U64) {n : ℕ} (h : l.length ≤ n) (x : ZMod q) :
    (poly q l).eval x = ∑ j ∈ Finset.range n, vw q l j * x ^ j := by
  rw [poly, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  exact Finset.sum_subset (Finset.range_mono h) fun j _ hj => by
    rw [vw_of_le (by simpa using hj), zero_mul]

/-- Entry x of lane l is the value of the row at point (c0 + l) 2^lc + x of the long transform. -/
theorem rs_encode_spec (h : Zq.WF z q) (t : Slice (rs.TwW W)) (row : Slice U64) (out : Slice (Array U64 W))
    {ψ : ZMod q} {logn lc c0 : ℕ} (hψ : ψ ^ 2 ^ logn = -1) (ht : CosetTab q t.val ψ logn lc c0)
    (h2 : 2 ≤ lc) (h15 : lc ≤ 15) (hle : lc ≤ logn) (hc : (c0 + W.val) * 2 ^ lc ≤ 2 ^ logn)
    (hl : out.val.length = 2 ^ lc) (hr : row.val.length ≤ 2 ^ lc) (hb : Bd q row.val) :
    rs.rs_encode z t row out ⦃ r => r.val.length = 2 ^ lc ∧ ∀ x < 2 ^ lc, ∀ l < W.val,
      r.val[x]!.val[l]!.val < q ∧
      (r.val[x]!.val[l]!.val : ZMod q) = (poly q row.val).eval (nttPoint logn ψ ((c0 + l) * 2 ^ lc + x)) ⦄ := by
  have e0 : 2 ^ logn = 2 ^ (logn - lc) * 2 ^ lc := by rw [← pow_add]; congr 1; omega
  have hN : (2 ^ (logn - lc) + c0 + W.val) * 2 ^ lc ≤ 2 * 2 ^ logn := by rw [add_assoc, add_mul, ← e0]; omega
  have key : rs.rs_encode z t row out ⦃ r => r.val.length = 2 ^ lc ∧ All q r.val ∧ ∀ l < W.val, ∀ x < 2 ^ lc,
      lane q r.val l x = ∑ j ∈ Finset.range (2 ^ lc), vw q row.val j *
        nd (fun k => ψ ^ brv logn k) ((2 ^ (logn - lc) + c0 + l) * 2 ^ lc + x) ^ j ⦄ := by
    unfold rs.rs_encode
    rw [ite_self]
    exact encode_spec h t row out (tree_roots hψ) ht h2 h15 (le_add_right Nat.one_le_two_pow) hN hl hr hb
  apply WP.spec_mono key
  rintro r ⟨r1, r2, r3⟩
  refine ⟨r1, fun x hx l hl => ⟨r2 x (by omega) l hl, ?_⟩⟩
  have := r3 l hl x hx
  rw [add_assoc, add_mul, ← e0, add_assoc, nd_roots hψ (by nlinarith)] at this
  rw [eval_poly _ hr, ← this]; rfl

/-! The encoder overwrites an output of even length, for any arguments. -/

theorem slice_ext {α} [Inhabited α] {a b : Slice α} (l : a.val.length = b.val.length)
    (e : ∀ k < a.val.length, a.val[k]! = b.val[k]!) : a = b := by
  rw [Slice.eq_iff]
  exact List.ext_getElem l fun j h1 h2 => by rw [← getElem!_pos, ← getElem!_pos]; exact e j h1

theorem spread_eq (row : Slice U64) (a b : Slice (Lanes W)) {d : ℕ} (ha : a.val.length = 2 * d)
    (hb : b.val.length = 2 * d) : rs.spread row a = rs.spread row b := by
  obtain ⟨r, e, l, f⟩ := WP.spec_imp_exists (spread_spec row a ha)
  obtain ⟨r', e', l', f'⟩ := WP.spec_imp_exists (spread_spec row b hb)
  have ext : ∀ x y : Lanes W, (∀ l < W.val, ln x l = ln y l) → x = y := fun x y h => by
    rw [Array.eq_iff]
    exact List.ext_getElem (by simp) fun j h1 h2 => by
      rw [← getElem!_pos, ← getElem!_pos]; exact UScalar.eq_of_val_eq (h j (by simpa using h1))
  rw [e, e', slice_ext (a := r) (b := r') (by omega) fun k hk => ext _ _ fun i hi => ?_]
  by_cases c : k < d
  · exact (f k c i hi).1.trans (f' k c i hi).1.symm
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + d := ⟨k - d, by omega⟩
    exact (f j (by omega) i hi).2.trans (f' j (by omega) i hi).2.symm

theorem rs_encode_eq (z : zq.Zq) (t : Slice (rs.TwW W)) (row : Slice U64) (a b : Slice (Lanes W)) {d : ℕ}
    (ha : a.val.length = 2 * d) (hb : b.val.length = 2 * d) : rs.rs_encode z t row a = rs.rs_encode z t row b := by
  have l : a.len = b.len := by scalar_tac
  unfold rs.rs_encode rs.encode
  simp only [l, spread_eq row a b ha hb]

end Sylvanite.Impl.Rs
