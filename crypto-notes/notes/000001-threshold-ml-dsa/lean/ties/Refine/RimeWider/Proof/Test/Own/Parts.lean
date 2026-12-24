import Refine.RimeWider.Proof.Test.Own.Check
import Refine.RimeWider.Proof.Test.Own.Accept
import Refine.RimeWider.Proof.Test.Own.Level
import Refine.RimeWider.Proof.Rows
/-! # own.rs: vectors of the crate rime -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.RimeWider.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_wider
open Rime.Tie (Poly co1 pz vz pair Sized IsPair In Is65 Chal Both)
scoped instance : Rime.Tie.Form := { mode := .plain }
variable [X : rime_wider.Ext]

/-- A loop that copies x[a + l] into place l of s, for l below n. -/
theorem copy_loop (body : Span × Slice Poly → Result (ControlFlow (Span × Slice Poly) (Slice Poly))) (x s : Slice Poly) (a n : ℕ)
    (b : Usize) (hb : b.val = n) (hn : n ≤ s.val.length)
    (hs : ∀ (i : Usize) it it' (t : Slice Poly), i.val < n → nextOf it = ok (some i, it') → t.val.length = s.val.length →
      body (it, t) ⦃ r => ∃ t', r = cont (it', t') ∧ t'.val = t.val.set i.val x.val[a + i.val]! ⦄)
    (hd : ∀ it it' t, nextOf it = ok (none, it') → body (it, t) ⦃ r => r = done t ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.val.length = s.val.length ∧ ∀ j < s.val.length,
      r.val[j]! = if j < n then x.val[a + j]! else s.val[j]! ⦄ := by
  refine index_loop body (fun k (t : Slice Poly) => t.val.length = s.val.length ∧ ∀ j < s.val.length,
    t.val[j]! = if j < k then x.val[a + j]! else s.val[j]!) _ _ _ _ (by simp) ⟨rfl, fun j _ => by simp⟩ ?_ ?_
  · rintro i it it' t hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' t (by omega) e h1) ?_
    rintro _ ⟨t', rfl, ht⟩
    refine ⟨_, rfl, by simp [ht, h1], fun j hj => ?_⟩
    rw [ht, AllLive.Tie.get_set _ _ _ _ (by omega)]
    by_cases c : j = i.val
    · subst c; simp
    · rw [if_neg c, h2 j hj]; split_ifs <;> first | rfl | omega
  · rintro it it' t e ⟨h1, h2⟩
    exact spec_mono (hd it it' t e) fun r hr => ⟨t, hr, by rw [hb] at h2; exact ⟨h1, h2⟩⟩

theorem vector_spec (x : Slice Poly) (hx : x.val.length = 11) :
    own.vector x ⦃ v => (rime.arith.Pair.one v).val = x.val.take 5 ∧ (rime.arith.Pair.two v).val = x.val.drop 5 ⦄ := by
  unfold own.vector rime.parts.Vector.zero rime.parts.Vector.parts
  step with level_spec as ⟨l, hl⟩
  step with Rime.Tie.zero_spec as ⟨w, w1, w2⟩
  rw [L_val, K_val]
  refine spec_bind (Pₘ := fun d => d = w.one.deref_mut) ((spec_ok _).2 rfl) fun d1 hd1 => ?_
  subst hd1
  refine spec_bind (Pₘ := fun d => d = ((w.one.slice, w.two.slice), fun p => ({ one := ⟨p.1⟩, two := ⟨p.2⟩ } : rime.arith.Pair))) ?_ fun d2 hd2 => ?_
  · exact spec_bind (Pₘ := fun d => d = w.two.deref_mut) ((spec_ok _).2 rfl) fun d hd => by subst hd; exact (spec_ok _).2 rfl
  subst hd2
  show (own.vector_loop0 ⟨0#usize, 5#usize⟩ x w.one.slice >>= fun one1 => own.vector_loop1 ⟨0#usize, 6#usize⟩ x w.two.slice >>= fun two1 =>
    ok ({ one := ⟨one1⟩, two := ⟨two1⟩ } : rime.arith.Pair)) ⦃ v => (rime.arith.Pair.one v).val = x.val.take 5 ∧ (rime.arith.Pair.two v).val = x.val.drop 5 ⦄
  have l5 : w.one.slice.val.length = 5 := by show w.one.val.length = 5; rw [w1, List.length_replicate, hl.l']
  have l6 : w.two.slice.val.length = 6 := by show w.two.val.length = 6; rw [w2, List.length_replicate, hl.k]
  refine spec_bind (copy_loop _ x w.one.slice 0 5 5#usize rfl (by omega) ?_ ?_) fun a ⟨a1, a2⟩ => ?_
  · intro i it it' t hi e ht
    unfold own.vector_loop0.body
    simp only [e, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    rw [s_post, a_post]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show i.val < x.val.length by omega)]
  · intro it it' t e
    dsimp only
    unfold own.vector_loop0.body
    simp [e]
  refine spec_bind (copy_loop _ x w.two.slice 5 6 6#usize rfl (by omega) ?_ ?_) fun b ⟨b1, b2⟩ => ?_
  · intro k it it' t hk e ht
    unfold own.vector_loop1.body
    simp only [e, bind_tc_ok, L_val]
    step*
    refine ⟨_, rfl, ?_⟩
    rw [s_post, a_post]
    have hk' : 5 + k.val < x.val.length := by omega
    simp [List.getElem!_eq_getElem?_getD, i_post, List.getElem?_eq_getElem hk']
  · intro it it' t e
    dsimp only
    unfold own.vector_loop1.body
    simp [e]
  refine (spec_ok _).2 ⟨?_, ?_⟩
  · show a.val = x.val.take 5
    refine AllLive.Tie.ext_get (by simp [a1, l5, hx]) fun j hj => ?_
    rw [a1] at hj
    rw [a2 j hj, if_pos (by omega)]
    simp [List.getElem!_eq_getElem?_getD, show j < 5 by omega]
  · show b.val = x.val.drop 5
    refine AllLive.Tie.ext_get (by simp [b1, l6, hx]) fun j hj => ?_
    rw [b1] at hj
    rw [b2 j hj, if_pos (by omega)]
    simp [List.getElem!_eq_getElem?_getD]

/-- Coefficient p of a run of polynomials of signed words. -/
def cw {ty : IScalarTy} (v : List (Std.Array (IScalar ty) 256#usize)) (p : ℕ) : ℤ := ((v[p / 256]!).val[p % 256]!).val
theorem cw_at {ty : IScalarTy} (v : List (Std.Array (IScalar ty) 256#usize)) (l j : ℕ) (hj : j < 256) :
    cw v (256 * l + j) = ((v[l]!).val[j]!).val := by
  rw [cw, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega]

theorem in_range_spec (r : alloc.vec.Vec (Std.Array I64 256#usize)) (hr : r.val.length = 11) :
    own.in_range r ⦃ b => b = true ↔ ∀ p < 2816, -2 ^ 29 < cw r.val p ∧ cw r.val p < 2 ^ 29 ⦄ := by
  unfold own.in_range own.in_range_loop0
  rw [L_val, K_val]
  step as ⟨n, hn⟩
  refine spec_mono (all_loop _ (fun l => ∀ j < 256, -2 ^ 29 < cw r.val (256 * l + j) ∧ cw r.val (256 * l + j) < 2 ^ 29) 0#usize n true
    (by simp) ?_ ?_) fun b hb => ?_
  · intro l it it' x _ hl e
    unfold own.in_range_loop0.body
    simp only [e, bind_tc_ok]
    unfold own.in_range_loop0_loop0
    refine spec_bind (all_loop _ (fun j => -2 ^ 29 < cw r.val (256 * l.val + j) ∧ cw r.val (256 * l.val + j) < 2 ^ 29) 0#usize 256#usize x
      (by simp) ?_ ?_) fun y hy => (spec_ok _).2 ⟨y, rfl, by rw [hy]; simp⟩
    · intro j jt jt' z _ hj f
      unfold own.in_range_loop0_loop0.body
      simp only [f, bind_tc_ok]
      step*
      refine ⟨_, rfl, ?_⟩
      rw [cw_at _ _ _ (by simpa using hj)]
      have e1 : i1.val = 2 ^ 29 := by rw [i1_post]; simp [I64.size, I64.numBits, Int.bmod, Int.shiftLeft_eq]
      have e3 : i3.val = 2 ^ 29 := by rw [i3_post]; simp [I64.size, I64.numBits, Int.bmod, Int.shiftLeft_eq]
      have hl' : l.val < r.val.length := by rw [hr]; omega
      have hj' : j.val < 256 := by simpa using hj
      have vi : i.val = (((r.val[l.val]!).val[j.val]!)).val := by
        rw [i_post, a_post, getElem!_pos r.val l.val hl', getElem!_pos _ j.val (by simp; omega)]
      have vi2 : i2.val = (((r.val[l.val]!).val[j.val]!)).val := by
        rw [i2_post, a1_post, getElem!_pos r.val l.val hl', getElem!_pos _ j.val (by simp; omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [show (i < i1) ↔ i.val < i1.val from Iff.rfl, show (i2 > i4) ↔ i4.val < i2.val from Iff.rfl, e1, i4_post, e3, vi, vi2]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, by omega⟩
    · intro jt jt' z f
      unfold own.in_range_loop0_loop0.body
      simp [f]
  · intro it it' x e
    unfold own.in_range_loop0.body
    simp [e]
  · rw [hb]
    constructor
    · rintro ⟨-, h⟩ p hp
      have := h (p / 256) (by simp) (by omega) (p % 256) (by omega)
      rwa [show 256 * (p / 256) + p % 256 = p by omega] at this
    · intro h
      exact ⟨rfl, fun l _ hl j hj => h _ (by omega)⟩

theorem cw_set {ty : IScalarTy} (v : List (Std.Array (IScalar ty) 256#usize)) (l : ℕ) (j : Usize) (x : IScalar ty) (hl : l < v.length)
    (hj : j.val < 256) (p : ℕ) : cw (v.set l ((v[l]!).set j x)) p = if p = 256 * l + j.val then x.val else cw v p := by
  unfold cw
  rw [AllLive.Tie.get_set _ _ _ _ hl]
  by_cases c : p / 256 = l
  · rw [if_pos c, Refine.Mldsa.set_get _ _ _ _ (by simpa using hj), c]
    split_ifs <;> first | rfl | omega
  · rw [if_neg c, if_neg (by omega)]

/-- The copy into words of 32 bits of the first k places. -/
def copied (r : List (Std.Array I64 256#usize)) (k p : ℕ) : ℤ := if p < k then (cw r p).bmod (2 ^ 32) else 0

theorem scaled_inner (r : alloc.vec.Vec (Std.Array I64 256#usize)) (hr : r.val.length = 11) (l : Usize) (hl : l.val < 11)
    (v : alloc.vec.Vec (Std.Array I32 256#usize)) (hv : v.val.length = 11)
    (h : ∀ p < 2816, cw v.val p = copied r.val (256 * l.val) p) :
    own.scaled_loop0_loop0 ⟨0#usize, 256#usize⟩ r v l ⦃ w => w.val.length = 11 ∧
      ∀ p < 2816, cw w.val p = copied r.val (256 * l.val + 256) p ⦄ := by
  unfold own.scaled_loop0_loop0
  refine index_loop _ (fun k (w : alloc.vec.Vec (Std.Array I32 256#usize)) => w.val.length = 11 ∧
    ∀ p < 2816, cw w.val p = copied r.val (256 * l.val + k) p) _ _ _ _ (by simp) ⟨hv, by simpa using h⟩ ?_ ?_
  · rintro j it it' w hj e ⟨h1, h2⟩
    unfold own.scaled_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step*
    have hl' : l.val < w.val.length := by omega
    have hj' : j.val < 256 := by simpa using hj
    have ew : (index_mut_back a2).val = w.val.set l.val ((w.val[l.val]!).set j i1) := by
      rw [index_mut_back_post, a2_post, a1_post, getElem!_pos w.val l.val hl']; simp
    refine ⟨_, rfl, by rw [ew, List.length_set, h1], fun p hp => ?_⟩
    rw [ew, cw_set _ _ _ _ hl' hj']
    have vi : i1.val = (cw r.val (256 * l.val + j.val)).bmod (2 ^ 32) := by
      rw [i1_post, IScalar.cast_val_eq, i_post, a_post, cw_at _ _ _ hj', getElem!_pos r.val l.val (by omega),
        getElem!_pos _ j.val (by simp; omega)]
      rfl
    unfold copied
    by_cases c : p = 256 * l.val + j.val
    · rw [if_pos c, vi, if_pos (by omega), c]
    · rw [if_neg c, h2 p hp]; unfold copied
      split_ifs <;> first | rfl | omega
  · rintro it it' w e hw
    unfold own.scaled_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, hw⟩

theorem scaled_outer (r : alloc.vec.Vec (Std.Array I64 256#usize)) (hr : r.val.length = 11)
    (v : alloc.vec.Vec (Std.Array I32 256#usize)) (hv : v.val.length = 11) (h : ∀ p < 2816, cw v.val p = 0) :
    own.scaled_loop0 ⟨0#usize, 11#usize⟩ r v ⦃ w => w.val.length = 11 ∧ ∀ p < 2816, cw w.val p = (cw r.val p).bmod (2 ^ 32) ⦄ := by
  unfold own.scaled_loop0
  refine index_loop _ (fun k (w : alloc.vec.Vec (Std.Array I32 256#usize)) => w.val.length = 11 ∧
    ∀ p < 2816, cw w.val p = copied r.val (256 * k) p) _ _ _ _ (by simp) ⟨hv, fun p hp => by simp [copied, h p hp]⟩ ?_ ?_
  · rintro l it it' w hl e ⟨h1, h2⟩
    unfold own.scaled_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (scaled_inner r hr l (by simpa using hl) w h1 h2) fun w' ⟨h3, h4⟩ => (spec_ok _).2 ⟨w', rfl, h3, fun p hp => ?_⟩
    rw [h4 p hp]; congr 1
  · rintro it it' w e ⟨h1, h2⟩
    unfold own.scaled_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, h1, fun p hp => by rw [h2 p hp]; simp [copied, hp]⟩

/-- The first and the second part of a run of eleven polynomials. -/
def split (f : ℕ → ℤ) : Common.Pair := (fun i : Fin (5 * 256) => f i.val, fun i : Fin (6 * 256) => f (1280 + i.val))
theorem take_get {T : Type} [Inhabited T] (l : List T) {k n : ℕ} (h : k < n) : (l.take n)[k]! = l[k]! := by
  simp [List.getElem!_eq_getElem?_getD, h]
theorem drop_get {T : Type} [Inhabited T] (l : List T) (n k : ℕ) : (l.drop n)[k]! = l[n + k]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]

theorem vector_pair (x : Slice Poly) (hx : x.val.length = 11) {B : ℕ} (hb : ∀ p < 2816, |cw x.val p| ≤ B) :
    own.vector x ⦃ v => IsPair B v (split (cw x.val)) ⦄ := by
  refine spec_mono (vector_spec x hx) fun v ⟨h1, h2⟩ => ?_
  have l1 : (rime.arith.Pair.one v).val.length = 5 := by rw [h1]; simp [hx]
  have l2 : (rime.arith.Pair.two v).val.length = 6 := by rw [h2]; simp [hx]
  have c1 : ∀ i < 1280, Rime.Tie.coef (rime.arith.Pair.one v).val i = cw x.val i := fun i hi => by
    rw [Rime.Tie.coef, co1, cw, h1, take_get _ (show i / 256 < 5 by omega)]
  have c2 : ∀ i < 1536, Rime.Tie.coef (rime.arith.Pair.two v).val i = cw x.val (1280 + i) := fun i hi => by
    rw [Rime.Tie.coef, co1, cw, h2, drop_get, show 5 + i / 256 = (1280 + i) / 256 by omega,
      show i % 256 = (1280 + i) % 256 by omega]
  refine ⟨⟨l1, l2⟩, Prod.ext (funext fun i => ?_) (funext fun i => ?_), Rime.Tie.in_of_abs fun i hi => ?_,
    Rime.Tie.in_of_abs fun i hi => ?_⟩
  · simp only [pair, vz, split]; exact c1 i (by omega)
  · simp only [pair, vz, split]; exact c2 i (by omega)
  · rw [c1 i (by omega)]; exact hb i (by omega)
  · rw [c2 i (by omega)]; exact hb _ (by omega)

theorem parts_scaled (x : rime.arith.Pair) {B : ℕ} {y : Common.Pair} (h : IsPair B x y) (hB : B < 2 ^ 29) :
    rime.parts.scaled own.SET x ⦃ r => IsPair (4 * B) r (Rime.scaled y) ⦄ := by
  unfold rime.parts.scaled
  refine spec_bind level_spec fun l hl => spec_bind (Rime.Tie.zeros_eq _) fun u hu => spec_bind (Rime.Tie.zeros_eq _) fun v hv => ?_
  have cu (i : ℕ) : Rime.Tie.coef u.val i = 0 := by rw [hu, Rime.Tie.coef_zeros]
  have cv (i : ℕ) : Rime.Tie.coef v.val i = 0 := by rw [hv, Rime.Tie.coef_zeros]
  have z : IsPair 0 ⟨u, v⟩ 0 := ⟨⟨by simp [hu, hl.l'], by simp [hv, hl.k]⟩, Prod.ext (funext fun i => cu i) (funext fun i => cv i),
    Rime.Tie.in_of_abs fun i _ => by simp [cu], Rime.Tie.in_of_abs fun i _ => by simp [cv]⟩
  refine spec_bind (Rime.Tie.add_scaled_spec 1#i32 x _ h z (by simp; omega) (by decide)) fun r hr => ?_
  simpa [rime.wipe.Wiped.new] using hr

theorem own_scaled_spec (r : alloc.vec.Vec (Std.Array I64 256#usize)) (hr : r.val.length = 11) {B : ℕ} (hB : B < 2 ^ 29)
    (h : ∀ p < 2816, |cw r.val p| ≤ B) : own.scaled r ⦃ v => IsPair (4 * B) v (Rime.scaled (split (cw r.val))) ⦄ := by
  unfold own.scaled
  rw [L_val, K_val]
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 (Array.repeat 256#usize 0#i32)
    fun x _ => rfl)
  step as ⟨n, hn⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ n e) fun v hv => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  step as ⟨n', hn'⟩
  have zr : ∀ p < 2816, cw v.val p = 0 := fun p hp => by
    rw [cw, hv.1, AllLive.Tie.replicate_get _ _ _ (by omega), Array.repeat_val,
      AllLive.Tie.replicate_get _ _ _ (show p % 256 < (256#usize).val by simp; omega)]
    rfl
  have hn11 : n'.val = 11 := by omega
  have e11 : n' = 11#usize := by scalar_tac
  subst e11
  refine spec_bind (scaled_outer r hr v (by rw [hv.1]; simp; omega) zr) fun w ⟨w1, w2⟩ => ?_
  have eq : ∀ p < 2816, cw w.val p = cw r.val p := fun p hp => by
    rw [w2 p hp]; have := h p hp; exact Int.bmod_eq_of_le (by rw [abs_le] at this; omega) (by rw [abs_le] at this; omega)
  refine spec_bind (vector_pair (alloc.vec.Vec.deref w) (by simpa using w1) (B := B) fun p hp => by simpa [eq p hp] using h p hp)
    fun v1 hv1 => ?_
  have es : split (cw (alloc.vec.Vec.deref w).val) = split (cw r.val) := by
    simp only [split, deref_val]
    exact Prod.ext (funext fun i => eq _ (by omega)) (funext fun i => eq _ (by omega))
  rw [es] at hv1
  exact parts_scaled v1 hv1 hB
end Refine.RimeWider.Own
