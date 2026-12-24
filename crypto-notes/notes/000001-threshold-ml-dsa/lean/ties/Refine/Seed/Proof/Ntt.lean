import Refine.Seed.Proof.MlKem
import Refine.Seed.Statement.Keys
import Refine.Seed.Proof.Vectors

/-! # The Varve keys' NTT, its inverse and the product of the matrix

With γ i = 17^(2 BitRev7(i) + 1), ev h w m is the value at γ (m / 2) of the even or odd half, as m is even or odd, of the
block of 2h places that holds m. A forward layer of butterflies halves the blocks and keeps these values, and an
inverse layer doubles blocks and values. -/

namespace Refine.Seed.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow varve_keys Refine.Seed Rust Finset

/-! ## Layers of butterflies on values -/

def zeta (k : ℕ) : F := 17 ^ bitRev7 k
def gam (i : ℕ) : F := 17 ^ (2 * bitRev7 i + 1)
/-- A forward layer. Block b reads zeta (128 / len + b). -/
def fwd (len : ℕ) (w : ℕ → F) (x : ℕ) : F :=
  if x % (2 * len) < len then w x + zeta (128 / len + x / (2 * len)) * w (x + len)
  else w (x - len) - zeta (128 / len + x / (2 * len)) * w x
/-- An inverse layer. Block b reads zeta (256 / len - 1 - b). -/
def bwd (len : ℕ) (w : ℕ → F) (x : ℕ) : F :=
  if x % (2 * len) < len then w x + w (x + len) else zeta (256 / len - 1 - x / (2 * len)) * (w x - w (x - len))
def ev (h : ℕ) (w : ℕ → F) (m : ℕ) : F := ∑ q ∈ range h, w (2 * h * (m / (2 * h)) + 2 * q + m % 2) * gam (m / 2) ^ q
/-- Half the lengths of the seven layers. -/
def halves : List ℕ := [1, 2, 4, 8, 16, 32, 64]

theorem mem_halves {h : ℕ} (hh : h ∈ halves) : h = 1 ∨ h = 2 ∨ h = 4 ∨ h = 8 ∨ h = 16 ∨ h = 32 ∨ h = 64 := by
  simpa [halves] using hh
theorem pow128 : (17 : F) ^ 128 = -1 := by decide +kernel
theorem pow256 : (17 : F) ^ 256 = 1 := by decide +kernel
theorem brv_root : ∀ h ∈ halves, ∀ m < 256, (2 * bitRev7 (m / 2) + 1) * h % 256 =
    (if m / (2 * h) % 2 = 0 then 0 else 128) + bitRev7 (128 / (2 * h) + m / (2 * (2 * h))) := by decide +kernel
theorem brv_pair : ∀ h ∈ halves, ∀ b < 64, b < 128 / (2 * h) →
    bitRev7 (128 / (2 * h) + b) + bitRev7 (256 / (2 * h) - 1 - b) = 128 := by decide +kernel
theorem brv_lt : ∀ i < 128, bitRev7 i < 128 := by decide +kernel

theorem ev_congr {h : ℕ} (hh : h ∈ halves ∨ h = 128) {w w' : ℕ → F} (e : ∀ x < 256, w x = w' x) {m : ℕ} (hm : m < 256) :
    ev h w m = ev h w' m := by
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  rw [e]
  rcases hh with hh | rfl
  · rcases mem_halves hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · omega
theorem ev_one (w : ℕ → F) (m : ℕ) : ev 1 w m = w m := by
  simp only [ev, range_one, sum_singleton, pow_zero, mul_one]; congr 1; omega
theorem ev_smul (h : ℕ) (c : F) (w : ℕ → F) (m : ℕ) : ev h (fun x => c * w x) m = c * ev h w m := by
  simp only [ev, mul_sum, mul_assoc]

theorem ev_fwd {h : ℕ} (hh : h ∈ halves) (w : ℕ → F) {m : ℕ} (hm : m < 256) :
    ev h (fwd (2 * h) w) m = ev (2 * h) w m := by
  have hz : gam (m / 2) ^ h = (if m / (2 * h) % 2 = 0 then 1 else -1) * zeta (128 / (2 * h) + m / (2 * (2 * h))) := by
    rw [gam, ← pow_mul, pow_eq_pow_mod _ pow256, brv_root h hh m hm, zeta, pow_add]
    split_ifs
    · ring
    · rw [pow128]
  have hs : ev (2 * h) w m = ∑ q ∈ range h, (w (2 * (2 * h) * (m / (2 * (2 * h))) + 2 * q + m % 2) * gam (m / 2) ^ q +
      w (2 * (2 * h) * (m / (2 * (2 * h))) + 2 * (h + q) + m % 2) * gam (m / 2) ^ (h + q)) := by
    rw [sum_add_distrib, ← sum_range_add (fun q => w (2 * (2 * h) * (m / (2 * (2 * h))) + 2 * q + m % 2) * gam (m / 2) ^ q),
      ← two_mul]
    rfl
  rw [hs, ev]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  rw [pow_add, hz, fwd]
  by_cases hc : m / (2 * h) % 2 = 0
  · obtain ⟨a2, a3, a4, a5⟩ : (2 * h * (m / (2 * h)) + 2 * q + m % 2) % (2 * (2 * h)) < 2 * h ∧
        (2 * h * (m / (2 * h)) + 2 * q + m % 2) / (2 * (2 * h)) = m / (2 * (2 * h)) ∧
        2 * h * (m / (2 * h)) + 2 * q + m % 2 + 2 * h = 2 * (2 * h) * (m / (2 * (2 * h))) + 2 * (h + q) + m % 2 ∧
        2 * h * (m / (2 * h)) + 2 * q + m % 2 = 2 * (2 * h) * (m / (2 * (2 * h))) + 2 * q + m % 2 := by
      rcases mem_halves hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [if_pos a2, if_pos hc, a3, a4, a5]
    ring
  · obtain ⟨a2, a3, a4, a5⟩ : ¬ (2 * h * (m / (2 * h)) + 2 * q + m % 2) % (2 * (2 * h)) < 2 * h ∧
        (2 * h * (m / (2 * h)) + 2 * q + m % 2) / (2 * (2 * h)) = m / (2 * (2 * h)) ∧
        2 * h * (m / (2 * h)) + 2 * q + m % 2 - 2 * h = 2 * (2 * h) * (m / (2 * (2 * h))) + 2 * q + m % 2 ∧
        2 * h * (m / (2 * h)) + 2 * q + m % 2 = 2 * (2 * h) * (m / (2 * (2 * h))) + 2 * (h + q) + m % 2 := by
      rcases mem_halves hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [if_neg a2, if_neg hc, a3, a4, a5]
    ring

theorem zeta_pair {h : ℕ} (hh : h ∈ halves) (b : ℕ) (hb : b < 128 / (2 * h)) :
    zeta (128 / (2 * h) + b) * zeta (256 / (2 * h) - 1 - b) = -1 := by
  have : b < 64 := by rcases mem_halves hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [zeta, zeta, ← pow_add, brv_pair h hh b this hb, pow128]

/-- A forward layer undoes an inverse layer up to the factor 2. -/
theorem fwd_bwd {h : ℕ} (hh : h ∈ halves) (w : ℕ → F) {x : ℕ} (hx : x < 256) :
    fwd (2 * h) (bwd (2 * h) w) x = 2 * w x := by
  rw [fwd]
  by_cases hc : x % (2 * (2 * h)) < 2 * h
  · obtain ⟨a2, a3, a4⟩ : ¬ (x + 2 * h) % (2 * (2 * h)) < 2 * h ∧ (x + 2 * h) / (2 * (2 * h)) = x / (2 * (2 * h)) ∧
        x / (2 * (2 * h)) < 128 / (2 * h) := by
      rcases mem_halves hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [if_pos hc, bwd, bwd, if_pos hc, if_neg a2, a3, Nat.add_sub_cancel]
    linear_combination (w (x + 2 * h) - w x) * zeta_pair hh _ a4
  · obtain ⟨a1, a2, a4⟩ : x - 2 * h + 2 * h = x ∧ (x - 2 * h) % (2 * (2 * h)) < 2 * h ∧
        x / (2 * (2 * h)) < 128 / (2 * h) := by
      rcases mem_halves hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [if_neg hc, bwd, bwd, if_neg hc, if_pos a2, a1]
    linear_combination (w (x - 2 * h) - w x) * zeta_pair hh _ a4

theorem ev_bwd {h : ℕ} (hh : h ∈ halves) (w : ℕ → F) {m : ℕ} (hm : m < 256) :
    ev (2 * h) (bwd (2 * h) w) m = 2 * ev h w m := by
  rw [← ev_fwd hh _ hm, ev_congr (Or.inl hh) (fun x hx => fwd_bwd hh w hx) hm, ev_smul]

/-- The values of block b of a list of words. -/
def blk (l : List U16) (b : ℕ) (x : ℕ) : F := fv l[256 * b + x]!

theorem getD_fvs (l : List U16) (j : ℕ) : (fvs l).getD j 0 = fv l[j]! := by
  by_cases h : j < l.length
  · simp [fvs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · rw [List.getD_eq_default _ _ (by simpa [fvs] using h), getElem!_neg l j h]; rfl
theorem block_fvs (l : List U16) (b : ℕ) (x : Fin 256) : block (fvs l) b x = blk l b x := getD_fvs _ _
theorem nttOne_block (l : List U16) (b : ℕ) (m : Fin 256) : nttOne (block (fvs l) b) m = ev 128 (blk l b) m := by
  have hm := m.isLt
  rw [nttOne, ev, Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [block_fvs, gam, ← pow_mul, show m.val / (2 * 128) = 0 by omega]
  simp only [Nat.mul_zero, Nat.zero_add]

/-! ## The table of roots -/

theorem size_big : 256 ≤ Usize.size := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]

/-- The bits of i below k, each moved to its place from the top. -/
def orRev (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => orRev i k ||| (i >>> k &&& 1) <<< (6 - k)
theorem orRev_eq : ∀ i < 128, orRev i 7 = bitRev7 i := by decide +kernel

@[step] theorem reversed_spec (i : Usize) (hi : i.val < 128) : ring.reversed i ⦃ r => r.val = bitRev7 i.val ⦄ := by
  unfold ring.reversed ring.reversed_loop
  refine Rust.span_loop Rust.stepsSize _ (fun k (out : Usize) => out.val = orRev i.val k) _ _ _ _ (by simp [orRev]) ?_ ?_
  · rintro k it it' out - h2 e h3
    have hk : k.val < 7 := h2
    have hb := System.Platform.numBits_eq
    unfold ring.reversed_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    have n1 : k.val < System.Platform.numBits := by omega
    step as ⟨i1, ei1, _⟩
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    have t3 : i3.val = 6 - k.val := by scalar_tac
    have n3 : i3.val < System.Platform.numBits := by omega
    step as ⟨i4, ei4, _⟩
    step as ⟨o1, eo1⟩
    refine Or.inl ⟨o1, rfl, ?_⟩
    have l2 : (i.val >>> k.val &&& 1) <<< (6 - k.val) < Usize.size := by
      have a : i.val >>> k.val &&& 1 ≤ 1 := Nat.and_le_right
      have b : 2 ^ (6 - k.val) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have d : 256 ≤ Usize.size := size_big
      rw [Nat.shiftLeft_eq]; nlinarith
    rw [eo1, UScalar.val_or, ei4, ei2, UScalar.val_and, ei1, t3, h3, orRev]
    congr 1
    exact Nat.mod_eq_of_lt l2
  · rintro it it' out e h3
    unfold ring.reversed_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨out, rfl, by rw [h3, ← orRev_eq _ hi]; rfl⟩

/-- The words hold the roots in the order of the transform. -/
def IsZetas (z : Array U16 128#usize) : Prop := ∀ k < 128, fv z.val[k]! = zeta k

@[step] theorem zetas_spec : ring.zetas ⦃ z => IsZetas z ⦄ := by
  unfold ring.zetas
  have one : (Array.repeat 128#usize 1#u16).val[0]! = 1#u16 := by rw [Array.repeat_val]; rfl
  have l0 : ring.zetas_loop0 { start := 1#usize, «end» := 128#usize } (Array.repeat 128#usize 1#u16)
      ⦃ p => ∀ k < 128, fv p.val[k]! = 17 ^ k ⦄ := by
    unfold ring.zetas_loop0
    refine spec_mono (fill_loop _ (fun j v => fv v = 17 ^ j) _ _ _ (by decide) (by decide) ?_ ?_) ?_
    · rintro i it it' x h1 h2 e hw hr
      have h1' : 1 ≤ i.val := h1
      have h2' : i.val < 128 := h2
      unfold ring.zetas_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, _, e3⟩
      step as ⟨a, ea⟩
      refine ⟨i3, ?_, by rw [ea]⟩
      have p : fv x.val[i.val - 1]! = 17 ^ (i.val - 1) := by
        by_cases c : i.val = 1
        · rw [hr _ (Or.inl (by show i.val - 1 < 1; omega)), c, one]; rfl
        · exact hw _ (by show 1 ≤ i.val - 1; omega) (by omega)
      rw [e3, e2, ← getElem!_pos, e1, p, show fv 17#u16 = 17 from rfl, ← pow_succ, Nat.sub_add_cancel h1']
    · rintro it it' x e
      unfold ring.zetas_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    · rintro p ⟨h1, h2⟩ k hk
      by_cases c : k = 0
      · rw [h2 _ (Or.inl (by show k < 1; omega)), c, one]; rfl
      · exact h1 k (by show 1 ≤ k; omega) hk
  apply spec_bind l0
  intro p hp
  unfold ring.zetas_loop1
  refine spec_mono (fill_loop _ (fun j v => fv v = zeta j) _ _ _ (by decide) (by decide) ?_ ?_) ?_
  · rintro i it it' x - h2 e - -
    have h2' : i.val < 128 := h2
    have := brv_lt _ h2'
    unfold ring.zetas_loop1.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨a, ea⟩
    refine ⟨i2, ?_, by rw [ea]⟩
    rw [e2, ← getElem!_pos, e1, hp _ this, zeta]
  · rintro it it' x e
    unfold ring.zetas_loop1.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rintro z ⟨h1, -⟩ k hk
    exact h1 k (Nat.zero_le _) hk

/-! ## One layer -/

theorem at_set (s : Slice U16) (i : Usize) (v : U16) (y : ℕ) (hi : i.val < s.length) :
    (s.set i v).val[y]! = if y = i.val then v else s.val[y]! := by
  have hl : i.val < s.val.length := hi
  by_cases c : y = i.val
  · subst c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), c]

/-- The turn at which a layer writes place y. -/
def turn (len y : ℕ) : ℕ := len * (y / (2 * len)) + y % len

theorem turn_facts {h : ℕ} (hh : h ∈ halves) {j : ℕ} (hj : j < 128) {a : ℕ}
    (ha : a = 2 * (2 * h) * (j / (2 * h)) + j % (2 * h)) :
    a + 2 * h < 256 ∧ 128 / (2 * h) + j / (2 * h) < 128 ∧ j / (2 * h) < 256 / (2 * h) - 1 ∧ 256 / (2 * h) ≤ 128 ∧
    1 ≤ h ∧ a % (2 * (2 * h)) < 2 * h ∧ ¬ (a + 2 * h) % (2 * (2 * h)) < 2 * h ∧ a / (2 * (2 * h)) = j / (2 * h) ∧
    (a + 2 * h) / (2 * (2 * h)) = j / (2 * h) ∧ ∀ y < 256, turn (2 * h) y = j ↔ y = a ∨ y = a + 2 * h := by
  unfold turn
  rcases mem_halves hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun y hy => by omega⟩
theorem turn_lt {h : ℕ} (hh : h ∈ halves) {y : ℕ} (hy : y < 256) : turn (2 * h) y < 128 := by
  unfold turn
  rcases mem_halves hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- A loop of 128 turns, each of which writes the two places of its butterfly with the values g. -/
theorem layer_loop {h : ℕ} (hh : h ∈ halves) (f : Slice U16) (hf : f.length = 256) (g : ℕ → F)
    (body : Span × Slice U16 → Result (ControlFlow (Span × Slice U16) (Slice U16)))
    (hs : ∀ (j : Usize) it it' (x : Slice U16) (a : ℕ), j.val < 128 → nextOf it = ok (some j, it') → x.length = 256 →
      a = 2 * (2 * h) * (j.val / (2 * h)) + j.val % (2 * h) → x.val[a]! = f.val[a]! →
      x.val[a + 2 * h]! = f.val[a + 2 * h]! → body (it, x) ⦃ r => ∃ x' : Slice U16, r = cont (it', x') ∧
        x'.length = 256 ∧ x'.val[a]!.val < 3329 ∧ fv x'.val[a]! = g a ∧ x'.val[a + 2 * h]!.val < 3329 ∧
        fv x'.val[a + 2 * h]! = g (a + 2 * h) ∧ ∀ y, y ≠ a → y ≠ a + 2 * h → x'.val[y]! = x.val[y]! ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, 128#usize⟩, f) ⦃ r => r.length = 256 ∧ ∀ y < 256, r.val[y]!.val < 3329 ∧ fv r.val[y]! = g y ⦄ := by
  refine index_loop body (fun k x => x.length = 256 ∧ ∀ y < 256,
    (turn (2 * h) y < k → x.val[y]!.val < 3329 ∧ fv x.val[y]! = g y) ∧ (k ≤ turn (2 * h) y → x.val[y]! = f.val[y]!))
    _ _ _ f (by decide) ⟨hf, fun y _ => ⟨fun c => absurd c (Nat.not_lt_zero _), fun _ => rfl⟩⟩ ?_ ?_
  · rintro j it it' x hj e ⟨h0, h1⟩
    have hj' : j.val < 128 := hj
    obtain ⟨t0, -, -, -, -, -, -, -, -, t⟩ := turn_facts hh hj' rfl
    set a := 2 * (2 * h) * (j.val / (2 * h)) + j.val % (2 * h) with ha
    have u0 := (t a (by omega)).2 (Or.inl rfl)
    have u1 := (t _ t0).2 (Or.inr rfl)
    refine spec_mono (hs j it it' x a hj' e h0 ha ((h1 a (by omega)).2 u0.ge) ((h1 _ t0).2 u1.ge)) ?_
    rintro _ ⟨x', rfl, l, p0, p1, q0, q1, o⟩
    refine ⟨x', rfl, l, fun y hy => ?_⟩
    by_cases c : turn (2 * h) y = j.val
    · refine ⟨fun _ => ?_, fun c' => by omega⟩
      rcases (t y hy).1 c with rfl | rfl
      exacts [⟨p0, p1⟩, ⟨q0, q1⟩]
    · rw [o y (fun c' => c ((t y hy).2 (Or.inl c'))) (fun c' => c ((t y hy).2 (Or.inr c')))]
      exact ⟨fun c' => (h1 y hy).1 (by omega), fun c' => (h1 y hy).2 (by omega)⟩
  · rintro it it' x e ⟨h0, h1⟩
    exact spec_mono (hd it it' x e) fun _ hr => ⟨x, hr, h0, fun y hy => (h1 y hy).1 (turn_lt hh hy)⟩

theorem forward_spec (f : Slice U16) (z : Array U16 128#usize) (len : Usize) {h : ℕ} (hh : h ∈ halves)
    (hl : len.val = 2 * h) (hf : f.length = 256) (hz : IsZetas z) : ring.forward f z len ⦃ r => r.length = 256 ∧
      ∀ y < 256, r.val[y]!.val < 3329 ∧ fv r.val[y]! = fwd (2 * h) (blk f.val 0) y ⦄ := by
  unfold ring.forward ring.forward_loop
  refine layer_loop hh f hf _ _ ?_ ?_
  · intro j it it' x a hj e hx ha r0 r1
    obtain ⟨t0, t1, -, -, t4, t5, t6, t7, t8, -⟩ := turn_facts hh hj ha
    have big := usize_big
    unfold ring.forward_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨b, eb⟩
    step as ⟨i, ei⟩
    have hb : i.val * b.val + j.val % (2 * h) = a := by rw [ei, eb, hl, ha]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [hl] at e2 eb
    step as ⟨p, ep⟩
    have hp : p.val = a := by omega
    step as ⟨i3, e3⟩
    rw [hl] at e3
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨t, tl, et⟩
    step as ⟨low, elow⟩
    step as ⟨i8, l8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨f1, ef1⟩
    step as ⟨i10, l10, e10⟩
    have lf1 : f1.length = 256 := by rw [ef1]; simpa using hx
    step as ⟨s, es⟩
    have v5 : fv i5 = zeta (128 / (2 * h) + j.val / (2 * h)) := by
      rw [e5, ← getElem!_pos, e4, e3, eb]; exact hz _ t1
    have v7 : i7 = f.val[a + 2 * h]! := by rw [e7, ← getElem!_pos, e6, hp, hl, r1]
    have vl : low = f.val[a]! := by rw [elow, ← getElem!_pos, hp, r0]
    have get (y : ℕ) : s.val[y]! = if y = a then i10 else if y = a + 2 * h then i8 else x.val[y]! := by
      rw [es, at_set _ _ _ _ (by omega), ef1, at_set _ _ _ _ (by omega), hp, e9, hp, hl]
    refine ⟨s, rfl, by rw [es]; simpa using lf1, ?_, ?_, ?_, ?_, fun y c0 c1 => by rw [get, if_neg c0, if_neg c1]⟩
    · rw [get, if_pos rfl]; exact l10
    · rw [get, if_pos rfl, e10, et, v5, v7, vl, fwd, if_pos t5, t7]; simp [blk]
    · rw [get, if_neg (by omega), if_pos rfl]; exact l8
    · rw [get, if_neg (by omega), if_pos rfl, e8, et, v5, v7, vl, fwd, if_neg t6, t8, Nat.add_sub_cancel]; simp [blk]
  · intro it it' x e
    unfold ring.forward_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

theorem backward_spec (f : Slice U16) (z : Array U16 128#usize) (len : Usize) {h : ℕ} (hh : h ∈ halves)
    (hl : len.val = 2 * h) (hf : f.length = 256) (hr : Reduced f.val) (hz : IsZetas z) :
    ring.backward f z len ⦃ r => r.length = 256 ∧
      ∀ y < 256, r.val[y]!.val < 3329 ∧ fv r.val[y]! = bwd (2 * h) (blk f.val 0) y ⦄ := by
  unfold ring.backward ring.backward_loop
  refine layer_loop hh f hf _ _ ?_ ?_
  · intro j it it' x a hj e hx ha r0 r1
    obtain ⟨t0, -, t2, t3, t4, t5, t6, t7, t8, -⟩ := turn_facts hh hj ha
    have big := usize_big
    unfold ring.backward_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨b, eb⟩
    step as ⟨i, ei⟩
    have hb : i.val * b.val + j.val % (2 * h) = a := by rw [ei, eb, hl, ha]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [hl] at e2 eb
    step as ⟨p, ep⟩
    have hp : p.val = a := by omega
    step as ⟨low, elow⟩
    step as ⟨i3, e3⟩
    step as ⟨high, ehigh⟩
    have vl : low = f.val[a]! := by rw [elow, ← getElem!_pos, hp, r0]
    have vh : high = f.val[a + 2 * h]! := by rw [ehigh, ← getElem!_pos, e3, hp, hl, r1]
    have ll : low.val < 3329 := vl ▸ Reduced.at hr a
    step as ⟨i4, l4, e4⟩
    step as ⟨f1, ef1⟩
    have lf1 : f1.length = 256 := by rw [ef1]; simpa using hx
    step as ⟨i5, e5⟩
    rw [hl] at e5
    have : 1 ≤ i5.val := by omega
    step as ⟨i6, e6, _⟩
    have : b.val ≤ i6.val := by omega
    step as ⟨i7, e7, _⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, l9, e9⟩
    step as ⟨i10, l10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨s, es⟩
    have v8 : fv i8 = zeta (256 / (2 * h) - 1 - j.val / (2 * h)) := by
      rw [e8, ← getElem!_pos, show i7.val = 256 / (2 * h) - 1 - j.val / (2 * h) by omega]; exact hz _ (by omega)
    have get (y : ℕ) : s.val[y]! = if y = a + 2 * h then i10 else if y = a then i4 else x.val[y]! := by
      rw [es, at_set _ _ _ _ (by omega), ef1, at_set _ _ _ _ (by omega), hp, e11, hp, hl]
    refine ⟨s, rfl, by rw [es]; simpa using lf1, ?_, ?_, ?_, ?_, fun y c0 c1 => by rw [get, if_neg c1, if_neg c0]⟩
    · rw [get, if_neg (by omega), if_pos rfl]; exact l4
    · rw [get, if_neg (by omega), if_pos rfl, e4, vh, vl, bwd, if_pos t5]; simp [blk]
    · rw [get, if_pos rfl]; exact l10
    · rw [get, if_pos rfl, e10, e9, v8, vh, vl, bwd, if_neg t6, t8, Nat.add_sub_cancel]; simp [blk]
  · intro it it' x e
    unfold ring.backward_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

/-! ## Seven layers on each block -/

/-- A loop that runs seven turns on each block of 256 places. Q b t w says that block b holds the values w after t turns,
and R is a property of all words that each turn keeps. -/
theorem blocks_loop (v : Slice U16) (n : Usize) (nb : ℕ) (hn : n.val = 7 * nb) (hv : v.length = 256 * nb)
    (Q : ℕ → ℕ → (ℕ → F) → Prop) (R : Prop)
    (hQ : ∀ b t w w', (∀ y < 256, w y = w' y) → Q b t w → Q b t w') (h0 : ∀ b < nb, Q b 0 (blk v.val b))
    (hR : R → Reduced v.val)
    (body : Span × Slice U16 → Result (ControlFlow (Span × Slice U16) (Slice U16)))
    (hs : ∀ (k : Usize) it it' (x : Slice U16), k.val < 7 * nb → nextOf it = ok (some k, it') → x.length = v.length →
      (R → Reduced x.val) → Q (k.val / 7) (k.val % 7) (blk x.val (k.val / 7)) → body (it, x) ⦃ r => ∃ s : Slice U16,
        r = cont (it', x.setSlice! (256 * (k.val / 7)) s.val) ∧ s.length = 256 ∧ Reduced s.val ∧
        Q (k.val / 7) (k.val % 7 + 1) (blk s.val 0) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => r.length = v.length ∧ (R → Reduced r.val) ∧ ∀ b < nb, Q b 7 (blk r.val b) ⦄ := by
  refine index_loop body (fun k x => x.length = v.length ∧ (R → Reduced x.val) ∧
    ∀ b < nb, Q b (min 7 (k - 7 * b)) (blk x.val b)) _ _ _ v (by simp) ⟨rfl, hR, fun b hb => by simpa using h0 b hb⟩ ?_ ?_
  · rintro k it it' x hk e ⟨l, r, q⟩
    have hk' : k.val < 7 * nb := hn ▸ hk
    have q0 := q (k.val / 7) (by omega)
    rw [show min 7 (k.val - 7 * (k.val / 7)) = k.val % 7 by omega] at q0
    refine spec_mono (hs k it it' x hk' e l r q0) ?_
    rintro _ ⟨s, rfl, sl, sr, sq⟩
    have xl : x.val.length = 256 * nb := by have : x.val.length = v.length := l; omega
    have sl' : s.val.length = 256 := sl
    have val : (x.setSlice! (256 * (k.val / 7)) s.val).val = x.val.setSlice! (256 * (k.val / 7)) s.val := by
      simp [Slice.setSlice!]
    have mid (y : ℕ) (h1 : 256 * (k.val / 7) ≤ y) (h2 : y < 256 * (k.val / 7) + 256) :
        (x.setSlice! (256 * (k.val / 7)) s.val).val[y]! = s.val[y - 256 * (k.val / 7)]! := by
      rw [val]; exact List.getElem!_setSlice!_middle _ _ _ _ ⟨h1, by omega, by omega⟩
    have out (y : ℕ) (h1 : y < 256 * (k.val / 7) ∨ 256 * (k.val / 7) + 256 ≤ y) :
        (x.setSlice! (256 * (k.val / 7)) s.val).val[y]! = x.val[y]! := by
      rw [val]; exact List.getElem!_setSlice!_same _ _ _ _ (by omega)
    refine ⟨_, rfl, ?_, fun hr => reduced_of _ fun y _ => ?_, fun b hb => ?_⟩
    · show (x.setSlice! _ s.val).val.length = _
      rw [val, List.length_setSlice!]; exact l
    · by_cases c : 256 * (k.val / 7) ≤ y ∧ y < 256 * (k.val / 7) + 256
      · rw [mid y c.1 c.2]; exact Reduced.at sr _
      · rw [out y (by omega)]; exact Reduced.at (r hr) _
    · by_cases c : b = k.val / 7
      · subst c
        rw [show min 7 (k.val + 1 - 7 * (k.val / 7)) = k.val % 7 + 1 by omega]
        refine hQ _ _ _ _ (fun y hy => ?_) sq
        rw [blk, blk, mid _ (by omega) (by omega)]; congr 2; omega
      · rw [show min 7 (k.val + 1 - 7 * b) = min 7 (k.val - 7 * b) by omega]
        refine hQ _ _ _ _ (fun y hy => ?_) (q b hb)
        rw [blk, blk, out _ (by omega)]
  · rintro it it' x e ⟨l, r, q⟩
    refine spec_mono (hd it it' x e) fun _ hr => ⟨x, hr, l, r, fun b hb => ?_⟩
    have := q b hb
    rwa [show min 7 (n.val - 7 * b) = 7 by omega] at this

theorem blk_slice (l : List U16) (b y : ℕ) (hl : 256 * (b + 1) ≤ l.length) (hy : y < 256) :
    blk (List.slice (256 * b) (256 * (b + 1)) l) 0 y = blk l b y := by
  rw [blk, blk, List.getElem!_slice _ _ _ _ ⟨hl, by omega⟩]; congr 2; omega
theorem reduced_slice {l : List U16} (h : Reduced l) (i j : ℕ) : Reduced (List.slice i j l) :=
  fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
theorem fwd_congr {h : ℕ} (hh : h ∈ halves) {w w' : ℕ → F} (e : ∀ x < 256, w x = w' x) {y : ℕ} (hy : y < 256) :
    fwd (2 * h) w y = fwd (2 * h) w' y := by
  unfold fwd
  split_ifs with c
  · rw [e y hy, e (y + 2 * h) (by rcases mem_halves hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
  · rw [e y hy, e (y - 2 * h) (by omega)]
theorem bwd_congr {h : ℕ} (hh : h ∈ halves) {w w' : ℕ → F} (e : ∀ x < 256, w x = w' x) {y : ℕ} (hy : y < 256) :
    bwd (2 * h) w y = bwd (2 * h) w' y := by
  unfold bwd
  split_ifs with c
  · rw [e y hy, e (y + 2 * h) (by rcases mem_halves hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
  · rw [e y hy, e (y - 2 * h) (by omega)]
theorem down_facts : ∀ t < 7, 128 >>> (t + 1) ∈ halves ∧ 128 >>> t = 2 * 128 >>> (t + 1) := by decide
theorem up_facts : ∀ t < 7, 2 ^ t ∈ halves ∧ 2 <<< t = 2 * 2 ^ t ∧ 2 <<< t ≤ 128 := by decide
theorem size_of_down {t : ℕ} (h : t ≤ 7) : 128 >>> t ∈ halves ∨ 128 >>> t = 128 := by revert t; decide
theorem size_of_up {t : ℕ} (h : t ≤ 7) : 2 ^ t ∈ halves ∨ 2 ^ t = 128 := by revert t; decide

@[step] theorem ntt_spec (v : Slice U16) (hv : v.length % 256 = 0) :
    ring.ntt v ⦃ r => r.length = v.length ∧ (Reduced v.val → Reduced r.val) ∧
      ∀ b < v.length / 256, block (fvs r.val) b = nttOne (block (fvs v.val) b) ⦄ := by
  unfold ring.ntt
  step as ⟨z, hz⟩
  step as ⟨i1, e1⟩
  have e1' : i1.val = v.length / 256 := by simpa using e1
  have vl : v.length ≤ Usize.max := by scalar_tac
  step as ⟨i2, e2⟩
  unfold ring.ntt_loop
  refine spec_mono (blocks_loop v i2 (v.length / 256) (by omega) (by omega)
    (fun b t w => t ≤ 7 → ∀ m < 256, ev (128 >>> t) w m = ev 128 (blk v.val b) m) (Reduced v.val)
    (fun b t w w' e q ht m hm => by rw [← q ht m hm, ev_congr (size_of_down ht) e hm]) (fun _ _ _ _ _ => rfl) id _ ?_ ?_) ?_
  · intro k it it' x hk e xl _ q
    have hb := System.Platform.numBits_eq
    obtain ⟨d0, d1⟩ := down_facts (k.val % 7) (by omega)
    unfold ring.ntt_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, ei⟩
    step as ⟨j1, f1⟩
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step as ⟨s, back, s0, s1, s2⟩
    step as ⟨j4, f4⟩
    have : j4.val < System.Platform.numBits := by omega
    step as ⟨j5, f5, _⟩
    have c5 : j5.val = 2 * 128 >>> (k.val % 7 + 1) := by rw [f5, f4, ← d1]
    apply spec_bind (forward_spec s z j5 d0 c5 (by omega) hz)
    rintro s' ⟨l', p'⟩
    simp only [spec_ok]
    refine ⟨s', by rw [s2, f1, ei], l', reduced_of _ fun y hy => (p' y (by have : s'.val.length = 256 := l'; omega)).1,
      fun _ m hm => ?_⟩
    have sv : ∀ y < 256, blk s.val 0 y = blk x.val (k.val / 7) y := fun y hy => by
      rw [s0, f1, f3, f2, ei]; exact blk_slice _ _ _ (by have : x.val.length = v.length := xl; omega) hy
    rw [← q (by omega) m hm, d1, ← ev_fwd d0 _ hm]
    refine ev_congr (Or.inl d0) (fun y hy => ?_) hm
    rw [← fwd_congr d0 sv hy, ← (p' y hy).2, blk]; congr 2; omega
  · intro it it' x e
    unfold ring.ntt_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rintro r ⟨l, rr, q⟩
    refine ⟨l, rr, fun b hb => funext fun m => ?_⟩
    rw [block_fvs, nttOne_block, ← q b hb le_rfl m m.isLt]
    exact (ev_one _ _).symm

@[step] theorem inverse_ntt_spec (v : Slice U16) (hv : v.length % 256 = 0) (hr : Reduced v.val) :
    ring.inverse_ntt v ⦃ r => r.length = v.length ∧ Reduced r.val ∧
      ∀ b < v.length / 256, nttOne (block (fvs r.val) b) = block (fvs v.val) b ⦄ := by
  unfold ring.inverse_ntt
  step as ⟨z, hz⟩
  step as ⟨i1, e1⟩
  have e1' : i1.val = v.length / 256 := by simpa using e1
  have vl : v.length ≤ Usize.max := by scalar_tac
  step as ⟨i2, e2⟩
  unfold ring.inverse_ntt_loop0
  apply spec_bind (blocks_loop v i2 (v.length / 256) (by omega) (by omega)
    (fun b t w => t ≤ 7 → ∀ m < 256, ev (2 ^ t) w m = 2 ^ t * blk v.val b m) True
    (fun b t w w' e q ht m hm => by rw [← q ht m hm, ev_congr (size_of_up ht) e hm])
    (fun _ _ _ _ _ => by simp [ev_one]) (fun _ => hr) _ ?_ ?_)
  · rintro u ⟨ul, -, q⟩
    unfold ring.inverse_ntt_loop1
    refine spec_mono (slice_fill _ (fun j w => w.val < 3329 ∧ fv w = fv u.val[j]! * 3303) u ?_ ?_) ?_
    · rintro i it it' x hi e hx0 hx1
      unfold ring.inverse_ntt_loop1.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨a, ea⟩
      step as ⟨c, lc, ec⟩
      step as ⟨s, es⟩
      refine ⟨c, lc, ?_, by rw [es]⟩
      rw [ec, ea, ← getElem!_pos, hx1]; rfl
    · rintro it it' x e
      unfold ring.inverse_ntt_loop1.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    · rintro r ⟨l, p⟩
      refine ⟨l.trans ul, reduced_of _ fun j hj => (p j (l ▸ hj)).1, fun b hb => funext fun m => ?_⟩
      have inv : (3303 : F) * 2 ^ 7 = 1 := by decide +kernel
      rw [nttOne_block, block_fvs, ev_congr (Or.inr rfl) (w' := fun y => 3303 * blk u.val b y)
        (fun y hy => by rw [blk, (p _ (by omega)).2, mul_comm]; rfl) m.isLt, ev_smul]
      have := q b hb le_rfl m m.isLt
      rw [show (2 : ℕ) ^ 7 = 128 from rfl] at this
      rw [this, ← mul_assoc, inv, one_mul]
  · intro k it it' x hk e xl xr q
    have hb := System.Platform.numBits_eq
    obtain ⟨d0, d1, d2⟩ := up_facts (k.val % 7) (by omega)
    unfold ring.inverse_ntt_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, ei⟩
    step as ⟨j1, f1⟩
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step as ⟨s, back, s0, s1, s2⟩
    step as ⟨j4, f4⟩
    have : j4.val < System.Platform.numBits := by omega
    step as ⟨j5, f5, _⟩
    have c5 : j5.val = 2 * 2 ^ (k.val % 7) := by
      have := size_big
      rw [f5, f4, ← d1]; exact Nat.mod_eq_of_lt (by show 2 <<< (k.val % 7) < _; omega)
    apply spec_bind (backward_spec s z j5 d0 c5 (by omega) (s0 ▸ reduced_slice (xr trivial) _ _) hz)
    rintro s' ⟨l', p'⟩
    simp only [spec_ok]
    refine ⟨s', by rw [s2, f1, ei], l', reduced_of _ fun y hy => (p' y (by have : s'.val.length = 256 := l'; omega)).1,
      fun _ m hm => ?_⟩
    have sv : ∀ y < 256, blk s.val 0 y = blk x.val (k.val / 7) y := fun y hy => by
      rw [s0, f1, f3, f2, ei]; exact blk_slice _ _ _ (by have : x.val.length = v.length := xl; omega) hy
    have h2 : 2 * 2 ^ (k.val % 7) ∈ halves ∨ 2 * 2 ^ (k.val % 7) = 128 := by
      rw [← pow_succ']; exact size_of_up (by omega)
    rw [pow_succ' 2 (k.val % 7), pow_succ' (2 : F), mul_assoc, ← q (by omega) m hm, ← ev_bwd d0 _ hm]
    refine ev_congr h2 (fun y hy => ?_) hm
    rw [← bwd_congr d0 sv hy, ← (p' y hy).2, blk]; congr 2; omega
  · intro it it' x e
    unfold ring.inverse_ntt_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

/-! ## The product in NTT form -/

/-- MultiplyNTTs on values indexed by numbers. -/
def mulAt (a b : ℕ → F) (m : ℕ) : F :=
  if m % 2 = 0 then a (2 * (m / 2)) * b (2 * (m / 2)) + a (2 * (m / 2) + 1) * b (2 * (m / 2) + 1) * gam (m / 2)
  else a (2 * (m / 2)) * b (2 * (m / 2) + 1) + a (2 * (m / 2) + 1) * b (2 * (m / 2))

theorem baseMul_eq (a b : ℕ → F) (m : Fin 256) : baseMul (fun y => a y) (fun y => b y) m = mulAt a b m := by
  rewrite [baseMul]; rfl
theorem mulAt_congr {a a' b b' : ℕ → F} (ha : ∀ y < 256, a y = a' y) (hb : ∀ y < 256, b y = b' y) {m : ℕ} (hm : m < 256) :
    mulAt a b m = mulAt a' b' m := by
  unfold mulAt
  rw [ha _ (by omega), ha (2 * (m / 2) + 1) (by omega), hb _ (by omega), hb (2 * (m / 2) + 1) (by omega)]

theorem add_product_spec (s a b : Slice U16) (z : Array U16 128#usize) (hs : s.length = 256) (ha : 256 ≤ a.length)
    (hb : 256 ≤ b.length) (hz : IsZetas z) : ring.add_product s a b z ⦃ r => r.length = 256 ∧
      ∀ y < 256, r.val[y]!.val < 3329 ∧ fv r.val[y]! = blk s.val 0 y + mulAt (blk a.val 0) (blk b.val 0) y ⦄ := by
  unfold ring.add_product ring.add_product_loop
  refine index_loop _ (fun k (x : Slice U16) => x.length = 256 ∧ ∀ y < 256, (y < 2 * k → x.val[y]!.val < 3329 ∧
    fv x.val[y]! = blk s.val 0 y + mulAt (blk a.val 0) (blk b.val 0) y) ∧ (2 * k ≤ y → x.val[y]! = s.val[y]!))
    _ _ _ s (by decide) ⟨hs, fun y _ => ⟨fun c => absurd c (Nat.not_lt_zero _), fun _ => rfl⟩⟩ ?_ ?_
  · rintro i it it' x hi e ⟨l, p⟩
    have hi' : i.val < 128 := hi
    have big := usize_big
    unfold ring.add_product_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨z1, ez1⟩
    step as ⟨z2, ez2⟩
    step as ⟨zz, _, ezz⟩
    step as ⟨g, _, eg⟩
    step as ⟨i4, e4⟩
    step as ⟨a0, ea0⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨a1, ea1⟩
    step as ⟨i7, e7⟩
    step as ⟨b0, eb0⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨b1, eb1⟩
    step as ⟨m0, _, em0⟩
    step as ⟨m1, _, em1⟩
    step as ⟨m2, _, em2⟩
    step as ⟨even, _, eev⟩
    step as ⟨m3, _, em3⟩
    step as ⟨m4, _, em4⟩
    step as ⟨odd, _, eod⟩
    step as ⟨i15, e15⟩
    step as ⟨o0, eo0⟩
    step as ⟨i16, e16⟩
    step as ⟨i17, e17⟩
    step as ⟨o1, eo1⟩
    step as ⟨n0, l0, en0⟩
    step as ⟨i19, e19⟩
    step as ⟨x1, ex1⟩
    have lx1 : x1.length = 256 := by rw [ex1]; simpa using l
    step as ⟨n1, l1, en1⟩
    step as ⟨i21, e21⟩
    step as ⟨i22, e22⟩
    step as ⟨x2, ex2⟩
    have vg : fv g = gam i.val := by
      rw [eg, ezz, ez1, ez2, ← getElem!_pos, hz _ hi', show fv 17#u16 = 17 from rfl, zeta, gam]; ring
    have va0 : fv a0 = blk a.val 0 (2 * i.val) := by rw [ea0, ← getElem!_pos, e4]; simp [blk]
    have va1 : fv a1 = blk a.val 0 (2 * i.val + 1) := by rw [ea1, ← getElem!_pos, e6, e5]; simp [blk]
    have vb0 : fv b0 = blk b.val 0 (2 * i.val) := by rw [eb0, ← getElem!_pos, e7]; simp [blk]
    have vb1 : fv b1 = blk b.val 0 (2 * i.val + 1) := by rw [eb1, ← getElem!_pos, e9, e8]; simp [blk]
    have vo0 : fv o0 = blk s.val 0 (2 * i.val) := by
      rw [eo0, ← getElem!_pos, e15, (p _ (by omega)).2 le_rfl]; simp [blk]
    have vo1 : fv o1 = blk s.val 0 (2 * i.val + 1) := by
      rw [eo1, ← getElem!_pos, e17, e16, (p _ (by omega)).2 (by omega)]; simp [blk]
    have get (y : ℕ) : x2.val[y]! = if y = 2 * i.val + 1 then n1 else if y = 2 * i.val then n0 else x.val[y]! := by
      rw [ex2, at_set _ _ _ _ (by omega), ex1, at_set _ _ _ _ (by omega), e22, e21, e19]
    refine ⟨x2, rfl, by rw [ex2]; simpa using lx1, fun y hy => ?_⟩
    rw [get]
    by_cases c1 : y = 2 * i.val + 1
    · rw [if_pos c1, c1]
      refine ⟨fun _ => ⟨l1, ?_⟩, fun c => by omega⟩
      rw [en1, eod, em3, em4, vo1, va0, va1, vb0, vb1, mulAt, if_neg (by omega), show (2 * i.val + 1) / 2 = i.val by omega]
    by_cases c0 : y = 2 * i.val
    · rw [if_neg c1, if_pos c0, c0]
      refine ⟨fun _ => ⟨l0, ?_⟩, fun c => by omega⟩
      rw [en0, eev, em0, em2, em1, vo0, va0, va1, vb0, vb1, vg, mulAt, if_pos (by omega), show 2 * i.val / 2 = i.val by omega]
    · rw [if_neg c1, if_neg c0]
      exact ⟨fun c => (p y hy).1 (by omega), fun c => (p y hy).2 (by omega)⟩
  · rintro it it' x e ⟨l, p⟩
    unfold ring.add_product_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨x, rfl, l, fun y hy => (p y hy).1 (by show y < 2 * 128; omega)⟩

/-- The usize with the value of i. -/
def sz (i : Fin 4) : Usize := Usize.ofNatCore i.val (by have := i.isLt; have := usize_big; scalar_tac)
theorem sz_val (i : Fin 4) : (sz i).val = i.val := by simp [sz]

theorem matrix_times_spec [varve_keys.Ext] (rho : Slice U8) (v : Slice U16) (hv : 1024 ≤ v.length)
    (hm : ∀ i j : Usize, i.val < 4 → j.val < 4 → hash.matrix_entry rho i j ⦃ e => e.length = 256 ∧ Reduced e.val ⦄) :
    ring.matrix_times rho v ⦃ r => r.length = 1024 ∧ Reduced r.val ∧
      ∃ A : Fin 4 → Fin 4 → Fin 256 → F,
        (∀ i j : Fin 4, ∀ i' j' : Usize, i'.val = i.val → j'.val = j.val →
          hash.matrix_entry rho i' j' ⦃ e => ∀ m : Fin 256, fv e.val[m]! = A i j m ⦄) ∧
        ∀ i : Fin 4, block (fvs r.val) i = ∑ j : Fin 4, baseMul (A i j) (block (fvs v.val) j) ⦄ := by
  have ex (i j : Fin 4) : ∃ e, hash.matrix_entry rho (sz i) (sz j) = ok e ∧ e.length = 256 :=
    let ⟨e, h, h'⟩ := spec_imp_exists (hm (sz i) (sz j) (by rw [sz_val]; exact i.isLt) (by rw [sz_val]; exact j.isLt))
    ⟨e, h, h'.1⟩
  choose E hE hl using ex
  have at' (i j : Fin 4) (i' j' : Usize) (hi : i'.val = i.val) (hj : j'.val = j.val) :
      hash.matrix_entry rho i' j' = ok (E i j) := by
    rw [show i' = sz i from UScalar.eq_of_val_eq (by rw [hi, sz_val]),
      show j' = sz j from UScalar.eq_of_val_eq (by rw [hj, sz_val]), hE]
  let T (i j : Fin 4) (y : ℕ) : F := mulAt (blk (E i j).val 0) (blk v.val j) y
  unfold ring.matrix_times
  step as ⟨z, hz⟩
  step as ⟨o, eo, lo⟩
  have lo' : o.length = 1024 := by rw [lo]; simp [ring.VECTOR]
  have zero (y : ℕ) : o.val[y]! = 0#u16 := by
    by_cases c : y < o.val.length
    · rw [getElem!_pos o.val y c]; simp [eo]
    · rw [getElem!_neg o.val y c]; rfl
  unfold ring.matrix_times_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec U16) => x.length = 1024 ∧ Reduced x.val ∧ ∀ i : Fin 4, ∀ y < 256,
    blk x.val i y = ∑ j : Fin 4, if 4 * i.val + j.val < k then T i j y else 0) _ _ _ o (by decide)
    ⟨lo', reduced_of _ fun y _ => by rw [zero]; decide, fun i y _ => by simp [blk, zero, fv]⟩ ?_ ?_
  · rintro k it it' x hk e ⟨l, r, q⟩
    have hk' : k.val < 16 := hk
    have big := usize_big
    unfold ring.matrix_times_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, ei⟩
    step as ⟨j, ej⟩
    let I : Fin 4 := ⟨k.val / 4, by omega⟩
    let J : Fin 4 := ⟨k.val % 4, by omega⟩
    rw [at' I J i j ei ej]
    simp only [bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    unfold alloc.vec.Vec.index_mut
    obtain ⟨⟨s, back⟩, es, s0, s1, s2⟩ := spec_imp_exists
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec (α := U16) { start := i1, «end» := i3 } x.slice
        (by scalar_tac) (by have : x.slice.length = 1024 := l; show i3.val ≤ _; omega))
    simp only [es, bind_tc_ok, pure, Std.uncurry_apply_pair] at s0 s1 s2 ⊢
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨u, u0, u1⟩
    have ed : (alloc.vec.Vec.deref (E I J)).val = (E I J).val := by simp [alloc.vec.Vec.deref]
    apply spec_bind (add_product_spec s _ u z (by omega) (by show 256 ≤ (alloc.vec.Vec.deref (E I J)).val.length
                                                             rw [ed]; exact (hl I J).ge) (by omega) hz)
    rintro s' ⟨l', p'⟩
    simp only [spec_ok]
    have xl : x.val.length = 1024 := l
    have sl : s'.val.length = 256 := l'
    have val : (⟨back s'⟩ : alloc.vec.Vec U16).val = x.val.setSlice! (256 * (k.val / 4)) s'.val := by
      rw [s2, e1, ei]; simp [Slice.setSlice!, alloc.vec.Vec.val]
    refine ⟨_, rfl, ?_, reduced_of _ fun y _ => ?_, fun i0 y hy => ?_⟩
    · show (⟨back s'⟩ : alloc.vec.Vec U16).val.length = _
      rw [val, List.length_setSlice!, xl]
    · rw [val]
      by_cases c : 256 * (k.val / 4) ≤ y ∧ y < 256 * (k.val / 4) + 256
      · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨c.1, by omega, by omega⟩]; exact (p' _ (by omega)).1
      · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]; exact Reduced.at r _
    · have := i0.isLt
      rw [blk, val]
      by_cases c : i0 = I
      · subst c
        rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by show _ ≤ 256 * (k.val / 4) + y; omega,
          by show 256 * (k.val / 4) + y - _ < _; omega, by omega⟩, show 256 * I.val + y - 256 * (k.val / 4) = y by
            show 256 * (k.val / 4) + y - _ = _; omega, (p' y hy).2, ed]
        have sv : blk s.val 0 y = blk x.val I y := by
          rw [s0, e1, e3, e2, ei]; exact blk_slice _ _ _ (by show _ ≤ x.val.length; omega) hy
        have uv : ∀ y < 256, blk u.val 0 y = blk v.val J y := fun y hy => by
          rw [u0, e4, e6, e5, ej]; exact blk_slice _ _ _ (by show _ ≤ v.length; omega) hy
        rw [sv, q I y hy, mulAt_congr (fun _ _ => rfl) uv hy]
        have : T I J y = ∑ j : Fin 4, if j = J then T I j y else 0 := by simp
        rw [show mulAt (blk (E I J).val 0) (blk v.val J) y = T I J y from rfl, this, ← sum_add_distrib]
        refine sum_congr rfl fun j0 _ => ?_
        have hI : I.val = k.val / 4 := rfl
        have hJ : j0 = J ↔ j0.val = k.val % 4 := Fin.ext_iff
        by_cases c0 : j0 = J
        · rw [if_neg (by have := hJ.1 c0; omega), if_pos c0, if_pos (by have := hJ.1 c0; omega), zero_add]
        · rw [if_neg c0, add_zero]
          exact if_congr (by have := mt hJ.2 c0; omega) rfl rfl
      · have c' : i0.val ≠ k.val / 4 := fun h => c (Fin.ext h)
        rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), ← blk, q i0 y hy]
        exact sum_congr rfl fun j0 _ => if_congr (by have := j0.isLt; omega) rfl rfl
  · rintro it it' x e ⟨l, r, q⟩
    unfold ring.matrix_times_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨x, rfl, l, r, fun i j m => blk (E i j).val 0 m, fun i j i' j' hi hj => ?_, fun i => funext fun m => ?_⟩
    · rw [at' i j i' j' hi hj]; simp [blk]
    · rw [block_fvs, q i m m.isLt, Finset.sum_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [if_pos (by have := i.isLt; have := j.isLt; show _ < 16; omega),
        show block (fvs v.val) j = fun y : Fin 256 => blk v.val j y from funext (block_fvs _ _), baseMul_eq]

theorem transforms [varve_keys.Ext] : Transforms := ⟨ntt_spec, inverse_ntt_spec, matrix_times_spec⟩

end Refine.Seed.Proof
