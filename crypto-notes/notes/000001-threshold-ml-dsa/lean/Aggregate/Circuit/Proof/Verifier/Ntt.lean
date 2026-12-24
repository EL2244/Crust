import Aggregate.Circuit.Statement.Ntt
import Standards.Fips204.Lemmas.NTT

namespace Aggregate.Circuit.Ring

open Aggregate.Circuit

theorem bitRev8_form (m : ℕ) : bitRev8 m = bitsToInteger (integerToBits m 8).reverse := by
  have e : ∀ m : Fin 256, Standards.Fips204.BitRev8 m = bitsToInteger (integerToBits m 8).reverse := by decide +kernel
  delta bitRev8
  refine (e _).trans ?_
  simp only [integerToBits_form]
  refine congrArg (fun l => bitsToInteger l.reverse) (List.map_congr_left fun t ht => ?_)
  exact (Nat.testBit_mod_two_pow m 8 t).trans (by simp [List.mem_range.1 ht])

attribute [eqns bitRev8_form] bitRev8

/-! The loops of Algorithms 41 and 42 as folds on functions, changed one entry at a time. -/

/-- The twiddle factor for index `m`. It is 1753 raised to `bitRev8 m`, computed modulo q. -/
def zetas (m : ℕ) : F := (1753 : F) ^ bitRev8 m

/-- The working array that lines 1 to 3 of both NTT algorithms fill. Entry `j` is entry `j` of `w` for `j` below 256, and
zero beyond. -/
def toArr (w : V) : ℕ → F := fun j => if h : j < 256 then w ⟨j, h⟩ else 0

/-- The values that the loop variable `start` takes in the layer for `len`. They are 2 len b for b below 128 divided by
`len`, rounded down. When `len` divides 128, as in every layer of both algorithms, these are all the multiples of 2
len below 256. -/
def starts (len : ℕ) : List ℕ := (List.range (128 / len)).map fun b => 2 * len * b

/-- One butterfly of the forward NTT, lines 12 to 14 of Algorithm 41, at position `j` with twiddle `z`. It sets t = z w(j
+ len), then replaces w(j + len) with w(j) - t and w(j) with w(j) + t. -/
def fwdButterfly (z : F) (len : ℕ) (w : ℕ → F) (j : ℕ) : ℕ → F :=
  let t := z * w (j + len)
  let w := Function.update w (j + len) (w j - t)
  Function.update w j (w j + t)

/-- One block of the forward NTT, lines 9 to 15 of Algorithm 41, for one value of `start`. The state `st` pairs the array
with the counter `m`. The block first increments `m`, then applies `fwdButterfly` with twiddle `zetas m` at each j
from start to start + len - 1, in rising order. -/
def fwdBlock (len : ℕ) (st : (ℕ → F) × ℕ) (start : ℕ) : (ℕ → F) × ℕ :=
  let m := st.2 + 1
  ((List.range' start len).foldl (fwdButterfly (zetas m) len) st.1, m)

/-- One layer of the forward NTT, lines 7 to 17 of Algorithm 41, for one value of `len`. It folds `fwdBlock` over the
values in `starts len`. -/
def fwdLayer (st : (ℕ → F) × ℕ) (len : ℕ) : (ℕ → F) × ℕ := (starts len).foldl (fwdBlock len) st

/-- One butterfly of the inverse NTT, lines 12 to 15 of Algorithm 42, at position `j` with factor `z`. With t = w(j), it
replaces w(j) with t + w(j + len), replaces w(j + len) with t - w(j + len), and then multiplies w(j + len) by `z`. -/
def invButterfly (z : F) (len : ℕ) (w : ℕ → F) (j : ℕ) : ℕ → F :=
  let t := w j
  let w := Function.update w j (t + w (j + len))
  let w := Function.update w (j + len) (t - w (j + len))
  Function.update w (j + len) (z * w (j + len))

/-- One block of the inverse NTT, lines 9 to 16 of Algorithm 42, for one value of `start`. The state `st` pairs the array
with the counter `m`. The block first decrements `m`, then applies `invButterfly` with factor `-zetas m` at each j
from start to start + len - 1, in rising order. -/
def invBlock (len : ℕ) (st : (ℕ → F) × ℕ) (start : ℕ) : (ℕ → F) × ℕ :=
  let m := st.2 - 1
  ((List.range' start len).foldl (invButterfly (-zetas m) len) st.1, m)

/-- One layer of the inverse NTT, lines 7 to 18 of Algorithm 42, for one value of `len`. It folds `invBlock` over the
values in `starts len`. -/
def invLayer (st : (ℕ → F) × ℕ) (len : ℕ) : (ℕ → F) × ℕ := (starts len).foldl (invBlock len) st

def gen (a b c e : F) (len : ℕ) (w : ℕ → F) (j : ℕ) : ℕ → F :=
  fun x => if x = j then a * w j + b * w (j + len) else if x = j + len then c * w j + e * w (j + len) else w x

theorem fwd_gen (z : F) (len : ℕ) (hl : 0 < len) : fwdButterfly z len = gen 1 z 1 (-z) len := by
  funext w j x
  have h0 : j ≠ j + len := by omega
  simp only [fwdButterfly, gen, Function.update_apply, if_neg h0]
  split_ifs <;> ring

theorem inv_gen (z : F) (len : ℕ) (hl : 0 < len) : invButterfly z len = gen 1 1 z (-z) len := by
  funext w j x
  have h0 : j ≠ j + len := by omega
  have h1 : j + len ≠ j := by omega
  simp only [invButterfly, gen, Function.update_apply, if_neg h1, if_true]
  by_cases a : x = j
  · subst a; simp only [if_neg h0, if_true]; ring
  · simp only [if_neg a]; split_ifs <;> ring

theorem block_eq (a b c e : F) (len s : ℕ) (w : ℕ → F) (n : ℕ) (hn : n ≤ len) (x : ℕ) :
    (List.range' s n).foldl (gen a b c e len) w x =
      if s ≤ x ∧ x < s + n then a * w x + b * w (x + len)
      else if s + len ≤ x ∧ x < s + len + n then c * w (x - len) + e * w x else w x := by
  induction n generalizing x with
  | zero => simp only [List.range'_zero, List.foldl_nil]; rw [if_neg (by omega), if_neg (by omega)]
  | succ n ih =>
    rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have e1 := ih (by omega) (s + n)
    have e2 := ih (by omega) (s + n + len)
    have e3 := ih (by omega) x
    rw [if_neg (by omega), if_neg (by omega)] at e1 e2
    generalize (List.range' s n).foldl (gen a b c e len) w = u at *
    unfold gen
    rw [e1, e2, e3]
    by_cases h1 : x = s + n
    · subst h1; rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg h1]
      by_cases h2 : x = s + n + len
      · subst h2; rw [if_pos rfl, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
      · rw [if_neg h2]
        by_cases h3 : s ≤ x ∧ x < s + n
        · rw [if_pos h3, if_pos (by omega)]
        · rw [if_neg h3, if_neg (show ¬(s ≤ x ∧ x < s + (n + 1)) by omega)]
          by_cases h4 : s + len ≤ x ∧ x < s + len + n
          · rw [if_pos h4, if_pos (by omega)]
          · rw [if_neg h4, if_neg (by omega)]

def genLayer (a b c e : ℕ → F) (len k : ℕ) (w : ℕ → F) : ℕ → F :=
  (List.range k).foldl
    (fun w t => (List.range' (2 * len * t) len).foldl (gen (a t) (b t) (c t) (e t) len) w) w

def cl (a b c e : ℕ → F) (len : ℕ) (w : ℕ → F) (x : ℕ) : F :=
  if x % (2 * len) < len then a (x / (2 * len)) * w x + b (x / (2 * len)) * w (x + len)
  else c (x / (2 * len)) * w (x - len) + e (x / (2 * len)) * w x

theorem genLayer_eq (a b c e : ℕ → F) (len : ℕ) (hl : 0 < len) (w : ℕ → F) (k x : ℕ) :
    genLayer a b c e len k w x = if x < 2 * len * k then cl a b c e len w x else w x := by
  induction k generalizing x with
  | zero => simp [genLayer]
  | succ k ih =>
    have hs : genLayer a b c e len (k + 1) w =
        (List.range' (2 * len * k) len).foldl (gen (a k) (b k) (c k) (e k) len) (genLayer a b c e len k w) := by
      simp only [genLayer, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hk : 2 * len * (k + 1) = 2 * len * k + 2 * len := by ring
    rw [hs, block_eq _ _ _ _ _ _ _ _ le_rfl, hk, ih x, ih (x + len), ih (x - len)]
    by_cases h0 : x < 2 * len * k
    · rw [if_neg (by omega), if_neg (by omega), if_pos h0, if_pos (by omega)]
    · by_cases h1 : x < 2 * len * k + 2 * len
      · obtain ⟨r, rfl⟩ : ∃ r, x = 2 * len * k + r := ⟨x - 2 * len * k, by omega⟩
        have hr : r < 2 * len := by omega
        have d1 : (2 * len * k + r) / (2 * len) = k := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
        have d2 : (2 * len * k + r) % (2 * len) = r := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        rw [if_pos h1]
        unfold cl
        rw [d1, d2]
        generalize 2 * len * k = s at *
        by_cases h2 : r < len
        · rw [if_pos (by omega), if_pos h2, if_neg h0, if_neg (by omega)]
        · rw [if_neg (by omega), if_pos (by omega), if_neg h2, if_neg h0, if_neg (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), if_neg h0, if_neg h1]

theorem fwd_fold (len : ℕ) (hl : 0 < len) (st : (ℕ → F) × ℕ) (k : ℕ) :
    ((List.range k).map fun b => 2 * len * b).foldl (fwdBlock len) st =
      (genLayer (fun _ => 1) (fun t => zetas (st.2 + t + 1)) (fun _ => 1) (fun t => -zetas (st.2 + t + 1))
        len k st.1, st.2 + k) := by
  induction k with
  | zero => simp [genLayer]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, fwdBlock, fwd_gen _ _ hl,
      genLayer, List.range_succ, List.foldl_append]
    rfl

theorem inv_fold (len : ℕ) (hl : 0 < len) (st : (ℕ → F) × ℕ) (k : ℕ) :
    ((List.range k).map fun b => 2 * len * b).foldl (invBlock len) st =
      (genLayer (fun _ => 1) (fun _ => 1) (fun t => -zetas (st.2 - t - 1)) (fun t => - -zetas (st.2 - t - 1))
        len k st.1, st.2 - k) := by
  induction k with
  | zero => simp [genLayer]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, invBlock, inv_gen _ _ hl,
      genLayer, List.range_succ, List.foldl_append]
    rfl

def lens : List ℕ := [128, 64, 32, 16, 8, 4, 2, 1]

theorem lens_spec : ∀ len ∈ lens, 0 < len ∧ 2 * len * (128 / len) = 256 := by decide

theorem fwdLayer_snd (st : (ℕ → F) × ℕ) (len : ℕ) (hl : 0 < len) : (fwdLayer st len).2 = st.2 + 128 / len := by
  rw [fwdLayer, starts, fwd_fold len hl]

theorem invLayer_snd (st : (ℕ → F) × ℕ) (len : ℕ) (hl : 0 < len) : (invLayer st len).2 = st.2 - 128 / len := by
  rw [invLayer, starts, inv_fold len hl]

theorem fwdLayer_fst (st : (ℕ → F) × ℕ) (len : ℕ) (h : len ∈ lens) (x : ℕ) (hx : x < 256) :
    (fwdLayer st len).1 x =
      if x % (2 * len) < len then st.1 x + zetas (st.2 + x / (2 * len) + 1) * st.1 (x + len)
      else st.1 (x - len) - zetas (st.2 + x / (2 * len) + 1) * st.1 x := by
  obtain ⟨hl, h2⟩ := lens_spec len h
  rw [fwdLayer, starts, fwd_fold len hl]
  simp only []
  rw [genLayer_eq _ _ _ _ _ hl, h2, if_pos hx, cl]
  split_ifs <;> ring

theorem invLayer_fst (st : (ℕ → F) × ℕ) (len : ℕ) (h : len ∈ lens) (x : ℕ) (hx : x < 256) :
    (invLayer st len).1 x =
      if x % (2 * len) < len then st.1 x + st.1 (x + len)
      else -zetas (st.2 - x / (2 * len) - 1) * (st.1 (x - len) - st.1 x) := by
  obtain ⟨hl, h2⟩ := lens_spec len h
  rw [invLayer, starts, inv_fold len hl]
  simp only []
  rw [genLayer_eq _ _ _ _ _ hl, h2, if_pos hx, cl]
  split_ifs <;> ring

theorem toArr_val (w : V) (i : Fin 256) : toArr w i = w i := by simp [toArr]

open Standards.Fips204 (entry entry_eq forward backward layer zeta NTT_eq NTTinv_eq) in
theorem ntt_both (w : V) : (ntt w = fun i : Fin 256 => ([128, 64, 32, 16, 8, 4, 2, 1].foldl fwdLayer (toArr w, 0)).1 i) ∧
    intt w = fun i : Fin 256 => (8347681 : F) * ([1, 2, 4, 8, 16, 32, 64, 128].foldl invLayer (toArr w, 256)).1 i := by
  have z : ∀ m < 256, @Eq F (zeta m) (zetas m) := fun m _ => by
    have c (e : ℕ) : @Eq F (Standards.mod (((1753 : ℕ) : ℤ) ^ e) 8380417) (1753 ^ e) := by
      apply ZMod.val_injective 8380417
      rw [show (1753 : F) ^ e = ((1753 ^ e : ℕ) : F) by simp, ZMod.val_natCast, ← Int.natCast_pow]
      generalize 1753 ^ e = n
      show ((n : ℤ) % (8380417 : ℕ)).toNat = _
      omega
    delta zetas bitRev8
    exact (Vector.getElem_ofFn (Fin.ofNat 256 m).isLt).trans (c _)
  let S (f : Vector F 256) (st : (ℕ → F) × ℕ) := ∀ x < 256, entry f x = st.1 x
  have b : ∀ len ∈ lens, ∀ x < 256, (x % (2 * len) < len → x + len < 256) ∧ x / (2 * len) < 128 / len ∧
      128 / len + 128 / len = 256 / len ∧ 256 / len ≤ 256 := by decide +kernel
  have fw (len) (h : len ∈ lens) (f st) (e : S f st) (m : st.2 + 1 = 128 / len) :
      S (forward f len) (fwdLayer st len) ∧ (fwdLayer st len).2 + 1 = 256 / len := by
    refine ⟨fun x hx => ?_, by rw [fwdLayer_snd _ _ (lens_spec len h).1]; have := b len h 0; omega⟩
    obtain ⟨b1, b2, b3, b4⟩ := b len h x hx
    refine (entry_eq _ _ hx).trans ((Vector.getElem_ofFn hx).trans ?_)
    rw [fwdLayer_fst _ _ h _ hx, Nat.add_right_comm, m,
      ← z _ (by omega), ← e x hx, ← e (x - len) (by omega)]
    dsimp only
    split
    · rw [← e _ (b1 ‹_›)]; rfl
    · rfl
  have bw (len) (h : len ∈ lens) (f st) (e : S f st) (m : st.2 = 256 / len) :
      S (backward f len) (invLayer st len) ∧ (invLayer st len).2 = 128 / len := by
    refine ⟨fun x hx => ?_, by rw [invLayer_snd _ _ (lens_spec len h).1]; have := b len h 0; omega⟩
    obtain ⟨b1, b2, b3, b4⟩ := b len h x hx
    refine (entry_eq _ _ hx).trans ((Vector.getElem_ofFn hx).trans ?_)
    rw [invLayer_fst _ _ h _ hx, Nat.sub_sub, m,
      ← z _ (by generalize 256 / len = n at *; generalize x / (2 * len) = r at *; omega), ← e x hx, ← e (x - len) (by omega)]
    dsimp only
    split
    · rw [← e _ (b1 ‹_›)]; rfl
    · rfl
  have s (k) : S (.ofFn w) (toArr w, k) := fun x hx =>
    (entry_eq _ _ hx).trans ((Vector.getElem_ofFn hx).trans (toArr_val w ⟨x, hx⟩).symm)
  constructor <;> funext i
  · have h1 := fw 128 (by decide) _ _ (s 0) rfl
    have h2 := fw 64 (by decide) _ _ h1.1 h1.2
    have h3 := fw 32 (by decide) _ _ h2.1 h2.2
    have h4 := fw 16 (by decide) _ _ h3.1 h3.2
    have h5 := fw 8 (by decide) _ _ h4.1 h4.2
    have h6 := fw 4 (by decide) _ _ h5.1 h5.2
    have h7 := fw 2 (by decide) _ _ h6.1 h6.2
    have h8 := (fw 1 (by decide) _ _ h7.1 h7.2).1 i i.isLt
    delta ntt; refine (congrFun (Seal.wrap_eq _) i).trans ?_
    rw [NTT_eq]
    simp only [List.foldl_cons, List.foldl_nil]
    exact (entry_eq _ _ i.isLt).symm.trans h8
  · have h1 := bw 1 (by decide) _ _ (s 256) rfl
    have h2 := bw 2 (by decide) _ _ h1.1 h1.2
    have h3 := bw 4 (by decide) _ _ h2.1 h2.2
    have h4 := bw 8 (by decide) _ _ h3.1 h3.2
    have h5 := bw 16 (by decide) _ _ h4.1 h4.2
    have h6 := bw 32 (by decide) _ _ h5.1 h5.2
    have h7 := bw 64 (by decide) _ _ h6.1 h6.2
    have h8 := (bw 128 (by decide) _ _ h7.1 h7.2).1 i i.isLt
    delta intt; refine (congrFun (Seal.wrap_eq _) i).trans ?_
    rw [NTTinv_eq]
    simp only [List.foldl_cons, List.foldl_nil, Fin.getElem_fin, Vector.getElem_map]
    exact congrArg ((8347681 : F) * ·) ((entry_eq _ _ i.isLt).symm.trans h8)

theorem ntt_form (w : V) : ntt w = fun i : Fin 256 => ([128, 64, 32, 16, 8, 4, 2, 1].foldl fwdLayer (toArr w, 0)).1 i := (ntt_both w).1
theorem intt_form (w : V) :
    intt w = fun i : Fin 256 => (8347681 : F) * ([1, 2, 4, 8, 16, 32, 64, 128].foldl invLayer (toArr w, 256)).1 i := (ntt_both w).2

attribute [eqns ntt_form] ntt
attribute [eqns intt_form] intt

theorem zeta_256 : (1753 : F) ^ 256 = -1 := by decide +kernel

theorem zeta_512 : (1753 : F) ^ 512 = 1 := by
  rw [show 512 = 256 * 2 from rfl, pow_mul, zeta_256]; ring

theorem brv_pair : ∀ len ∈ lens, ∀ b < 128 / len,
    bitRev8 (128 / len - 1 + b + 1) + bitRev8 (256 / len - b - 1) = 256 := by
  simp only [bitRev8]; decide +kernel

theorem idx_lo : ∀ len ∈ lens, ∀ x, x < 256 → x % (2 * len) < len →
    x + len < 256 ∧ ¬ (x + len) % (2 * len) < len ∧ (x + len) / (2 * len) = x / (2 * len) := by
  intro len h x
  simp only [lens, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem idx_hi : ∀ len ∈ lens, ∀ x, x < 256 → ¬ x % (2 * len) < len →
    x - len + len = x ∧ (x - len) % (2 * len) < len ∧ (x - len) / (2 * len) = x / (2 * len) ∧
    x / (2 * len) < 128 / len := by
  intro len h x
  simp only [lens, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem undo (len : ℕ) (h : len ∈ lens) (st su : (ℕ → F) × ℕ) (c : F)
    (h1 : st.2 = 128 / len - 1) (h2 : su.2 = 256 / len)
    (e : ∀ x < 256, su.1 x = c * (fwdLayer st len).1 x) :
    ∀ x < 256, (invLayer su len).1 x = (2 * c) * st.1 x := by
  intro x hx
  rw [invLayer_fst su len h x hx]
  by_cases hc : x % (2 * len) < len
  · obtain ⟨a1, a2, a3⟩ := idx_lo len h x hx hc
    rw [if_pos hc, e x hx, e _ a1, fwdLayer_fst st len h x hx, fwdLayer_fst st len h _ a1, if_pos hc,
      if_neg a2, a3, Nat.add_sub_cancel]
    ring
  · obtain ⟨a1, a2, a3, a4⟩ := idx_hi len h x hx hc
    have a5 : x - len < 256 := by omega
    have hz : zetas (st.2 + x / (2 * len) + 1) * zetas (su.2 - x / (2 * len) - 1) = -1 := by
      rw [h1, h2, zetas, zetas, ← pow_add, brv_pair len h _ a4, zeta_256]
    rw [if_neg hc, e x hx, e _ a5, fwdLayer_fst st len h x hx, fwdLayer_fst st len h _ a5, if_neg hc,
      if_pos a2, a3, a1]
    linear_combination (-2 * c * st.1 x) * hz

theorem f_inv : (8347681 : F) * 256 = 1 := by decide +kernel

theorem intt_ntt (w : V) : intt (ntt w) = w := by
  funext i
  simp only [intt_form, List.foldl_cons, List.foldl_nil]
  set s0 : (ℕ → F) × ℕ := (toArr w, 0) with hs0
  set s1 := fwdLayer s0 128 with hs1
  set s2 := fwdLayer s1 64 with hs2
  set s3 := fwdLayer s2 32 with hs3
  set s4 := fwdLayer s3 16 with hs4
  set s5 := fwdLayer s4 8 with hs5
  set s6 := fwdLayer s5 4 with hs6
  set s7 := fwdLayer s6 2 with hs7
  have m0 : s0.2 = 0 := rfl
  have m1 : s1.2 = 1 := by rw [hs1, fwdLayer_snd _ _ (by omega), m0]
  have m2 : s2.2 = 3 := by rw [hs2, fwdLayer_snd _ _ (by omega), m1]
  have m3 : s3.2 = 7 := by rw [hs3, fwdLayer_snd _ _ (by omega), m2]
  have m4 : s4.2 = 15 := by rw [hs4, fwdLayer_snd _ _ (by omega), m3]
  have m5 : s5.2 = 31 := by rw [hs5, fwdLayer_snd _ _ (by omega), m4]
  have m6 : s6.2 = 63 := by rw [hs6, fwdLayer_snd _ _ (by omega), m5]
  have m7 : s7.2 = 127 := by rw [hs7, fwdLayer_snd _ _ (by omega), m6]
  set u0 : (ℕ → F) × ℕ := (toArr (ntt w), 256) with hu0
  set u1 := invLayer u0 1 with hu1
  set u2 := invLayer u1 2 with hu2
  set u3 := invLayer u2 4 with hu3
  set u4 := invLayer u3 8 with hu4
  set u5 := invLayer u4 16 with hu5
  set u6 := invLayer u5 32 with hu6
  set u7 := invLayer u6 64 with hu7
  have n0 : u0.2 = 256 := rfl
  have n1 : u1.2 = 128 := by rw [hu1, invLayer_snd _ _ (by omega), n0]
  have n2 : u2.2 = 64 := by rw [hu2, invLayer_snd _ _ (by omega), n1]
  have n3 : u3.2 = 32 := by rw [hu3, invLayer_snd _ _ (by omega), n2]
  have n4 : u4.2 = 16 := by rw [hu4, invLayer_snd _ _ (by omega), n3]
  have n5 : u5.2 = 8 := by rw [hu5, invLayer_snd _ _ (by omega), n4]
  have n6 : u6.2 = 4 := by rw [hu6, invLayer_snd _ _ (by omega), n5]
  have n7 : u7.2 = 2 := by rw [hu7, invLayer_snd _ _ (by omega), n6]
  have e0 : ∀ x < 256, u0.1 x = 1 * (fwdLayer s7 1).1 x := by
    intro x hx
    rw [one_mul, hu0]
    simp only [toArr, dif_pos hx, ntt_form, List.foldl_cons, List.foldl_nil]
    rfl
  have e1 := undo 1 (by decide) s7 u0 _ m7 n0 e0
  have e2 := undo 2 (by decide) s6 u1 _ m6 n1 e1
  have e3 := undo 4 (by decide) s5 u2 _ m5 n2 e2
  have e4 := undo 8 (by decide) s4 u3 _ m4 n3 e3
  have e5 := undo 16 (by decide) s3 u4 _ m3 n4 e4
  have e6 := undo 32 (by decide) s2 u5 _ m2 n5 e5
  have e7 := undo 64 (by decide) s1 u6 _ m1 n6 e6
  have e8 := undo 128 (by decide) s0 u7 _ m0 n7 e7
  rw [e8 i i.isLt, hs0]
  simp only [toArr_val]
  linear_combination (w i) * f_inv

theorem ntt_intt (w : V) : ntt (intt w) = w :=
  (show Function.LeftInverse intt ntt from intt_ntt).rightInverse_of_card_le le_rfl w

theorem ntt_injective : Function.Injective ntt := (show Function.LeftInverse intt ntt from intt_ntt).injective

def blockEval (s : ℕ) (w : ℕ → F) (i : ℕ) : F := ∑ j ∈ Finset.range s, w (s * (i / s) + j) * zetaAt i ^ j

theorem brv_root : ∀ len ∈ lens, ∀ i < 256, ((2 * bitRev8 i + 1) * len) % 512 =
    bitRev8 (128 / len - 1 + i / (2 * len) + 1) + (if i / len % 2 = 0 then 0 else 256) := by
  simp only [bitRev8]; decide +kernel

theorem idx_even : ∀ len ∈ lens, ∀ i j, i < 256 → j < len → i / len % 2 = 0 →
    len * (i / len) + j < 256 ∧ (len * (i / len) + j) % (2 * len) < len ∧
    (len * (i / len) + j) / (2 * len) = i / (2 * len) ∧
    2 * len * (i / (2 * len)) + j = len * (i / len) + j ∧
    2 * len * (i / (2 * len)) + (len + j) = len * (i / len) + j + len := by
  intro len h i j
  simp only [lens, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem idx_odd : ∀ len ∈ lens, ∀ i j, i < 256 → j < len → ¬ i / len % 2 = 0 →
    len * (i / len) + j < 256 ∧ ¬ (len * (i / len) + j) % (2 * len) < len ∧
    (len * (i / len) + j) / (2 * len) = i / (2 * len) ∧
    2 * len * (i / (2 * len)) + j = len * (i / len) + j - len ∧
    2 * len * (i / (2 * len)) + (len + j) = len * (i / len) + j := by
  intro len h i j
  simp only [lens, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem blockEval_layer (len : ℕ) (h : len ∈ lens) (st : (ℕ → F) × ℕ) (h1 : st.2 = 128 / len - 1)
    (i : ℕ) (hi : i < 256) : blockEval len (fwdLayer st len).1 i = blockEval (2 * len) st.1 i := by
  have hz : zetaAt i ^ len = (if i / len % 2 = 0 then 1 else -1) * zetas (st.2 + i / (2 * len) + 1) := by
    rw [zetaAt, ← pow_mul, pow_eq_pow_mod _ zeta_512, brv_root len h i hi, h1, zetas, pow_add]
    split_ifs
    · ring
    · rw [zeta_256]; ring
  have hs : blockEval (2 * len) st.1 i = ∑ j ∈ Finset.range len,
      (st.1 (2 * len * (i / (2 * len)) + j) * zetaAt i ^ j +
        st.1 (2 * len * (i / (2 * len)) + (len + j)) * zetaAt i ^ (len + j)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_range_add
      (fun j => st.1 (2 * len * (i / (2 * len)) + j) * zetaAt i ^ j), ← two_mul]
    rfl
  rw [hs, blockEval]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [pow_add, hz]
  by_cases hc : i / len % 2 = 0
  · obtain ⟨a1, a2, a3, a4, a5⟩ := idx_even len h i j hi hj hc
    rw [fwdLayer_fst st len h _ a1, if_pos a2, if_pos hc, a3, a4, a5]
    ring
  · obtain ⟨a1, a2, a3, a4, a5⟩ := idx_odd len h i j hi hj hc
    rw [fwdLayer_fst st len h _ a1, if_neg a2, if_neg hc, a3, a4, a5]
    ring

theorem ntt_eq_eval (w : V) : ntt w = evalNtt w := by
  funext i
  simp only [ntt_form, List.foldl_cons, List.foldl_nil]
  set s0 : (ℕ → F) × ℕ := (toArr w, 0) with hs0
  set s1 := fwdLayer s0 128 with hs1
  set s2 := fwdLayer s1 64 with hs2
  set s3 := fwdLayer s2 32 with hs3
  set s4 := fwdLayer s3 16 with hs4
  set s5 := fwdLayer s4 8 with hs5
  set s6 := fwdLayer s5 4 with hs6
  set s7 := fwdLayer s6 2 with hs7
  have m0 : s0.2 = 0 := rfl
  have m1 : s1.2 = 1 := by rw [hs1, fwdLayer_snd _ _ (by omega), m0]
  have m2 : s2.2 = 3 := by rw [hs2, fwdLayer_snd _ _ (by omega), m1]
  have m3 : s3.2 = 7 := by rw [hs3, fwdLayer_snd _ _ (by omega), m2]
  have m4 : s4.2 = 15 := by rw [hs4, fwdLayer_snd _ _ (by omega), m3]
  have m5 : s5.2 = 31 := by rw [hs5, fwdLayer_snd _ _ (by omega), m4]
  have m6 : s6.2 = 63 := by rw [hs6, fwdLayer_snd _ _ (by omega), m5]
  have m7 : s7.2 = 127 := by rw [hs7, fwdLayer_snd _ _ (by omega), m6]
  have hi := i.isLt
  have e1 := blockEval_layer 1 (by decide) s7 m7 i hi
  have e2 := blockEval_layer 2 (by decide) s6 m6 i hi
  have e3 := blockEval_layer 4 (by decide) s5 m5 i hi
  have e4 := blockEval_layer 8 (by decide) s4 m4 i hi
  have e5 := blockEval_layer 16 (by decide) s3 m3 i hi
  have e6 := blockEval_layer 32 (by decide) s2 m2 i hi
  have e7 := blockEval_layer 64 (by decide) s1 m1 i hi
  have e8 := blockEval_layer 128 (by decide) s0 m0 i hi
  have a : (fwdLayer s7 1).1 i = blockEval 1 (fwdLayer s7 1).1 i := by
    rw [blockEval, Finset.sum_range_one, Nat.div_one, Nat.one_mul, Nat.add_zero, pow_zero, mul_one]
  have b : blockEval (2 * 128) s0.1 i = evalNtt w i := by
    rw [blockEval, evalNtt, Nat.div_eq_of_lt (show (i : ℕ) < 2 * 128 from hi), Nat.mul_zero,
      Finset.sum_range (n := 2 * 128)]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.zero_add, hs0]; exact congrArg (· * _) (toArr_val w j)
  exact a.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans b))))))))

end Aggregate.Circuit.Ring
