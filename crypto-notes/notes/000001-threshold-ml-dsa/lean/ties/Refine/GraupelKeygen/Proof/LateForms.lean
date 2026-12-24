import Refine.GraupelKeygen.Proof.LateBase
/-! # The forms as the code sums them, and vectors of values -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X

/-! ## Coins that come later change no earlier value -/
theorem coin_more (v : Public) (x : List Fp) {k : ℕ} (h : 12 * (k + 1) ≤ v.omega.length) :
    Public.coin { v with omega := v.omega ++ x } k = v.coin k := by
  simp only [Public.coin]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
theorem rho_more (v : Public) (x : List Fp) (h : 12 ≤ v.omega.length) : Public.rho { v with omega := v.omega ++ x } = v.rho := by
  simp only [Public.rho, coin_more v x (k := 0) (by omega)]
theorem seed_more (v : Public) (x : List Fp) (h : 12 ≤ v.omega.length) : Public.seed { v with omega := v.omega ++ x } = v.seed := by
  simp only [Public.seed, coin_more v x (k := 0) (by omega)]
theorem table_more (v : Public) (x : List Fp) (h : 12 ≤ v.omega.length) : Public.table { v with omega := v.omega ++ x } = v.table := by
  simp only [Public.table, seed_more v x h]

/-! ## Sums over a window -/
theorem sum_one {L j : ℕ} (hj : j < L) (z : ℕ → Fp) : ∑ i ∈ Finset.range L, (if i = j then (1 : Fp) else 0) * z i = z j := by
  rw [Finset.sum_eq_single j (fun i _ h => by rw [if_neg h, zero_mul]) (fun h => absurd (Finset.mem_range.2 hj) h), if_pos rfl, one_mul]
theorem sum_window {L a n : ℕ} (h : a + n ≤ L) (p : ℕ → Prop) [DecidablePred p] (hp : ∀ i < L, p i ↔ a ≤ i ∧ i < a + n) (g z : ℕ → Fp) :
    ∑ i ∈ Finset.range L, (if p i then g (i - a) else 0) * z i = ∑ j ∈ Finset.range n, g j * z (a + j) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L) p,
    Finset.sum_eq_zero (s := (Finset.range L).filter fun i => ¬ p i) fun i hi => by rw [if_neg (Finset.mem_filter.1 hi).2, zero_mul], add_zero]
  symm
  refine Finset.sum_bij (fun j _ => a + j) (fun j hj => ?_) (fun _ _ _ _ e => by omega) (fun i hi => ?_) fun j hj => ?_
  · have := Finset.mem_range.1 hj
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), (hp _ (by omega)).2 (by omega)⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    have := (hp i (Finset.mem_range.1 h1)).1 h2
    exact ⟨i - a, Finset.mem_range.2 (by omega), by omega⟩
  · have := Finset.mem_range.1 hj
    rw [if_pos ((hp _ (by omega)).2 (by omega)), Nat.add_sub_cancel_left]

variable (v : Public) (z : ℕ → Fp) (one : Fp)
theorem form_masks {r : ℕ} (hr : r < 512) : v.form U z one (2 + r) =
    ∑ i ∈ Finset.range 28672, (v.entry U r i : Fp) * z (At.m + i) + z (At.m2 + r) := by
  have e (i : ℕ) : v.factor U (2 + r) i = (if i = At.m2 + r then 1 else 0) +
      if At.m ≤ i ∧ i < At.m2 then (fun j => (v.entry U r j : Fp)) (i - At.m) else 0 := by
    simp only [Public.factor]
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  rw [Public.form, if_neg (by omega), sub_zero]
  simp only [e, add_mul, Finset.sum_add_distrib]
  rw [sum_one (by simp only [At.m2, At.long]; omega), sum_window (a := At.m) (n := 28672) (by decide) (fun i => At.m ≤ i ∧ i < At.m2)
    (fun i _ => by simp only [At.m, At.m2]) (fun j => (v.entry U r j : Fp)), add_comm]
theorem form_distance {r : ℕ} (hr : r < 512) : v.form U z one (514 + r) = ∑ j ∈ Finset.range 128, (v.entry U r j : Fp) *
    (z (At.gamma + j) - (rounded j : Fp) * z (At.a + j) - if j = 0 then one * 116906 else 0) + z (At.m3 + r) := by
  have e (i : ℕ) : v.factor U (514 + r) i = (if i = At.m3 + r then 1 else 0) +
      ((if At.gamma ≤ i then (fun j => (v.entry U r j : Fp)) (i - At.gamma) else 0) +
       if At.a ≤ i ∧ i < At.bits then (fun j => -(rounded j : Fp) * v.entry U r j) (i - At.a) else 0) := by
    simp only [Public.factor]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    congr 1
    by_cases c : At.gamma ≤ i
    · rw [if_pos c, if_pos c, if_neg (by simp only [At.gamma, At.bits] at *; omega), add_zero]
    · rw [if_neg c, if_neg c, zero_add]; split <;> simp
  rw [Public.form, if_pos (by omega), Nat.add_sub_cancel_left]
  simp only [e, add_mul, Finset.sum_add_distrib]
  rw [sum_one (by simp only [At.m3, At.long]; omega), sum_window (a := At.gamma) (n := 128) (by decide) (fun i => At.gamma ≤ i)
    (fun i hi => by simp only [At.gamma, At.long] at *; omega) (fun j => (v.entry U r j : Fp)),
    sum_window (a := At.a) (n := 128) (by decide) (fun i => At.a ≤ i ∧ i < At.bits)
    (fun i _ => by simp only [At.a, At.bits]) (fun j => -(rounded j : Fp) * v.entry U r j)]
  have last : ∑ j ∈ Finset.range 128, (v.entry U r j : Fp) * (if j = 0 then one * 116906 else 0) = one * 116906 * v.entry U r 0 := by
    rw [Finset.sum_eq_single 0 (fun i _ h => by rw [if_neg h, mul_zero]) (fun h => absurd (Finset.mem_range.2 (by omega)) h), if_pos rfl, mul_comm]
  simp only [mul_sub, Finset.sum_sub_distrib, last]
  rw [show ∑ j ∈ Finset.range 128, -(rounded j : Fp) * (v.entry U r j : Fp) * z (At.a + j) =
    -∑ j ∈ Finset.range 128, (v.entry U r j : Fp) * ((rounded j : Fp) * z (At.a + j)) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
  ring
theorem form_digit {d : ℕ} (hd : d < 4364) : v.form U z one (1026 + d) =
    z (At.n + d) + ∑ i ∈ Finset.range At.long, (v.digitAt U (ofDigit d).1 (ofDigit d).2 i : Fp) * z i := by
  have e (i : ℕ) : v.factor U (1026 + d) i = (if i = At.n + d then 1 else 0) + (v.digitAt U (ofDigit d).1 (ofDigit d).2 i : Fp) := by
    simp only [Public.factor]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  rw [Public.form, if_neg (by omega), sub_zero]
  simp only [e, add_mul, Finset.sum_add_distrib]
  rw [sum_one (by simp only [At.n, At.long]; omega)]

/-! ## Vectors that hold the first values of a function -/
section Lists
variable {l : List U64} {n : ℕ} {f g : ℕ → Fp}
theorem holding_len (h : Holding l (upTo n f)) : l.length = n := by simpa [nats] using congrArg List.length h
theorem holding_at (h : Holding l (upTo n f)) {i : ℕ} (hi : i < l.length) : Word l[i] (f i) := by
  have := congrArg (·[i]?) h
  have hn := holding_len h
  simpa [nats, upTo, List.getElem?_eq_getElem hi, show i < n by omega, Word] using this
theorem holding_of (hl : l.length = n) (h : ∀ i (hi : i < l.length), Word l[i] (f i)) : Holding l (upTo n f) :=
  List.ext_getElem (by simp [nats, hl]) fun i h1 _ => by
    have := h i (by simpa [nats] using h1)
    simpa [nats, Word] using this
theorem holding_congr (h : Holding l (upTo n f)) (e : ∀ i < n, f i = g i) : Holding l (upTo n g) := upTo_congr e ▸ h
theorem holding_slice (h : Holding l (upTo n f)) {a b : ℕ} (hb : b ≤ n) : Holding (List.slice a b l) (upTo (b - a) fun i => f (a + i)) := by
  have hn := holding_len h
  refine holding_of (by simp [List.slice]; omega) fun i hi => ?_
  simp only [List.slice, List.getElem_take, List.getElem_drop]
  exact holding_at h _
theorem holding_set (h : Holding l (upTo n f)) (k : ℕ) {x : U64} (hx : Word x (g k)) (e : ∀ i < n, i ≠ k → g i = f i) :
    Holding (l.set k x) (upTo n g) := by
  have hn := holding_len h
  refine holding_of (by simpa using hn) fun i hi => ?_
  by_cases c : k = i
  · subst c; simpa using hx
  · rw [List.getElem_set_ne c, e i (by simpa [hn] using hi) (Ne.symm c)]; exact holding_at h _
theorem holding_append {l' : List U64} {x y : List Fp} (h : Holding l x) (h' : Holding l' y) : Holding (l ++ l') (x ++ y) := by
  simp only [Holding, nats_append, List.map_append] at *; rw [h, h']
theorem holding_push (h : Holding l (upTo n f)) {x : U64} (hx : Word x (f n)) : Holding (l ++ [x]) (upTo (n + 1) f) := by
  rw [upTo_succ]; exact holding_append h (by simpa [Holding, nats, Word] using hx)
theorem ints_cut {ty} {l : List (IScalar ty)} {f : ℕ → ℤ} (h : ints l = upTo n f) {a b : ℕ} (hb : b ≤ n) :
    ints (List.slice a b l) = upTo (b - a) fun i => f (a + i) := by
  have hn : l.length = n := by simpa using congrArg List.length h
  refine List.ext_getElem (by simp [List.slice]; omega) fun i h1 h2 => ?_
  have := congrArg (·[a + i]?) h
  have h3 : i < b - a := by simpa using h2
  simpa [ints, upTo, List.slice, List.getElem?_eq_getElem (show a + i < l.length by omega), show a + i < n by omega] using this
theorem nats_slice {ty} {l : List (UScalar ty)} {f : ℕ → ℕ} (h : nats l = upTo n f) {a b : ℕ} (hb : b ≤ n) :
    nats (List.slice a b l) = upTo (b - a) fun i => f (a + i) := by
  have hn : l.length = n := by simpa using congrArg List.length h
  refine List.ext_getElem (by simp [List.slice]; omega) fun i h1 h2 => ?_
  have := congrArg (·[a + i]?) h
  have h3 : i < b - a := by simpa using h2
  simpa [nats, upTo, List.slice, List.getElem?_eq_getElem (show a + i < l.length by omega), show a + i < n by omega] using this
end Lists
theorem write_succ {fs : List Form} {vs : List (List ℕ)} {k : ℕ} (h : k < fs.length) (h' : k < vs.length) :
    write (fs.take (k + 1)) (vs.take (k + 1)) = write (fs.take k) (vs.take k) ++ Wire.pack fs[k].bits vs[k] := by
  rw [List.take_succ_eq_append_getElem h, List.take_succ_eq_append_getElem h', write,
    List.zipWith_append (by simp; omega), List.flatten_append]
  simp [write]
end Refine.GraupelKeygen
