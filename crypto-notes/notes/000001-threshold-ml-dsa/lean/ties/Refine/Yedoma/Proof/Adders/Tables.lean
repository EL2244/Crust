import Refine.Yedoma.Proof.Adders.Sums
/-! # One-hot tables in the clear -/
namespace Refine.Yedoma.Proof
open _root_.ExactSeeds.Lines (Bit)
open Finset (range Ico)
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u : V.World} {n : ℕ}

theorem at_set_self {l : List (Member W)} {i : ℕ} (h : i < l.length) (x) : (l.set i x)[i]! = x := by simp [h]
theorem at_set_ne {l : List (Member W)} {i j : ℕ} (h : i ≠ j) (x) : (l.set i x)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]
theorem fits_set {l : List (Member W)} {i : ℕ} {x} (hl : V.Fits u n l) (hx : V.Fits u n [x]) : V.Fits u n (l.set i x) :=
  fun w m => (List.mem_or_eq_of_mem_set m).elim (hl w) fun e => hx w (by simp [e])
theorem index_lt {s h a b : ℕ} (ha : a < s) (hb : b < h) : b * s + a < s * h := by nlinarith
theorem index_ne {s a a' b b' : ℕ} (ha : a < s) (ha' : a' < s) (h : b ≠ b' ∨ a ≠ a') : b * s + a ≠ b' * s + a' := by
  intro e
  have : a = a' := by
    have := congrArg (· % s) e
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using this
  subst this
  have : b = b' := Nat.eq_of_mul_eq_mul_right (by omega : 0 < s) (by omega)
  omega
theorem sum_entries (z : List (Member W)) (f : Member W → Bit) : (z.map f).sum = ∑ a ∈ range z.length, f z[a]! := by
  induction z with
  | nil => simp
  | cons c z ih => rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih]; simp [add_comm]
theorem split_first (f : ℕ → Bit) {k : ℕ} (h : 0 < k) : ∑ a ∈ range k, f a = f 0 + ∑ a ∈ Ico 1 k, f a := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h]
theorem twice (x : Bit) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- The three loops of cross. -/
def crossRow (G : Gates σ W S) (low high : List (Member W)) (a : ℕ) (y : List (Member W) × List (Member W)) (b : ℕ) :
    Does σ (List (Member W) × List (Member W)) := do
  let x ← G.mul low[a]! high[b]!
  pure (y.1.set (b * low.length + a) x, y.2 ++ [x])
def crossed (G : Gates σ W S) (low high : List (Member W)) (root : Member W) (out : List (Member W)) (a : ℕ) : Does σ (List (Member W)) := do
  let x ← G.mul root low[a]!
  let y ← (List.range' 1 (high.length - 1)).foldlM (crossRow G low high a) (out, [x])
  let z ← G.sum y.2
  pure (y.1.set a z)
def crossEnd (G : Gates σ W S) (low high : List (Member W)) (out : List (Member W)) (b : ℕ) : Does σ (List (Member W)) := do
  let z ← G.sum (((out.set (b * low.length) high[b]!).drop (b * low.length)).take low.length)
  pure (out.set (b * low.length) z)
theorem cross_eq (low high : List (Member W)) (root : Member W) : G.cross low high root =
    (List.range' 1 (low.length - 1)).foldlM (crossed G low high root) (.replicate (low.length * high.length) .Zero) >>=
      (List.range high.length).foldlM (crossEnd G low high) := rfl

variable (C : Units G V n) {low high : List (Member W)} {root : Member W}
include C

/-- The entries with the low part a are products, and those with lower parts stay. -/
theorem crossed_holds (hl : V.Fits u n low) (hh : V.Fits u n high) (hr : V.Fits u n [root]) (pos : 0 < high.length)
    (all : V.Each u n fun l => ∑ b ∈ range high.length, V.value high[b]! l = V.value root l) {a : ℕ} (ha : a < low.length)
    {out : List (Member W)} (len : out.length = low.length * high.length) (fit : V.Fits u n out)
    (val : V.Each u n fun l => ∀ a', 1 ≤ a' → a' < a → ∀ b < high.length, V.value out[b * low.length + a']! l = V.value low[a']! l * V.value high[b]! l) :
    V.Gives (35 * high.length) u (crossed G low high root out a) fun out' u' => out'.length = low.length * high.length ∧ V.Fits u' n out' ∧
      V.Each u' n fun l => ∀ a', 1 ≤ a' → a' < a + 1 → ∀ b < high.length,
        V.value out'[b * low.length + a']! l = V.value low[a']! l * V.value high[b]! l := by
  refine C.bind (mul_holds C hr (hl.get a)) (by omega) fun x u₁ l₁ ⟨hx, vx, _⟩ => ?_
  have fold := C.foldlM (u := u₁) (k := 34) (l := List.range' 1 (high.length - 1)) (a := (out, [x])) (f := crossRow G low high a)
    (fun j y u' => y.1.length = low.length * high.length ∧ y.2.length = j + 1 ∧ V.Fits u' n y.1 ∧ V.Fits u' n y.2 ∧ V.Each u' n fun l =>
      (∀ a', 1 ≤ a' → a' < a → ∀ b < high.length, V.value y.1[b * low.length + a']! l = V.value low[a']! l * V.value high[b]! l) ∧
      (∀ b, 1 ≤ b → b < j + 1 → V.value y.1[b * low.length + a]! l = V.value low[a]! l * V.value high[b]! l) ∧
      (y.2.map (V.value · l)).sum = V.value low[a]! l * (V.value root l + ∑ b ∈ Ico 1 (j + 1), V.value high[b]! l))
    ⟨len, rfl, l₁.fits fit, hx, fun g l m => ⟨val (l₁.agrees g) l m, fun b _ _ => by omega, by simpa [mul_comm] using vx g l m⟩⟩ (by
      rintro j hj ⟨o, c⟩ u₂ l₂ ⟨lo, lc, fo, fc, v⟩
      simp only [List.length_range'] at hj
      simp only [List.getElem_range', Nat.one_mul]
      refine C.bind (mul_holds C (l₂.fits (l₁.fits (hl.get a))) (l₂.fits (l₁.fits (hh.get (1 + j))))) le_rfl fun y u₃ l₃ ⟨hy, vy, _⟩ =>
        C.pure ⟨by simpa using lo, by simpa using lc, fits_set (l₃.fits fo) hy, Reading.fits_append.2 ⟨l₃.fits fc, hy⟩, fun g l m => ?_⟩
      obtain ⟨v1, v2, v3⟩ := v (l₃.agrees g) l m
      have vy := vy g l m
      dsimp only at *
      refine ⟨fun a' h1 h2 b hb => ?_, fun b h1 h2 => ?_, ?_⟩
      · rw [at_set_ne (index_ne ha (by omega) (.inr (by omega)))]; exact v1 a' h1 h2 b hb
      · by_cases e : b = 1 + j
        · subst e; rw [at_set_self (lo ▸ index_lt ha (by omega)), vy]
        · rw [at_set_ne (index_ne ha ha (.inl (Ne.symm e)))]; exact v2 b h1 (by omega)
      · rw [List.map_append, List.sum_append, v3, Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1), Nat.add_comm j 1]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vy]; ring)
  simp only [List.length_range'] at fold
  refine C.bind fold (by omega) fun ⟨o, c⟩ u₂ l₂ ⟨lo, lc, fo, fc, v⟩ => ?_
  dsimp only at lo lc fo fc v ⊢
  refine C.bind (sum_holds C fc) (by omega) fun z u₃ l₃ ⟨hz, vz, _⟩ =>
    C.pure ⟨by simpa using lo, fits_set (l₃.fits fo) hz, fun g l m a' h1 h2 b hb => ?_⟩
  obtain ⟨v1, v2, v3⟩ := v (l₃.agrees g) l m
  have sum := all (l₁.agrees (l₂.agrees (l₃.agrees g))) l m
  have vz := vz g l m
  dsimp only at sum vz
  have zero : a = 0 * low.length + a := by simp
  by_cases e : a' = a
  · subst e
    by_cases e' : b = 0
    · subst e'
      rw [← zero, at_set_self (by rw [lo, zero]; exact index_lt ha pos), vz, v3, ← sum, split_first _ pos,
        show high.length - 1 + 1 = high.length by omega, add_assoc, twice, add_zero]
    · rw [at_set_ne (by rw [zero]; simpa using index_ne ha ha (.inl (Ne.symm e')))]; exact v2 b (by omega) (by omega)
  · rw [at_set_ne (by rw [zero]; simpa using index_ne (b := 0) (b' := b) ha (by omega : a' < low.length) (.inr (Ne.symm e)))]
    exact v1 a' h1 (by omega) b hb

/-- If the low entries sum to one and the high ones to root, each entry is the product of its two parts. -/
theorem cross_holds (hl : V.Fits u n low) (hh : V.Fits u n high) (hr : V.Fits u n [root]) (pos' : 0 < low.length) (pos : 0 < high.length)
    (one : V.Each u n fun l => ∑ a ∈ range low.length, V.value low[a]! l = 1)
    (all : V.Each u n fun l => ∑ b ∈ range high.length, V.value high[b]! l = V.value root l) :
    V.Gives (36 * (low.length * high.length)) u (G.cross low high root) fun out u' => out.length = low.length * high.length ∧ V.Fits u' n out ∧
      V.Each u' n fun l => ∀ a < low.length, ∀ b < high.length,
        V.value out[b * low.length + a]! l = V.value low[a]! l * V.value high[b]! l := by
  rw [cross_eq]
  have first := C.foldlM (u := u) (k := 35 * high.length) (l := List.range' 1 (low.length - 1)) (f := crossed G low high root)
    (a := .replicate (low.length * high.length) .Zero)
    (fun i out u' => out.length = low.length * high.length ∧ V.Fits u' n out ∧ V.Each u' n fun l => ∀ a', 1 ≤ a' → a' < 1 + i →
      ∀ b < high.length, V.value out[b * low.length + a']! l = V.value low[a']! l * V.value high[b]! l)
    ⟨by simp, fun w m => by simp at m, fun _ _ _ _ _ _ => by omega⟩ (by
      rintro i hi out u' l' ⟨len, fit, val⟩
      simp only [List.length_range'] at hi
      simp only [List.getElem_range', Nat.one_mul]
      exact crossed_holds C (l'.fits hl) (l'.fits hh) (l'.fits hr) pos (l'.each all) (by omega) len fit val)
  simp only [List.length_range'] at first
  have cost : (low.length - 1) * (35 * high.length) ≤ 35 * (low.length * high.length) :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)).trans (by ring_nf; rfl)
  refine C.bind first (by omega) fun out u₁ l₁ ⟨len, fit, val⟩ => ?_
  have second := C.foldlM (u := u₁) (k := low.length) (l := List.range high.length) (f := crossEnd G low high) (a := out)
    (fun j out u' => out.length = low.length * high.length ∧ V.Fits u' n out ∧ V.Each u' n fun l => ∀ a < low.length,
      ∀ b < high.length, 1 ≤ a ∨ b < j → V.value out[b * low.length + a]! l = V.value low[a]! l * V.value high[b]! l)
    ⟨len, fit, val.mono fun l _ v a ha b hb h => v a (by omega) (by omega) b hb⟩ (by
      rintro j hj out u₂ l₂ ⟨len, fit, val⟩
      simp only [List.length_range] at hj
      simp only [List.getElem_range]
      have top : j * low.length + low.length ≤ low.length * high.length := by nlinarith
      generalize e : ((out.set (j * low.length) high[j]!).drop (j * low.length)).take low.length = z
      have lz : z.length = low.length := by rw [← e]; simp; omega
      have ez : ∀ a < low.length, z[a]! = (out.set (j * low.length) high[j]!)[j * low.length + a]! := fun a ha => by
        rw [← e]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt ha]
      have fz : V.Fits u₂ n z := (fits_set fit (l₂.fits (l₁.fits (hh.get j)))).sub fun c m =>
        List.mem_of_mem_drop (List.mem_of_mem_take (e ▸ m))
      unfold crossEnd
      rw [e]
      refine C.bind (sum_holds C fz) (by omega) fun y u₃ l₃ ⟨hy, vy, _⟩ =>
        C.pure ⟨by simpa using len, fits_set (l₃.fits fit) hy, fun g l m a ha b hb h => ?_⟩
      have v := val (l₃.agrees g) l m
      have zero : j * low.length = j * low.length + 0 := rfl
      by_cases q : a = 0 ∧ b = j
      · obtain ⟨rfl, rfl⟩ := q
        have one := one (l₁.agrees (l₂.agrees (l₃.agrees g))) l m
        have vy := vy g l m
        dsimp only at one vy
        rw [Nat.add_zero, at_set_self (by omega), vy, sum_entries, lz, split_first _ pos', ez 0 pos', Nat.add_zero, at_set_self (by omega),
          Finset.sum_congr rfl fun a ha => by
            rw [ez a (Finset.mem_Ico.1 ha).2, at_set_ne (by have := Finset.mem_Ico.1 ha; omega),
              v a (Finset.mem_Ico.1 ha).2 b hb (.inl (Finset.mem_Ico.1 ha).1)], ← Finset.sum_mul]
        rw [split_first _ pos'] at one
        linear_combination (-V.value high[b]! l) * one + twice ((∑ a ∈ Ico 1 low.length, V.value low[a]! l) * V.value high[b]! l)
      · rw [at_set_ne (by rw [zero]; exact index_ne pos' ha (by omega))]
        exact v a ha b hb (by omega))
  simp only [List.length_range] at second
  refine second.mono (by rw [Nat.mul_comm high.length]; omega) fun out u' _ h => ⟨⟨h.1, h.2.1, h.2.2.mono fun l _ v a ha b hb => v a ha b hb (.inr hb)⟩, rfl⟩

omit C in
/-- The entries of a table sum to one. -/
theorem hot_sum (b : ℕ) (x : ℕ → Bit) : ∑ k ∈ range (2 ^ b), ∏ i ∈ range b, (if k.testBit i then x i else 1 + x i) = 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
    simp only [Finset.prod_range_succ]
    have e1 : ∀ k ∈ range (2 ^ b), (∏ i ∈ range b, if k.testBit i then x i else 1 + x i) * (if k.testBit b then x b else 1 + x b) =
        (∏ i ∈ range b, if k.testBit i then x i else 1 + x i) * (1 + x b) := fun k hk => by
      rw [Nat.testBit_lt_two_pow (Finset.mem_range.1 hk)]; rfl
    have e2 : ∀ k ∈ range (2 ^ b), (∏ i ∈ range b, if (2 ^ b + k).testBit i then x i else 1 + x i) *
        (if (2 ^ b + k).testBit b then x b else 1 + x b) = (∏ i ∈ range b, if k.testBit i then x i else 1 + x i) * x b := fun k hk => by
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (Finset.mem_range.1 hk)]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.1 hi)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.sum_mul, ← Finset.sum_mul, ih]
    linear_combination twice (x b)

theorem onehot_holds {x : List (Member W)} {a : Member W} (hx : V.Fits u n x) (ha : V.Fits u n [a]) :
    V.Gives (90 * 2 ^ x.length - 144) u (G.onehot x a) fun out u' => out.length = 2 ^ x.length ∧ V.Fits u' n out ∧
      V.Each u' n fun l => ∀ k < 2 ^ x.length, V.value out[k]! l =
        V.value a l * ∏ i ∈ range x.length, if k.testBit i then V.value x[i]! l else 1 + V.value x[i]! l := by
  induction h : x.length using Nat.strong_induction_on generalizing x a u with
  | _ m ih =>
  subst h
  match x, hx, ih with
  | [], _, _ =>
    rw [Gates.onehot]
    exact C.pure ⟨rfl, ha, fun _ l _ k hk => by simp at hk; simp [hk]⟩
  | [b], hx, _ =>
    rw [Gates.onehot]
    refine C.bind (mul_holds C ha hx) (by simp) fun y u₁ l₁ ⟨hy, vy, _⟩ =>
      C.bind (sum_holds C (x := [a, y]) (Reading.fits_cons.2 ⟨l₁.fits ha, hy⟩)) (by simp) fun z u₂ l₂ ⟨hz, vz, _⟩ =>
        C.pure ⟨rfl, Reading.fits_cons.2 ⟨hz, l₂.fits hy⟩, fun g l m k hk => ?_⟩
    have vy := vy (l₂.agrees g) l m
    have vz := vz g l m
    have : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases this with rfl | rfl
    · simp at vy vz ⊢; rw [vz, vy]; ring
    · simp at vy ⊢; rw [vy]
  | b :: c :: rest, hx, ih =>
    rw [Gates.onehot]
    generalize hy : b :: c :: rest = y at *
    have two : y.length = rest.length + 2 := by rw [← hy]; rfl
    generalize hh : (rest.length + 2) / 2 = h
    obtain ⟨d, hd⟩ : ∃ d, y.length = h + d := ⟨y.length - h, by omega⟩
    have l1 : (y.take h).length = h := by simp; omega
    have l2 : (y.drop h).length = d := by simp; omega
    have cost : 90 * 2 ^ h - 144 + (90 * 2 ^ d - 144) + 36 * (2 ^ h * 2 ^ d) ≤ 90 * 2 ^ (h + d) - 144 := by
      obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (show 2 ^ 1 ≤ 2 ^ h from Nat.pow_le_pow_right (by omega) (by omega))
      obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show 2 ^ 1 ≤ 2 ^ d from Nat.pow_le_pow_right (by omega) (by omega))
      rw [pow_add, hp, hq, show (2 ^ 1 + p) * (2 ^ 1 + q) = 4 + 2 * p + 2 * q + p * q by ring]
      omega
    rw [hd]
    refine C.bind (ih h (by omega) (hx.sub fun _ => List.mem_of_mem_take) (a := .One) (by simp) l1) (by omega)
      fun low u₁ s₁ ⟨ll, fl, vl⟩ => C.bind (ih d (by omega) (s₁.fits (hx.sub fun _ => List.mem_of_mem_drop)) (s₁.fits ha) l2) (by omega)
        fun high u₂ s₂ ⟨lh, fh, vh⟩ => ?_
    refine (cross_holds C (s₂.fits fl) fh (s₂.fits (s₁.fits ha)) (by rw [ll]; positivity) (by rw [lh]; positivity)
      ((s₂.each vl).mono fun l _ v => ?_) (vh.mono fun l _ v => ?_)).mono (by rw [ll, lh]; omega)
      fun out u₃ s₃ ⟨lo, fo, vo⟩ => ⟨⟨by rw [lo, ll, lh, pow_add], fo, fun g l m k hk => ?_⟩, rfl⟩
    · rw [ll, Finset.sum_congr rfl fun k hk => v k (Finset.mem_range.1 hk), ← Finset.mul_sum, hot_sum]; simp
    · rw [lh, Finset.sum_congr rfl fun k hk => v k (Finset.mem_range.1 hk), ← Finset.mul_sum, hot_sum, mul_one]
    · have ka : k % 2 ^ h < 2 ^ h := Nat.mod_lt _ (by positivity)
      have kb : k / 2 ^ h < 2 ^ d := by rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, ← pow_add]; exact hk
      have := vo g l m (k % 2 ^ h) (ll ▸ ka) (k / 2 ^ h) (lh ▸ kb)
      rw [ll, Nat.div_add_mod', vl (s₂.agrees (s₃.agrees g)) l m _ ka, vh (s₃.agrees g) l m _ kb] at this
      rw [this, Finset.prod_range_add, Reading.value_one, one_mul, mul_left_comm]
      congr 2
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hi := Finset.mem_range.1 hi
        have : (y.take h)[i]! = y[i]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hi]
        simp [this, Nat.testBit_mod_two_pow, hi]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have : (y.drop h)[i]! = y[h + i]! := by simp [List.getElem!_eq_getElem?_getD]
        rw [this, Nat.testBit_div_two_pow, Nat.add_comm i h]

omit C in
theorem sums_hold : SumsHold := fun _ _ _ _ _ C _ n x _ _ hn hx ha hb =>
  have U := C.units n
  ⟨wire_gives C.toChain (C.zeros · n hn) (C.not · · n) ha, wires_gives C.toChain (C.zeros · n hn) (C.not · · n) hx,
    (sum_holds U hx).lift (by omega), (no_holds U ha).lift (by omega), (mul_holds U ha hb).lift (by omega),
    (every_holds U hx).lift (by omega), (equal_holds U hx).lift (by omega), fun _ hp h1 h2 => (place_holds U hp h1 h2 hx).lift (by omega),
    (onehot_holds U hx ha).lift (by have := Nat.two_pow_pos x.length; omega)⟩

end Refine.Yedoma.Proof
