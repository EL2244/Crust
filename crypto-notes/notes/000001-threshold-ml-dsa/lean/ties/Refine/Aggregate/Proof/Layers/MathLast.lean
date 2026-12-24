import Refine.Aggregate.Proof.Layers.MathCarry
import Refine.Aggregate.Proof.Layers.MathWeight

open Finset Aggregate.Iop Aggregate.Iop.Keccak
open scoped Classical

namespace Refine.Aggregate.Math.Layers

variable {E : Type} [Field E]

theorem foldl_take {α β : Type} (g : β → α → β) (b : β) (L : List α) (i : ℕ) (hi : i < L.length) :
    (L.take (i + 1)).foldl g b = g ((L.take i).foldl g b) L[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl

def kindJ (k : ℕ) : ℕ := k / 4 % 2

def kindCls (k : ℕ) : ℕ := k % 4

theorem kindJ_bits (k : ℕ) : (k >>> 2) &&& 1 = kindJ k := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, kindJ]

theorem kind_low_bits (k : ℕ) : k &&& 3 = k % 4 := Nat.and_two_pow_sub_one_eq_mod k 2

def jfR (rj : E) (j : ℕ) : E := if j = 1 then rj else 1 + rj

theorem jfR_eq (ly : Layout) (f : Form E) (k : ℕ) (hk : k < 8) :
    jfR (onJ ly f.r) (kindJ k) = jf ly f k := by
  have : k / 4 % 2 = k / 4 := by omega
  rw [jfR, kindJ, this, jf]

theorem kindCls_eq (k : ℕ) (_hk : k < 8) : kindCls k = k % 4 := rfl

noncomputable def ckStep (ld : ℕ → E) (ck : ℕ → E) (c : Carried E) : ℕ → E :=
  c.2.1.elim (fun _ => ck) fun w => Function.update ck c.1 (ck c.1 + c.2.2 * ld w)

theorem ck_foldl (ld ck : ℕ → E) (L : List (Carried E)) (k : ℕ) :
    L.foldl (ckStep ld) ck k = ck k +
      (L.map fun c => if c.1 = k then c.2.1.elim (fun _ => 0) fun w => c.2.2 * ld w else 0).sum := by
  induction L generalizing ck with
  | nil => simp
  | cons c L ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    obtain ⟨a, s | w, x⟩ := c
    · simp [ckStep]
    · by_cases h : a = k
      · subst h; simp [ckStep]
      · simp [ckStep, h, Function.update_of_ne (Ne.symm h)]

noncomputable def knownLoop (claim rj : E) (B ck : ℕ → E) : ℕ → E
  | 0 => claim
  | k + 1 => if ck k = 0 then knownLoop claim rj B ck k
      else knownLoop claim rj B ck k + jfR rj (kindJ k) * B (kindCls k) * ck k

theorem knownLoop_range (claim rj : E) (B ck : ℕ → E) (n : ℕ) : knownLoop claim rj B ck n =
    claim + ∑ k ∈ range n, jfR rj (kindJ k) * B (kindCls k) * ck k := by
  induction n with
  | zero => simp [knownLoop]
  | succ n ih =>
    rw [knownLoop, ih, sum_range_succ]
    split_ifs with h
    · rw [h, mul_zero, add_zero]
    · rw [add_assoc]

theorem sum_by_kind {α : Type} (n : ℕ) (g : ℕ → E) (kind : α → ℕ) (t : α → E) (L : List α)
    (h : ∀ c ∈ L, kind c < n) :
    ∑ k ∈ range n, g k * (L.map fun c => if kind c = k then t c else 0).sum =
      (L.map fun c => g (kind c) * t c).sum := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    rw [ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    congr 1
    simp [mul_ite, h c List.mem_cons_self]

theorem knownLoop_eq (ly : Layout) (f : Form E) (claim : E) (ld B : ℕ → E)
    (hs : ∀ c ∈ f.car, Small c)
    (hl : ∀ c ∈ f.car, ∀ w, c.2.1 = .inr w → ld w = ∑ z : Fin 64, eqv 6 f.r z * bitOf w z)
    (hB : ∀ c < 4, B c = ∑ b ∈ banks ly c, eqv ly.lf (onB ly f.r) b) :
    knownLoop claim (onJ ly f.r) B (f.car.foldl (ckStep ld) fun _ => 0) 8 = claim + known ly f := by
  rw [knownLoop_range]
  simp only [ck_foldl, zero_add]
  rw [sum_by_kind 8 (fun k => jfR (onJ ly f.r) (kindJ k) * B (kindCls k)) (fun c : Carried E => c.1)
    _ f.car fun c hc => (hs c hc).1, known]
  congr 2
  refine List.map_congr_left fun c hc => ?_
  have hk := (hs c hc).1
  rw [jfR_eq ly f _ hk, kindCls_eq _ hk, hB _ (Nat.mod_lt _ (by decide))]
  congr 1
  have := hl c hc
  obtain ⟨a, s | w, x⟩ := c
  · rfl
  · simp only [Sum.elim_inr]
    rw [this w rfl]

theorem byKind_eq (ly : Layout) (f : Form E) (p C : ℕ → E)
    (hC : ∀ c < 4, C c = ∑ b ∈ banks ly c, ∏ i ∈ range ly.lf,
      if b.testBit i then onB ly f.r i * p (6 + i) else (1 + onB ly f.r i) * (1 + p (6 + i)))
    (k : ℕ) (hk : k < 8) : jfR (onJ ly f.r) (kindJ k) * C (kindCls k) = qb ly f p k := by
  rw [jfR_eq ly f _ hk, kindCls_eq _ hk, hC _ (Nat.mod_lt _ (by decide)), qb]

def vlStep (q ec : ℕ → E) (l : ℕ) (vl : E) (k : ℕ) : E :=
  (laneColumn k l).elim vl fun c => vl + q k * ec c

def vlOf (q ec : ℕ → E) (l : ℕ) : E := [0, 1, 4, 5].foldl (vlStep q ec l) 0

theorem laneColumn_lt (k l c : ℕ) (hl : l < 25) (h : laneColumn k l = some c) : c < 64 := by
  unfold laneColumn at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

theorem vl_foldl (q ec : ℕ → E) (l : ℕ) (a : E) (K : List ℕ) : K.foldl (vlStep q ec l) a =
    a + (K.map fun k => (laneColumn k l).elim 0 fun c => q k * ec c).sum := by
  induction K generalizing a with
  | nil => simp
  | cons k K ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc, vlStep]
    congr 1
    cases laneColumn k l <;> simp

noncomputable def lhsLoop (own col q ec : ℕ → E) : ℕ → E
  | 0 => 0
  | l + 1 => if vlOf q ec l = 0 then lhsLoop own col q ec l
      else lhsLoop own col q ec l + vlOf q ec l * (own l + col (l % 5))

theorem lhsLoop_range (own col q ec : ℕ → E) (n : ℕ) : lhsLoop own col q ec n =
    ∑ l ∈ range n, vlOf q ec l * (own l + col (l % 5)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lhsLoop, ih, sum_range_succ]
    split_ifs with h
    · rw [h, zero_mul, add_zero]
    · rfl

def carrStep (q ec : ℕ → E) (a : E) (c : Carried E) : E :=
  c.2.1.elim (fun col => if col < 64 then a + q c.1 * c.2.2 * ec col else a) fun _ => a

theorem carr_foldl (q ec : ℕ → E) (a : E) (L : List (Carried E)) (hs : ∀ c ∈ L, Small c) :
    L.foldl (carrStep q ec) a =
      a + (L.map fun c => c.2.1.elim (fun col => q c.1 * c.2.2 * ec col) fun _ => 0).sum := by
  induction L generalizing a with
  | nil => simp
  | cons c L ih =>
    rw [List.foldl_cons, ih _ fun d hd => hs d (List.mem_cons_of_mem _ hd), List.map_cons,
      List.sum_cons, ← add_assoc]
    congr 1
    have := (hs c List.mem_cons_self).2
    obtain ⟨k, s | w, x⟩ := c
    · simp [carrStep, this s rfl]
    · simp [carrStep]

theorem lastSum_eq (ly : Layout) (f : Form E) (p : ℕ → E) (s : Fin 64 → E)
    (gam rr own col q ec : ℕ → E)
    (h : Tables f s gam rr) (ho : ∀ l < 25, own l = ownTab gam rr l)
    (hc : ∀ x < 5, col x = colLoop gam rr x 5) (hs : ∀ c ∈ f.car, Small c) (hq : ∀ k < 8, q k = qb ly f p k)
    (he : ∀ c < 64, ec c = eqv 6 p c) :
    lhsLoop own col q ec 25 + rr 0 * f.car.foldl (carrStep q ec) 0 = lastSum ly f p s := by
  have r0 : rr 0 = shifted f s 0 := h.rr 0
  rw [lhsLoop_range, sum_lanes, carr_foldl _ _ _ _ hs, zero_add, r0, lastSum]
  congr 1
  · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have hl : lane x y < 25 := by unfold lane; omega
    rw [ho _ hl, hc _ (Nat.mod_lt _ (by decide)), wt_eq h, vlOf, vl_foldl, zero_add]
    congr 2
    refine List.map_congr_left fun k hk => ?_
    have hk8 : k < 8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    cases hk' : laneColumn k (lane x y) with
    | none => rfl
    | some c => simp only [Option.elim_some]; rw [hq k hk8, he c (laneColumn_lt _ _ _ hl hk')]
  · congr 2
    refine List.map_congr_left fun c hc => ?_
    have := hs c hc
    obtain ⟨k, col | w, x⟩ := c
    · simp only [Sum.elim_inl]
      rw [hq k this.1, he col (this.2 col rfl)]
    · rfl

end Refine.Aggregate.Math.Layers
