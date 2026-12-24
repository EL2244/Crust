import Aggregate.Outer.Proof.Keccak.Steps

open Finset Aggregate.Iop Aggregate.Iop.Keccak
open scoped Classical

namespace Refine.Aggregate.Math.Layers

variable {E : Type} [Field E]

def laneWords (w e : ℕ → E) (l : ℕ) : List (Carried E) :=
  [(0, .inl (24 + l), w (l % 5) * e (l / 5)), (1, .inl (24 + l), w (l % 5) * e (l / 5))] ++
  (if l < 7 then [(4, .inl (49 + l), w (l % 5) * e (l / 5)), (5, .inl (49 + l), w (l % 5) * e (l / 5))]
    else []) ++
  (if 17 ≤ l then [(5, .inl (39 + l), w (l % 5) * e (l / 5))] else [])

def laneLoop (w e : ℕ → E) : ℕ → List (Carried E)
  | 0 => []
  | l + 1 => laneLoop w e l ++ laneWords w e l

def andWords (w e : ℕ → E) (η : E) (y : ℕ) : List (Carried E) :=
  [(2, .inl y, (w 1 + w 4 + η * η) * e y), (2, .inl (8 + y), (w 0 + w 2 + η * η * η) * e y),
    (2, .inl (16 + y), w 0 * e y)]

def andLoop (w e : ℕ → E) (η : E) : ℕ → List (Carried E)
  | 0 => []
  | y + 1 => andLoop w e η y ++ andWords w e η y

theorem laneLoop_range (w e : ℕ → E) (n : ℕ) :
    laneLoop w e n = (List.range n).flatMap (laneWords w e) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [laneLoop, ih, List.range_succ, List.flatMap_append]; simp

theorem andLoop_range (w e : ℕ → E) (η : E) (n : ℕ) :
    andLoop w e η n = (List.range n).flatMap (andWords w e η) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [andLoop, ih, List.range_succ, List.flatMap_append]; simp

theorem topWords_eq (ly : Layout) (w e r : ℕ → E) (W : Fin 5 → E) (η : E)
    (hW : ∀ x : Fin 5, w x = W x) (he : ∀ y < 8, e y = pl r y) :
    laneLoop w e 25 ++ (if 0 < ly.na then andLoop w e η 8 else []) ++ constants 5 (w 0 * e 0) =
      topCarried ly W η r := by
  have w0 : w 0 = W 0 := hW 0
  have w1 : w 1 = W 1 := hW 1
  have w2 : w 2 = W 2 := hW 2
  have w4 : w 4 = W 4 := hW 4
  have lanes : List.range 25 =
      (List.finRange 5).flatMap fun y => (List.finRange 5).map fun x => lane x y := by decide
  have parts : ∀ x y : Fin 5, lane x y % 5 = x.1 ∧ lane x y / 5 = y.1 := by decide
  unfold topCarried
  rw [w0, he 0 (by decide)]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) rfl
  · rw [laneLoop_range, lanes, List.flatMap_assoc]
    refine List.flatMap_congr fun y _ => ?_
    rw [List.flatMap_map]
    refine List.flatMap_congr fun x _ => ?_
    simp only [laneWords, (parts x y).1, (parts x y).2, hW, he y (by omega)]
  · split_ifs
    · rw [andLoop_range]
      refine List.flatMap_congr fun y hy => ?_
      have a : η * η = η ^ 2 := by ring
      have b : η ^ 2 * η = η ^ 3 := by ring
      simp only [andWords, a, b, w0, w1, w2, w4, he y (List.mem_range.1 hy)]
    · rfl

def scaled (ks : ℕ → E) (i : ℕ) (L : List (Carried E × ℕ)) : List (Carried E) :=
  L.map fun c => (c.1.1, c.1.2.1, c.1.2.2 * ∏ j ∈ Ico i c.2, ks j)

def tagged (i : ℕ) (M : List (Carried E)) : List (Carried E × ℕ) := M.map fun c => (c, i)

theorem scaled_tagged (ks : ℕ → E) (i : ℕ) (M : List (Carried E)) : scaled ks i (tagged i M) = M := by
  simp [scaled, tagged, Function.comp_def]

theorem scaled_lower (ks ks' : ℕ → E) (i : ℕ) (kf : E) (L : List (Carried E × ℕ))
    (M : List (Carried E)) (hL : ∀ c ∈ L, i < c.2) (hi : ks' i = kf)
    (hk : ∀ c ∈ L, ∀ j, i < j → j < c.2 → ks' j = ks j) :
    scaled ks' i (L ++ tagged i M) =
      ((scaled ks (i + 1) L).map fun e => (e.1, e.2.1, e.2.2 * kf)) ++ M := by
  have := scaled_tagged ks' i M
  unfold scaled at this ⊢
  rw [List.map_append, this, List.map_map]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  simp only [Function.comp_def]
  rw [prod_eq_prod_Ico_succ_bot (hL c hc), hi,
    prod_congr rfl fun j hj => hk c hc j (mem_Ico.1 hj).1 (mem_Ico.1 hj).2]
  congr 2
  ring

def scaleLoop (ks : ℕ → E) : ℕ → E
  | 0 => 1
  | i + 1 => scaleLoop ks i * ks i

theorem scaled_zero (ks : ℕ → E) (L : List (Carried E × ℕ)) :
    (L.map fun c => (c.1.1, c.1.2.1, c.1.2.2 * scaleLoop ks c.2)) = scaled ks 0 L := by
  have : ∀ i, scaleLoop ks i = ∏ j ∈ Ico 0 i, ks j := fun i => by
    rw [← range_eq_Ico]
    induction i with
    | zero => rfl
    | succ i ih => rw [scaleLoop, ih, prod_range_succ]
  simp only [scaled, this]

def Small (c : Carried E) : Prop := c.1 < 8 ∧ ∀ col, c.2.1 = .inl col → col < 64

omit [Field E] in
theorem small_constants (i : ℕ) (a : E) : ∀ c ∈ constants i a, Small c := by
  intro c hc
  simp only [constants, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h <;> subst h <;> exact ⟨by simp, by simp⟩

theorem small_top (ly : Layout) (W : Fin 5 → E) (η : E) (r : ℕ → E) :
    ∀ c ∈ topCarried ly W η r, Small c := by
  intro c hc
  simp only [topCarried, List.mem_append, List.mem_flatMap] at hc
  rcases hc with (⟨y, -, x, -, h⟩ | h) | h
  · have hl : lane x y < 25 := by unfold lane; omega
    rcases h with (h | h) | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> subst h <;> exact ⟨by simp, by simp; omega⟩
    · split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> subst h <;> exact ⟨by simp, by simp; omega⟩
      · simp at h
    · split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h
        exact ⟨by simp, by simp; omega⟩
      · simp at h
  · split_ifs at h
    · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h
      obtain ⟨y, hy, h | h | h⟩ := h <;> subst h <;> exact ⟨by simp, by simp; omega⟩
    · simp at h
  · exact small_constants _ _ c h

theorem small_lower (L : List (Carried E)) (kf a : E) (i : ℕ) (h : ∀ c ∈ L, Small c) :
    ∀ c ∈ (L.map fun e => (e.1, e.2.1, e.2.2 * kf)) ++ constants i a, Small c := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    exact h e he
  · exact small_constants _ _ c hc

end Refine.Aggregate.Math.Layers
