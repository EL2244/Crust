import Refine.Aggregate.Proof.Layers.MathRound

open Finset Aggregate.Iop Aggregate.Iop.Keccak

namespace Refine.Aggregate.Math.Layers

variable {E : Type} [Field E]

def ownTab (gam rr : ℕ → E) (l : ℕ) : E := gam (piR l) * rr (rhoR l % 64)

def movedTab (gam rr : ℕ → E) (l : ℕ) : E := gam (piR l) * rr ((rhoR l + 1) % 64)

def colLoop (gam rr : ℕ → E) (x : ℕ) : ℕ → E
  | 0 => 0
  | y + 1 => colLoop gam rr x y + ownTab gam rr ((x + 1) % 5 + 5 * y) +
      movedTab gam rr ((x + 4) % 5 + 5 * y)

structure Tables (f : Form E) (s : Fin 64 → E) (gam rr : ℕ → E) : Prop where
  gam : ∀ x y : Fin 5, gam (piR (lane x y)) = gamPi f x y
  rr : ∀ d : Fin 64, rr d = shifted f s d

theorem tables_of (f : Form E) (s : Fin 64 → E) (gam rr e : ℕ → E) (he : ∀ y < 5, e y = pl f.r y)
    (hg : ∀ l < 25, gam l = gamTab f.η e l) (hr : ∀ d : Fin 64, rr d = shifted f s d) :
    Tables f s gam rr :=
  ⟨fun x y => by
    rw [hg _ (piR_lt _ (by unfold lane; omega)), gamTab_pi f e he], hr⟩

variable {f : Form E} {s : Fin 64 → E} {gam rr : ℕ → E}

theorem ownTab_eq (h : Tables f s gam rr) (x y : Fin 5) : ownTab gam rr (lane x y) = Ga f s x y := by
  rw [ownTab, rhoR_lane, h.gam, h.rr, Ga]

theorem movedTab_eq (h : Tables f s gam rr) (x y : Fin 5) :
    movedTab gam rr (lane x y) = Gb f s x y := by
  rw [movedTab, rhoR_lane_succ, h.gam, h.rr, Gb]

theorem colLoop_range (gam rr : ℕ → E) (x n : ℕ) : colLoop gam rr x n =
    ∑ y ∈ range n, (ownTab gam rr ((x + 1) % 5 + 5 * y) + movedTab gam rr ((x + 4) % 5 + 5 * y)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [colLoop, ih, sum_range_succ, add_assoc]

theorem colLoop_eq (h : Tables f s gam rr) (x : Fin 5) :
    colLoop gam rr x 5 = ∑ y, (Ga f s (x + 1) y + Gb f s (x + 4) y) := by
  have a : ∀ x y : Fin 5, (x.1 + 1) % 5 + 5 * y.1 = lane (x + 1) y := by decide
  have b : ∀ x y : Fin 5, (x.1 + 4) % 5 + 5 * y.1 = lane (x + 4) y := by decide
  rw [colLoop_range, ← Fin.sum_univ_eq_sum_range fun y =>
    ownTab gam rr ((x + 1) % 5 + 5 * y) + movedTab gam rr ((x + 4) % 5 + 5 * y)]
  exact sum_congr rfl fun y _ => by rw [a, b, ownTab_eq h, movedTab_eq h]

theorem wt_eq (h : Tables f s gam rr) (x y : Fin 5) :
    ownTab gam rr (lane x y) + colLoop gam rr (lane x y % 5) 5 =
      Ga f s x y + ∑ y', (Ga f s (x + 1) y' + Gb f s (x + 4) y') := by
  have a : ∀ x y : Fin 5, lane x y % 5 = x.1 := by decide
  rw [a, ownTab_eq h, colLoop_eq h]

def lowLoop (gam rr e2 : ℕ → E) (ps : E) (x : ℕ) : ℕ → E
  | 0 => ps * colLoop gam rr x 5
  | y + 1 => lowLoop gam rr e2 ps x y + e2 y * ownTab gam rr (x + 5 * y)

theorem lowLoop_range (gam rr e2 : ℕ → E) (ps : E) (x n : ℕ) : lowLoop gam rr e2 ps x n =
    ps * colLoop gam rr x 5 + ∑ y ∈ range n, e2 y * ownTab gam rr (x + 5 * y) := by
  induction n with
  | zero => simp [lowLoop]
  | succ n ih => rw [lowLoop, ih, sum_range_succ, add_assoc]

theorem lowLoop_eq {r : ℕ → E} (h : Tables f (fun z => eqv 6 r z) gam rr) (e2 : ℕ → E)
    (he : ∀ y < 5, e2 y = pl r y) (x : Fin 5) :
    lowLoop gam rr e2 (e2 0 + e2 1 + e2 2 + e2 3 + e2 4) x 5 = lowWeight f r x := by
  have ps : e2 0 + e2 1 + e2 2 + e2 3 + e2 4 = ∑ y ∈ range 5, pl r y := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rw [he 0 (by decide), he 1 (by decide), he 2 (by decide), he 3 (by decide), he 4 (by decide)]
  rw [lowLoop_range, ps, colLoop_eq h,
    ← Fin.sum_univ_eq_sum_range fun y => e2 y * ownTab gam rr (x + 5 * y), mul_sum, ← sum_add_distrib]
  simp only [lowWeight]
  refine sum_congr rfl fun y _ => ?_
  have : ownTab gam rr (x + 5 * y) = _ := ownTab_eq h x y
  rw [this, he _ y.isLt]
  ring

def topMask (rj A fs1 fs2 : E) (e : ℕ → E) : ℕ → E
  | 0 => 1 + rj * (e 2 + e 3 + e 4 + A * e 4 + fs1 * e 4 + fs2 * (e 0 + e 1 + e 2 + e 3))
  | 1 => 1 + rj * (e 2 + e 3 + e 4 + A * e 4 + fs1 * (e 1 + e 4) + fs2 * (e 0 + e 2 + e 3))
  | _ => 1 + rj * (e 1 + e 2 + e 3 + e 4 + A * (e 3 + e 4) + fs1 * (e 3 + e 4) +
      fs2 * (e 0 + e 1 + e 2))

theorem topMask_eq (ly : Layout) (ζ : E) (r e : ℕ → E) (he : ∀ y < 5, e y = pl r y) (x : Fin 5) :
    powLoop ζ x * topMask (onJ ly r) (∑ b ∈ banks ly 1, eqv ly.lf (onB ly r) b) 0 0 e (min x 2) =
      topWeight ly ζ r x := by
  have e1 := he 1 (by decide)
  have e2 := he 2 (by decide)
  have e3 := he 3 (by decide)
  have e4 := he 4 (by decide)
  rw [powLoop_eq]
  simp only [topWeight]
  congr 1
  obtain ⟨x, hx⟩ := x
  by_cases h0 : x = 0
  · subst h0
    simp only [Nat.zero_min, topMask, e2, e3, e4, Nat.ofNat_pos, if_true]
    ring
  by_cases h1 : x = 1
  · subst h1
    have : min 1 2 = 1 := rfl
    simp only [this, topMask, e1, e2, e3, e4, Nat.one_lt_ofNat, if_true]
    ring
  have h2 : min x 2 = 2 := by omega
  have h3 : ¬ x < 2 := by omega
  simp only [h2, h3, topMask, e1, e2, e3, e4, if_false]
  ring

def topDeg (lu lf k : ℕ) : ℕ :=
  if k < 6 then 2 else if k < 9 then 3
  else if lu - 3 ≤ k - 9 ∧ k - 9 < lu - 2 + lf then 3 else 2

theorem topDeg_eq (ly : Layout) (k : ℕ) : topDeg ly.lu ly.lf k =
    if (6 ≤ k ∧ k < 9) ∨ (9 + (ly.lu - 3) ≤ k ∧ k < 9 + (ly.lu - 2 + ly.lf)) then 3 else 2 := by
  unfold topDeg
  split_ifs <;> omega

def uPos (lu lf k : ℕ) : ℕ := if k < 3 then lu - 2 + lf + k else k - 3

theorem pos_lt (ly : Layout) (h : 4 ≤ ly.lu) :
    (∀ k < ly.lu, uPos ly.lu ly.lf k < ly.fv) ∧ ly.lu - 3 < ly.fv ∧
      ∀ k < ly.lf, ly.lu - 2 + k < ly.fv := by
  unfold uPos Layout.fv
  refine ⟨fun k hk => ?_, by omega, fun k hk => by omega⟩
  split_ifs <;> omega

def bitOrder (lu lf : ℕ) (rt : ℕ → E) : List E :=
  (List.range lu).map (fun k => rt (uPos lu lf k)) ++ [rt (lu - 3)] ++
    (List.range lf).map fun k => rt (lu - 2 + k)

omit [Field E] in
theorem bitOrder_eq (ly : Layout) (r rt : ℕ → E) (h : 4 ≤ ly.lu) (hr : ∀ k < ly.fv, rt k = r (9 + k)) :
    bitOrder ly.lu ly.lf rt =
      (List.range ly.lu).map (onU ly r) ++ [onJ ly r] ++ (List.range ly.lf).map (onB ly r) := by
  obtain ⟨a, b, c⟩ := pos_lt ly h
  unfold bitOrder
  congr 1
  · congr 1
    · exact List.map_congr_left fun k hk => hr _ (a k (List.mem_range.1 hk))
    · rw [hr _ b, onJ]
  · exact List.map_congr_left fun k hk => hr _ (c k (List.mem_range.1 hk))

omit [Field E] in
theorem bitOrder_parts (lu lf : ℕ) (u b : ℕ → E) (j : E) :
    let L := (List.range lu).map u ++ [j] ++ (List.range lf).map b
    L.length = lu + 1 + lf ∧ L.take lu = (List.range lu).map u ∧ L[lu]? = some j ∧
      L.drop (lu + 1) = (List.range lf).map b := by
  refine ⟨by simp; omega, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_left' (by simp)]
  · rw [List.append_assoc, List.getElem?_append_right (by simp)]
    simp
  · rw [List.drop_left' (by simp)]

def rpOf (ly : Layout) (f : Form E) (p : ℕ → E) (i : ℕ) : E :=
  if i < ly.lu then onU ly f.r i else if i < ly.lu + 6 + ly.lf then p (i - ly.lu) else 0

theorem point_getD (ly : Layout) (f : Form E) (p : ℕ → E) (n i : ℕ) :
    ((List.range ly.lu).map (onU ly f.r) ++ (List.range (6 + ly.lf)).map p ++
      List.replicate n 0).getD i 0 = rpOf ly f p i := by
  unfold rpOf
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.append_assoc, List.getElem?_append_left (by simpa using h1)]
    simp [h1]
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
    have : i - ly.lu < 6 + ly.lf := by omega
    simp [this]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
    split_ifs <;> rfl

end Refine.Aggregate.Math.Layers
