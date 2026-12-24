-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.MakeVal`.
import Moulin.Proof.Signer.Whole.KeyingGram
import MoulinHelped.Adaptive.Static.Proof.Programs.MakeSem
open Common Moulin.Proof MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

variable {y : Vals} {v : Dealt}
theorem list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n, Finset.sum_range_succ]; simp
theorem flat_poly1 (s : Pair) {b : ℕ} (hb : b < 5) :
    (fun i : Fin 256 => ((flat s (256 * b + i) : ℤ) : Moulin.Fp)) = poly (modP s).1 ⟨b, hb⟩ := by
  funext i
  have h1 : 256 * b + i.val < 1280 := by omega
  have e : (finProdFinEquiv (⟨b, hb⟩, i) : Fin (5 * 256)) = ⟨256 * b + i.val, by omega⟩ :=
    Fin.ext (by show i.val + 256 * b = 256 * b + i.val; ring)
  simp only [poly, e, modP, flat, if_pos h1, nth, dif_pos (show 256 * b + i.val < 5 * 256 by omega)]
theorem flat_poly2 (s : Pair) {b : ℕ} (hb : b < 6) :
    (fun i : Fin 256 => ((flat s (256 * (5 + b) + i) : ℤ) : Moulin.Fp)) = poly (modP s).2 ⟨b, hb⟩ := by
  funext i
  have h1 : ¬ 256 * (5 + b) + i.val < 1280 := by omega
  have e : (finProdFinEquiv (⟨b, hb⟩, i) : Fin (6 * 256)) = ⟨256 * (5 + b) + i.val - 1280, by omega⟩ :=
    Fin.ext (by show i.val + 256 * b = 256 * (5 + b) + i.val - 1280; omega)
  simp only [poly, e, modP, flat, if_neg h1, nth, dif_pos (show 256 * (5 + b) + i.val - 1280 < 6 * 256 by omega)]
theorem ofNat_val256 (a : ℕ) (h : a < 256) : ((Fin.ofNat 256 a : Fin 256) : ℕ) = a := by
  rw [Fin.val_ofNat]; exact Nat.mod_eq_of_lt h
theorem slot_pair (P : Fin 256 → Moulin.Fp) (k : Fin 256) :
    ntt P (Fin.ofNat 256 (if k.val < 128 then k.val else 255 - k.val)) *
      ntt P (Fin.ofNat 256 (255 - (if k.val < 128 then k.val else 255 - k.val))) = ntt P k * ntt P k.rev := by
  have hk := k.2
  have hr : (k.rev : ℕ) = 255 - k.val := by rw [Fin.val_rev]; omega
  have e1 : (Fin.ofNat 256 k.val : Fin 256) = k := Fin.ext (ofNat_val256 _ hk)
  have e2 : (Fin.ofNat 256 (255 - k.val) : Fin 256) = k.rev := Fin.ext ((ofNat_val256 _ (by omega)).trans hr.symm)
  have e3 : (Fin.ofNat 256 (255 - (255 - k.val)) : Fin 256) = k := Fin.ext ((ofNat_val256 _ (by omega)).trans (by omega))
  split_ifs with h
  · rw [e1, e2]
  · rw [e2, e3, mul_comm]
theorem gramV_key (c : Moulin.Proof.Class) (s : Pair) (i : ℕ) :
    gramV c.row (fun j => ((flat s j : ℤ) : Moulin.Fp)) i = if i < 128 then ((Moulin.Proof.gram c.row s (Fin.ofNat 256 i) : ℤ) : Moulin.Fp) else 0 := by
  unfold gramV below
  split_ifs with hi
  · have hH : (fun k : Fin 256 => halfV c.row (fun j => ((flat s j : ℤ) : Moulin.Fp)) (if k.val < 128 then k.val else 255 - k.val)) =
        Up.slots ((c.row.sc1 ^ 2 : ℕ) : Moulin.Fp) ((c.row.sc2 ^ 2 : ℕ) : Moulin.Fp) (modP s) (modP s) := by
      funext k
      rw [Up.Alg.slots_apply, halfV, list_sum_range, show 11 = 5 + 6 from rfl, Finset.sum_range_add, Finset.sum_range,
        Finset.sum_range, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
      · simp only [scaleOf, if_pos j.2, slot]
        rw [flat_poly1 s j.2, ← slot_pair]
        push_cast; ring
      · simp only [scaleOf, if_neg (show ¬ 5 + j.val < 5 by omega), slot]
        rw [flat_poly2 s j.2, ← slot_pair]
        push_cast; ring
    show intt (fun k => halfV c.row (fun j => ((flat s j : ℤ) : Moulin.Fp)) (if k.val < 128 then k.val else 255 - k.val))
      (Fin.ofNat 256 i) = _
    rw [hH]
    have := Up.gram_slots c.row s ⟨i, hi⟩
    simp only [Up.nth, dif_pos (show i < 256 by omega)] at this
    rw [show (Fin.ofNat 256 i : Fin 256) = ⟨i, by omega⟩ from Fin.ext (ofNat_val256 _ (by omega))]
    push_cast at this ⊢
    exact this
  · rfl
theorem testBit_sum (β : ℕ → ℕ) (hβ : ∀ i, β i ≤ 1) : ∀ m j, j < m →
    (∑ i ∈ range m, 2 ^ i * β i).testBit j = decide (β j = 1)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, j, h => by
    have hs : ∑ i ∈ range (m + 1), 2 ^ i * β i = 2 * ∑ i ∈ range m, 2 ^ i * β (i + 1) + β 0 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero, one_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs]
    have h0 := hβ 0
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      have : (2 * ∑ i ∈ range m, 2 ^ i * β (i + 1) + β 0) % 2 = β 0 := by omega
      rw [this]
    | succ j =>
      rw [Nat.testBit_succ, show (2 * ∑ i ∈ range m, 2 ^ i * β (i + 1) + β 0) / 2 = ∑ i ∈ range m, 2 ^ i * β (i + 1) by omega]
      exact testBit_sum (fun i => β (i + 1)) (fun i => hβ _) m j (by omega)
theorem bit_cand (c j : ℕ) (hj : j < 44) :
    ((bitNat y v (30720 + 44 * c + j) : ℕ) : Moulin.Fp) = (((candAt y v c).testBit j).toNat : Moulin.Fp) := by
  unfold candAt
  rw [testBit_sum (fun i => bitNat y v (30720 + 44 * c + i)) (fun i => by unfold bitNat; split_ifs <;> omega) 44 j hj]
  unfold bitNat; split_ifs <;> simp
theorem cand_lt (c : ℕ) : candAt y v c < 4 ^ 22 := by
  have : candAt y v c < 2 ^ 44 := by
    unfold candAt
    have h : ∀ m, ∑ i ∈ range m, 2 ^ i * bitNat y v (30720 + 44 * c + i) < 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have : bitNat y v (30720 + 44 * c + m) ≤ 1 := by unfold bitNat; split_ifs <;> omega
        nlinarith [pow_pos (by norm_num : (0 : ℕ) < 2) m]
    exact h 44
  calc candAt y v c < 2 ^ 44 := this
    _ = 4 ^ 22 := by norm_num
theorem seg_val (hR : Rooted y v) {c : ℕ} (hc : c < 6) (p : ℕ → Affine)
    (hp : ∀ i < 22, read v (p i) = read v (after (30720 + 44 * c) (bOf y) (2 * i + 1)) * read v (after (30720 + 44 * c) (bOf y) (2 * i)))
    {k : ℕ} (hk : k < 4 ^ 22) :
    lexLt (((⟨22, after (30720 + 44 * c) (bOf y), p⟩ : Num Affine).segments k).map (progEvalPair v)) =
      if candAt y v c < k then 1 else 0 := by
  rw [segments_eval, ← lexLt_digits 22 (candAt y v c) k (cand_lt c) hk]
  unfold Num.segments
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < 22 := by simpa using hi
  have hb : ∀ j < 44, read v (after (30720 + 44 * c) (bOf y) j) = (((candAt y v c).testBit j).toNat : Moulin.Fp) := fun j hj => by
    unfold after; rw [read_bOf hR (by omega), bit_cand c j hj]
  simp only
  rw [hp i hi', hb (2 * i) (by omega), hb (2 * i + 1) (by omega), onDigit_bits, onDigit_bits]
  congr 1 <;> split_ifs <;> rfl

theorem gate_val (hR : Rooted y v) {c : ℕ} (hc : c < 6) (p : ℕ → Affine)
    (hp : ∀ i < 22, read v (p i) = read v (after (30720 + 44 * c) (bOf y) (2 * i + 1)) * read v (after (30720 + 44 * c) (bOf y) (2 * i))) :
    gateLt v (after (30720 + 44 * c) (bOf y)) p = if candAt y v c < Moulin.P then 1 else 0 := by
  unfold gateLt
  rw [headD_lexLt _ (iterate_length 5 _ (by simp [Num.segments])), lexLt_iterate]
  exact seg_val hR hc p hp Up.P_lt
theorem cand_val (hR : Rooted y v) {c : ℕ} (hc : c < 6) (p : ℕ → Affine) :
    read v (Num.val ⟨22, after (30720 + 44 * c) (bOf y), p⟩) = (candAt y v c : Moulin.Fp) := by
  unfold Num.val candAt
  rw [read_sum]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [read_smul]
  unfold after
  rw [read_bOf hR (by simp at hj; omega)]
theorem qm_val (hR : Rooted y v) {k : ℕ} (hk : k < 1536) :
    read v (∑ j ∈ range 20, (2 : Moulin.Fp) ^ j • bOf y (20 * k + j)) = (qmNat y v k : Moulin.Fp) := by
  unfold qmNat
  rw [read_sum]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [read_smul, read_bOf hR (by simp at hj; omega)]
theorem x0_val (c : Moulin.Proof.Class) {s : ℕ → Affine} (hs : ∀ j, read v (s j) = ((flat (keyAt y v) j : ℤ) : Moulin.Fp)) :
    ((c.row.sc1 : Moulin.Fp) ^ 2)⁻¹ * gramV c.row (fun j => read v (s j)) 0 = testX c.row (keyAt y v) 0 := by
  rw [show (fun j => read v (s j)) = fun j => ((flat (keyAt y v) j : ℤ) : Moulin.Fp) from funext hs,
    gramV_key, if_pos (by norm_num)]
  unfold testX
  rw [if_pos rfl, ← smul_eq_mul, Up.gram_scaled c (keyAt y v) (Fin.ofNat 256 0)]
  rfl
theorem x1_val (c : Moulin.Proof.Class) {s : ℕ → Affine} (hs : ∀ j, read v (s j) = ((flat (keyAt y v) j : ℤ) : Moulin.Fp)) :
    ((List.range 127).map fun i => (((c.row.sc1 : Moulin.Fp) ^ 2)⁻¹ * gramV c.row (fun j => read v (s j)) (i + 1)) *
      (((c.row.sc1 : Moulin.Fp) ^ 2)⁻¹ * gramV c.row (fun j => read v (s j)) (i + 1))).sum = testX c.row (keyAt y v) 1 := by
  rw [show (fun j => read v (s j)) = fun j => ((flat (keyAt y v) j : ℤ) : Moulin.Fp) from funext hs,
    list_sum_range]
  unfold testX
  rw [if_neg one_ne_zero, Up.sides_eq]
  push_cast
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gramV_key, if_pos (by omega)]
  have hi : (Fin.ofNat 256 (i.val + 1) : Fin 256) = Fin.castLE (by decide) i.succ :=
    Fin.ext (by rw [Fin.val_ofNat]; simp [Nat.mod_eq_of_lt (show i.val + 1 < 256 by omega)])
  have hg : ((c.row.sc1 : Moulin.Fp) ^ 2)⁻¹ * ((Moulin.Proof.gram c.row (keyAt y v) (Fin.ofNat 256 (i.val + 1)) : ℤ) : Moulin.Fp) =
      ((gram' c.row (keyAt y v) (Fin.castLE (by decide) i.succ) : ℤ) : Moulin.Fp) := by
    rw [← smul_eq_mul, hi, Up.gram_scaled c (keyAt y v)]
  rw [hg, sq]

theorem flatten_singletons {α : Type} (f : ℕ → α) : ∀ L : List ℕ, (L.map fun i => [f i]).flatten = L.map f
  | [] => rfl
  | i :: L => by simp only [List.map_cons, List.flatten_cons, List.singleton_append, flatten_singletons f L]
theorem length_foldr_join' (Ys : ℕ → List (List Moulin.Fp)) (m : ℕ) (acc : List (List Moulin.Fp)) (ha : acc.length ≤ m) :
    ∀ L : List ℕ, (∀ i ∈ L, (Ys i).length ≤ m) → (L.foldr (fun i acc => joinFlights (Ys i) acc) acc).length ≤ m
  | [], _ => ha
  | i :: L, h => by
    rw [List.foldr_cons, length_joinFlights]
    exact max_le (h i (by simp)) (length_foldr_join' Ys m acc ha L fun j hj => h j (by simp [hj]))

theorem cut_fst (n : ℕ × ℕ) (x : Vals) (k : ℕ) : (cut n x k).1 = if k < n.1 then (x k).1 else 0 := rfl
theorem plain_fst (r : Row) (s : Pair) (k : ℕ) : (keyAndGram r s k).1 =
    if k < 2944 then (((if k < 2816 then flat s k else nth (Moulin.Proof.gram r s) (k - 2816) : ℤ)) : Moulin.Fp) else 0 := rfl
theorem val_mb (k : ℕ) : read v (below 21 (cell true) k) = if k < 21 then v true k else 0 := by
  unfold below; split_ifs <;> rfl
theorem val_om (k : ℕ) : read v (below 12 (after 21 (cell true)) k) = if k < 12 then v true (21 + k) else 0 := by
  unfold below; split_ifs <;> rfl
theorem val_qm (hR : Rooted y v) {s : ℕ → Affine} (tied : ℕ → Affine)
    (htied : ∀ i < 4352, read v (tied i) = read v (if i < 2816 then s i else
      ∑ j ∈ range 20, (2 : Moulin.Fp) ^ j • bOf y (20 * (i - 2816) + j))) (htied0 : ∀ i ≥ 4352, tied i = 0) (k : ℕ) :
    read v (after 2816 tied k) = nth (fun c : Fin 1536 => ((qmNat y v c : ℕ) : Moulin.Fp)) k := by
  unfold after
  by_cases hk : k < 1536
  · rw [htied (2816 + k) (by omega), if_neg (by omega), show 2816 + k - 2816 = k by omega, qm_val hR hk]
    simp only [nth, dif_pos hk]
  · rw [htied0 (2816 + k) (by omega)]
    simp only [nth, dif_neg hk]; rfl
theorem val_key (c : Moulin.Proof.Class) {s : ℕ → Affine} (hs' : ∀ j, read v (s j) = ((flat (keyAt y v) j : ℤ) : Moulin.Fp)) (tied gm : ℕ → Affine)
    (htied : ∀ i < 4352, read v (tied i) = read v (if i < 2816 then s i else
      ∑ j ∈ range 20, (2 : Moulin.Fp) ^ j • bOf y (20 * (i - 2816) + j)))
    (hgm : ∀ i, read v (gm i) = gramV c.row (fun j => read v (s j)) i) (k : ℕ) :
    read v (if k < 2816 then tied k else gm (k - 2816)) = (cut (2944, 0) (keyAndGram c.row (keyAt y v)) k).1 := by
  have hs : (fun j => read v (s j)) = fun j => ((flat (keyAt y v) j : ℤ) : Moulin.Fp) := funext hs'
  rw [cut_fst]
  by_cases hk : k < 2816
  · rw [if_pos hk, htied k (by omega), if_pos hk, hs', if_pos (by norm_num; omega), plain_fst, if_pos (by omega),
      if_pos hk]
  · rw [if_neg hk, hgm, hs, gramV_key]
    by_cases hk2 : k < 2944
    · rw [if_pos (by omega), if_pos (by norm_num; omega), plain_fst, if_pos hk2, if_neg hk]
      simp only [nth, dif_pos (show k - 2816 < 256 by omega)]
      rw [show (Fin.ofNat 256 (k - 2816) : Fin 256) = ⟨k - 2816, by omega⟩ from Fin.ext (by rw [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega))]
    · rw [if_neg (by omega), if_neg (by norm_num; omega)]

theorem val_bits (c : Moulin.Proof.Class) (hR : Rooted y v) (f : ℕ → ℕ) (hf : ∀ i < 2, f i < 6)
    (hlt : ∀ i < 2, candAt y v (f i) < Moulin.P) (p : ℕ → ℕ → Affine)
    (hp : ∀ i < 2, ∀ j < 22, read v (p i j) = read v (after (30720 + 44 * f i) (bOf y) (2 * j + 1)) *
      read v (after (30720 + 44 * f i) (bOf y) (2 * j)))
    (o : ℕ → Moulin.Fp) (ho : ∀ i < 2, o i = testX c.row (keyAt y v) i + (candAt y v (f i) : Moulin.Fp)) (bits : ℕ → Affine)
    (hbits : ∀ i < 2, read v (bits i) =
      lexLt (((⟨22, after (30720 + 44 * f i) (bOf y), p i⟩ : Num Affine).segments ((o i).val + 1)).map (progEvalPair v)) -
      lexLt (((⟨22, after (30720 + 44 * f i) (bOf y), p i⟩ : Num Affine).segments (o i - (capOf c.row i : Moulin.Fp)).val).map
        (progEvalPair v)) + (if (o i).val < capOf c.row i then 1 else 0))
    (hbits0 : ∀ i ≥ 2, bits i = 0) (k : ℕ) :
    read v (bits k) = nth ![((Moulin.Proof.bits c.row (keyAt y v)).1.toNat : Moulin.Fp), ((Moulin.Proof.bits c.row (keyAt y v)).2.toNat : Moulin.Fp)] k := by
  by_cases hk : k < 2
  · have hP := Up.P_lt
    have h1 := ZMod.val_lt (o k)
    have h2 := ZMod.val_lt (o k - (capOf c.row k : Moulin.Fp))
    rw [hbits k hk, seg_val hR (hf k hk) (p k) (hp k hk) (by omega), seg_val hR (hf k hk) (p k) (hp k hk) (by omega)]
    have hcap : capOf c.row k < Moulin.P := by
      have := Up.caps_lt c; unfold capOf; split_ifs <;> omega
    have key := at_most (testX c.row (keyAt y v) k) (candAt y v (f k) : Moulin.Fp) (capOf c.row k) hcap
    rw [ZMod.val_cast_of_lt (hlt k hk)] at key
    rw [ho k hk, key]
    interval_cases k
    · simp [Moulin.Proof.bits, testX, capOf, nth]; split_ifs with h <;> simp [h]
    · simp [Moulin.Proof.bits, testX, capOf, nth]; split_ifs with h <;> simp [h]
  · rw [hbits0 k (by omega)]
    simp only [nth, dif_neg hk]; rfl

theorem sem_trits (n : ℕ) (a : ℕ → Affine) : (trits n a).Sem v fun ys P t => ∃ l, ∃ cu : ℕ → Moulin.Fp, ys = [l, (List.range n).map cu] ∧
    (∀ i < n, cu i ≠ 0) ∧ (P ↔ ∀ i < n, cu i = read v (a i) * (read v (a i) * read v (a i))) ∧
    (P → ∀ i < n, read v (t i) = tritOf (read v (a i))) ∧ ∀ i ≥ n, t i = 0 := by
  unfold trits
  refine Program.Sem.bind (sem_times fun sq l X hX hl hsq h0 => ?_)
  refine Program.Sem.bind (sem_tell fun cu X' hX' h0' => ?_)
  refine Program.Sem.bind (sem_need fun hne => ?_)
  have e : X' ↔ ∀ i < n, cu i = read v (a i) * (read v (a i) * read v (a i)) := by
    rw [hX']
    refine forall₂_congr fun i hi => ?_
    simp only [Relation.truth, claimAt, onPoints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hsq i hi]
    rw [show read v ((0 : ℕ → Affine) i) = 0 from rfl, add_zero]
  refine ⟨l, cu, by simp, hne, by simp [hX, e], fun hP i hi => ?_, fun i hi => if_neg (by omega)⟩
  have hc := e.1 (by simpa [hX] using hP) i hi
  unfold below
  rw [if_pos hi]
  show (omega - omega ^ 2)⁻¹ * ((cubeRoot (cu i))⁻¹ * read v (a i) - (cubeRoot (cu i))⁻¹ ^ 2 * read v (sq i)) = _
  rw [hsq i hi, hc, tritOf]
def Keyed (c : Moulin.Proof.Class) (y : Vals) (v : Dealt) (ys : List (List Moulin.Fp)) (P : Prop) (z : (ℕ → Affine) × (ℕ → Affine) × Affine) : Prop :=
  ∃ (s : ℕ → Affine) (l : List Moulin.Fp) (cu : ℕ → Moulin.Fp) (rest : List (List Moulin.Fp)), ys = l :: (List.range 5632).map cu :: rest ∧ rest.length = 2 ∧
    (∀ i < 5632, cu i ≠ 0) ∧ (P ↔ ∀ i < 5632, cu i = v true (33 + i) * (v true (33 + i) * v true (33 + i))) ∧
    (P → ∀ j, read v (s j) = ((flat (keyAt y v) j : ℤ) : Moulin.Fp)) ∧
    (∀ i < 4352, read v (z.1 i) = read v (if i < 2816 then s i else ∑ j ∈ range 20, (2 : Moulin.Fp) ^ j • bOf y (20 * (i - 2816) + j))) ∧
    (∀ i ≥ 4352, z.1 i = 0) ∧ (∀ i, read v (z.2.1 i) = gramV c.row (fun j => read v (s j)) i) ∧
    read v z.2.2 = ((List.range 127).map fun i => (((c.row.sc1 : Moulin.Fp) ^ 2)⁻¹ * gramV c.row (fun j => read v (s j)) (i + 1)) *
      (((c.row.sc1 : Moulin.Fp) ^ 2)⁻¹ * gramV c.row (fun j => read v (s j)) (i + 1))).sum
attribute [local irreducible] trits in
theorem sem_keyed (c : Moulin.Proof.Class) (y : Vals) (v : Dealt) : ((trits 5632 (after 33 (cell true))).bind fun t =>
    (maskedOpen true 4352 [] fun i => if i < 2816 then (3 : Moulin.Fp) • t (2 * i) + t (2 * i + 1) else
      ∑ j ∈ range 20, (2 : Moulin.Fp) ^ j • bOf y (20 * (i - 2816) + j)).par (gram c.row fun i => (3 : Moulin.Fp) • t (2 * i) + t (2 * i + 1))).Sem v
    (Keyed c y v) := by
  refine Program.Sem.bind ((sem_trits 5632 _).mono fun ys P P' t hP ht => ?_)
  obtain ⟨l, cu, rfl, hne, hcu, hval, h0⟩ := ht
  refine (Program.Sem.par
    (sem_masked (last := fun ys X (w : ℕ → Affine) => X ∧ ys.map List.length = [4352] ∧
      (∀ i < 4352, read v (w i) = read v (if i < 2816 then (3 : Moulin.Fp) • t (2 * i) + t (2 * i + 1) else
        ∑ j ∈ range 20, (2 : Moulin.Fp) ^ j • bOf y (20 * (i - 2816) + j))) ∧ ∀ i ≥ 4352, w i = 0)
      fun w ys X hX hl ht h0 => ⟨hX, by simp [hl], fun i hi => (ht i hi).trans (by
        simp only [Relation.truth, claimAt, onPoints, List.map_nil, List.sum_nil, zero_add]), h0⟩)
    (sem_gram c.row _)).mono fun ys Q Q' z hQ hz => ?_
  obtain ⟨ys₁, ys₂, P₁, P₂, rfl, hP12, ⟨hX1, hl1, htied, htied0⟩, hl3, hP3, hgm, hx1⟩ := hz
  have hQ' : Q' := hQ.1 (hP12.2 ⟨hX1, hP3⟩)
  have hlen1 : ys₁.length = 1 := by simpa using congrArg List.length hl1
  have hlen3 : ys₂.length = 2 := by simpa using congrArg List.length hl3
  refine ⟨fun i => (3 : Moulin.Fp) • t (2 * i) + t (2 * i + 1), l, cu, joinFlights ys₁ ys₂, rfl,
    by rw [length_joinFlights, hlen1, hlen3]; rfl, hne, ?_, fun hp => ?_, htied, htied0, hgm, hx1⟩
  · rw [← hP, hcu]; exact ⟨fun h => h.2, fun h => ⟨hQ', h⟩⟩
  · have hp' := hP.2 hp.2
    refine read_key (fun j hj => ⟨?_, hval hp' j hj⟩) h0
    exact left_ne_zero_of_mul ((hcu.1 hp' j hj) ▸ hne j hj)

attribute [local irreducible] Num.less keyTest trits in
theorem semMake (c : Moulin.Proof.Class) (y : Vals) (v : Dealt) :
    (keygenProgram c.row (cell true) (signsOf y)).Sem v fun ys P out => (∀ τ, out.revealed τ = none) ∧
      (Rooted y v → (P ↔ CondMake c.row y v (gatesShown ys) (testShown ys)) ∧
        (P → ∀ X k, read v (out.shared X k) = withSpare 2968 (spareOf 10147 3024 v) (idealVal c.row y v) X k)) := by
  unfold keygenProgram
  refine Program.Sem.bind ((Program.Sem.par (sem_keyed c y v)
      (sem_all (l := fun cc ys P (z : (ℕ → Affine) × Moulin.Fp) => ys.map List.length = [22, 21, 10, 5, 2, 1, 1] ∧
        ys.getD 6 [] = [z.2] ∧ (z.2 = 0 ∨ z.2 = 1) ∧ (∀ i < 22, read v (z.1 i) =
          read v (after (30720 + 44 * cc) (bOf y) (2 * i + 1)) * read v (after (30720 + 44 * cc) (bOf y) (2 * i))) ∧
        (∀ i ≥ 22, z.1 i = 0) ∧ (P ↔ z.2 = gateLt v (after (30720 + 44 * cc) (bOf y)) z.1))
        fun cc _ => sem_gate _)).mono fun ys P P' z hP hz => ?_)
  obtain ⟨⟨tied, gm, x1⟩, gates⟩ := z
  obtain ⟨ys₁, ys₄, P₁, P₄, rfl, hP12, ⟨s, l, cu, rest₁, rfl, hlen1, hcu0, hcu, hs, htied, htied0, hgm, hx1⟩,
    Ys, Ps, rfl, hPs, hgates, hgates0⟩ := hz
  refine Program.Sem.bind (sem_need fun hneed => ?_)
  refine Program.Sem.bind ((sem_keyTest c.row _ _ ?_).mono fun ys3 P3 P3' bits hP3' hkt => ?_)
  · intro i; rfl
  obtain ⟨o, ⟨rest, rfl⟩, hPo, hbits, hbits0⟩ := hkt
  refine ⟨fun _ => rfl, fun hR => ?_⟩
  set F := (List.filter (fun c => decide ((gates c).2 = 1)) (List.range 6)) with hF
  have hF6 : ∀ i, F.getD i 0 < 6 := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases e : F[i]? with
    | none => simp
    | some c => simpa using (List.mem_filter.1 (List.mem_of_getElem? e)).1
  set YS := joinFlights (l :: (List.range 5632).map cu :: rest₁) (joinAll Ys 6) with hYS
  have hG : (joinAll Ys 6).getD 6 [] = (List.range 6).map fun i => (gates i).2 := by
    rw [getD_joinAll, List.map_congr_left (fun i hi => (hgates i (List.mem_range.1 hi)).2.1)]
    exact flatten_singletons (fun i => (gates i).2) _
  have hYS6 : YS.getD 6 [] = (List.range 6).map fun i => (gates i).2 := by
    rw [hYS, getD_joinFlights, hG, List.getD_eq_default _ _ (by simp only [List.length_cons]; omega)]
    simp
  have hGle : (joinAll Ys 6).length ≤ 7 := length_foldr_join' Ys 7 [] (by simp) _ fun i hi => by
    have := congrArg List.length (hgates i (List.mem_range.1 hi)).1
    simp only [List.length_map] at this; simp [this]
  have hYSlen : YS.length = 7 := by
    have hne : YS.getD 6 [] ≠ [] := by rw [hYS6]; simp
    have h7 : 6 < YS.length := by
      by_contra h; exact hne (List.getD_eq_default _ _ (by omega))
    have : YS.length ≤ 7 := by rw [hYS, length_joinFlights]; simp only [List.length_cons]; omega
    omega
  set T : List (List Moulin.Fp) := [] ++ ([o 0, o 1] :: rest ++ []) with hT
  have hgS : ∀ cc < 6, gatesShown (YS ++ T) cc = (gates cc).2 := fun cc hcc => by
    unfold gatesShown
    rw [if_pos hcc, List.getD_append _ _ _ _ (by omega), hYS6, List.getD_eq_getElem?_getD]
    simp [hcc]
  have hcS : ∀ j < 5632, gatesShown (YS ++ T) (6 + j) = cu j := fun j hj => by
    unfold gatesShown
    rw [if_neg (by omega), List.getD_append _ _ _ _ (by omega), hYS, getD_joinFlights, Nat.add_sub_cancel_left]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [List.getD_append _ _ _ _ (by rw [List.length_map, List.length_range]; exact hj), List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hj]
    rfl
  have htS : ∀ i < 2, testShown (YS ++ T) i = o i := fun i hi => by
    unfold testShown
    rw [List.getD_append_right _ _ _ _ (by omega), hYSlen, hT]
    interval_cases i <;> simp
  have hfound : foundOf (gatesShown (YS ++ T)) = F := by
    unfold foundOf
    rw [hF]
    exact List.filter_congr fun cc hcc => by rw [hgS cc (List.mem_range.1 hcc)]
  have hcand : ∀ i < 2, read v ((⟨22, after (30720 + 44 * F.getD i 0) fun i => bit (signsOf y i),
      (gates (F.getD i 0)).1⟩ : Num Affine).val) = (candAt y v (F.getD i 0) : Moulin.Fp) := fun i _ => cand_val hR (hF6 i) _
  have hx (h1 : P₁) : ∀ i < 2, read v (if i = 0 then ((c.row.sc1 : Moulin.Fp) ^ 2)⁻¹ • gm 0 else x1) = testX c.row (keyAt y v) i :=
    fun i hi => by
      split_ifs with h0
      · subst h0; rw [read_smul, hgm 0]; exact x0_val c (hs h1)
      · have : i = 1 := by omega
        subst this; rw [hx1]; exact x1_val c (hs h1)
  have hPo' (h1 : P₁) : P3 ↔ ∀ i < 2, o i = testX c.row (keyAt y v) i + (candAt y v (F.getD i 0) : Moulin.Fp) := by
    rw [hPo]
    refine forall₂_congr fun i hi => ?_
    rw [hx h1 i hi]
    exact Iff.of_eq (congrArg (fun z => o i = testX c.row (keyAt y v) i + z) (hcand i hi))
  have hgate : ∀ cc < 6, (Ps cc ↔ (gates cc).2 = if candAt y v cc < Moulin.P then 1 else 0) := fun cc hcc => by
    rw [(hgates cc hcc).2.2.2.2.2, gate_val hR hcc _ (hgates cc hcc).2.2.2.1]
  have hPt : ((True ∧ P3') ∧ True) ∧ P' ↔ P3 ∧ (∀ cc < 6, Ps cc) ∧ P₁ := by
    rw [← hP3', ← hP, hP12, hPs]
    exact ⟨fun h => ⟨h.1.1.2, h.2.2, h.2.1⟩, fun h => ⟨⟨⟨trivial, h.1⟩, trivial⟩, h.2.2, h.2.1⟩⟩
  refine ⟨?_, fun hPtot X k => ?_⟩
  · rw [hPt]; unfold CondMake; rw [hfound]
    constructor
    · rintro ⟨h3, h6, h1⟩
      exact ⟨fun cc hcc => by rw [hgS cc hcc]; exact (hgate cc hcc).1 (h6 cc hcc),
        fun _ i hi => by rw [htS i hi]; exact ((hPo' h1).1 h3) i hi,
        fun j hj => by rw [hcS j hj]; exact ⟨hcu0 j hj, hcu.1 h1 j hj⟩⟩
    · rintro ⟨h6, h3, hc⟩
      have h1 : P₁ := hcu.2 fun j hj => by rw [← hcS j hj]; exact (hc j hj).2
      exact ⟨(hPo' h1).2 fun i hi => by rw [← htS i hi]; exact h3 hneed i hi,
        fun cc hcc => (hgate cc hcc).2 (by rw [← hgS cc hcc]; exact h6 cc hcc), h1⟩
  · obtain ⟨h3, h6, h1⟩ := hPt.1 hPtot
    cases X with
    | key => exact val_key c (hs h1) tied gm htied hgm k
    | quotient => exact val_qm hR tied htied htied0 k
    | testBits =>
      have hmem : ∀ i < 2, F.getD i 0 ∈ F := fun i hi => by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have hlt : ∀ i < 2, candAt y v (F.getD i 0) < Moulin.P := fun i hi => by
        have e1 : (gates (F.getD i 0)).2 = 1 := by simpa using (List.mem_filter.1 (hmem i hi)).2
        have e2 := (hgate (F.getD i 0) (hF6 i)).1 (h6 _ (hF6 i))
        rw [e1] at e2
        by_contra h
        rw [if_neg h] at e2
        exact one_ne_zero e2
      exact val_bits c hR (fun i => F.getD i 0) (fun i _ => hF6 i) hlt (fun i => (gates (F.getD i 0)).1)
        (fun i _ => (hgates (F.getD i 0) (hF6 i)).2.2.2.1) o ((hPo' h1).1 h3) bits hbits hbits0 k
    | tieMask => exact val_mb k
    | seedCoin => exact val_om k
    | macKeys =>
      show read v (below 2968 (after 10147 (cell true)) k) = below 2968 (spareOf 10147 3024 v) k
      unfold spareOf below
      split_ifs <;> first | rfl | omega
    | tagTest =>
      show read v (below 56 (after 13115 (cell true)) k) = below 3024 (fun i => v true (10147 + i)) (2968 + k)
      unfold below
      split_ifs
      · exact congrArg (v true) (show 13115 + k = 10147 + (2968 + k) by omega)
      all_goals first | rfl | omega
    | _ => rfl
end MoulinHelped.Adaptive
