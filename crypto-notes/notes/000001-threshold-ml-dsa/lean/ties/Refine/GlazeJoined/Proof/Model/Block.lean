import Refine.GlazeJoined.Proof.Model.Laws
import Glaze.Centred.Game.Figures.Main
/-! # The laws and the offsets of a block -/
noncomputable section
namespace Refine.GlazeJoined.Model
open Classical Finset
open _root_.Glaze.Game.Joined (Kind Form spot Line Spoken valueAt IsLeaf IsLater Spot)
open _root_.Glaze.Game (lowEnd highEnd)
open Glaze (F)
open Glaze.Argument (eval)

/-- The model reads the ends of the shells as roundings of quantiles, and the text reads them from the tables. This is the difference. -/
def gap (t : Spoken) : Glaze.Game.Joined.Law → Form .block :=
  let shell (i : ℕ) : Form .block := let d : Form .block := (t.bits (Fin.ofNat _ (17 + i))).toNat
    d + (1 - 2 * d) * Glaze.Game.Joined.entry (620 + i)
  fun | .ends false => ∑ i ∈ range 63, (lowEnd i - low[i]! : ℤ) * shell i | .ends true => ∑ i ∈ range 63, (high[i]! - highEnd i : ℤ) * shell i | _ => 0
theorem low_eq : Refine.GlazeJoined.low = Glaze.Game.lowTable := by unfold Refine.GlazeJoined.low glaze.tables.LOW; decide +kernel
theorem high_eq : Refine.GlazeJoined.high = Glaze.Game.highTable := by unfold Refine.GlazeJoined.high glaze.tables.HIGH; decide +kernel
/-- The gap is zero, by the model's own theorem on the tables. -/
theorem gap_zero (t : Glaze.Game.Joined.Spoken) (l) : gap t l = 0 := by
  have hl : ∀ i ∈ range 63, (lowEnd i - (Refine.GlazeJoined.low[i]! : ℕ) : ℤ) = 0 := fun i hi => by
    rw [(Glaze.Game.tables i (mem_range.1 hi)).1, low_eq, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; simp
  have hh : ∀ i ∈ range 63, ((Refine.GlazeJoined.high[i]! : ℕ) - highEnd i : ℤ) = 0 := fun i hi => by
    rw [(Glaze.Game.tables i (mem_range.1 hi)).2, high_eq, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; simp
  cases l with
  | ends b => cases b <;> simp only [gap] <;> refine sum_eq_zero fun i hi => ?_
              · rw [hl i hi]; simp
              · rw [hh i hi]; simp
  | _ => rfl
theorem pairs_nodup : narrow.pairs.Nodup := by decide +kernel
abbrev φ := formL .block narrow.pairs
theorem ent {p : ℕ} (h : p < 833) : φ (entry p) = at' .block p := form_entry _ _ h
theorem sqr {p : ℕ} (h : p / 17 < 8 ∨ 16 ≤ p / 17 ∧ p / 17 ≤ 31 ∨ 35 ≤ p / 17 ∧ p / 17 < 49) : φ (times p p) = at' .block p ^ 2 := by
  rw [sq]
  refine form_times _ _ pairs_nodup rfl ?_
  have : ∀ r < 49, r < 8 ∨ 16 ≤ r ∧ r ≤ 31 ∨ 35 ≤ r ∧ r < 49 → (r, r) ∈ narrow.pairs := by decide +kernel
  exact this _ (by omega) h
theorem prd {p p' : ℕ} (h : p < 136) (e : p' = 136 + p) : φ (times p p') = at' .block p * at' .block p' := by
  refine form_times _ _ pairs_nodup (by omega) ?_
  have : ∀ r < 8, (r, r + 8) ∈ narrow.pairs := by decide +kernel
  rw [show p' / 17 = p / 17 + 8 by omega]; exact this _ (by omega)
theorem cst (a : F) : φ (const a) = MvPolynomial.C a := form_const _ _ a
theorem back_eq (i : ℕ) (δ : ZMod 32) : (i + 32 - δ.val) % 32 = ((i : ZMod 32) - δ).val := by
  have := δ.val_lt
  rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]

variable {L : Line} {t : Spoken} {s : Input} {G : List ℤ} {m : Sent} (h : Says L t s G m)
include h
theorem block_laws : List.Forall₂ (fun g l => form .block narrow.pairs g = l.form L t + gap t l) (laws narrow s G m) order := by
  set β : ℕ → Form .block := fun i => let d : Form .block := (t.bits (Fin.ofNat _ i)).toNat; d + (1 - 2 * d) * at' .block (603 + i) with hβ
  have bit (i : ℕ) (hi : i < 215) : φ (const (m.flips[i]! : ℕ) + (1 - 2 * ((m.flips[i]! : ℕ) : F)) • entry (narrow.bits + i)) = β i := by
    have e : m.flips[i]! = (t.bits (Fin.ofNat _ i)).toNat := by
      have := ofFn_get (fun i => (t.bits i).toNat) (Fin.ofNat 215 i)
      rwa [← h.flips, show (Fin.ofNat 215 i).val = i from Nat.mod_eq_of_lt hi] at this
    rw [map_add, map_smul, cst, ent (p := narrow.bits + i) (show 603 + i < 833 by omega), e, MvPolynomial.smul_eq_C_mul]; simp [hβ, map_ofNat]; exact .inl rfl
  have rng (first n : ℕ) (R : ℕ) (R' : ℤ) (hR : R' = R) (hn : first + n ≤ 215) := form_ranged (κ := .block) (pairs := narrow.pairs)
    (fun i => const (m.flips[i]! : ℕ) + (1 - 2 * ((m.flips[i]! : ℕ) : F)) • entry (narrow.bits + i)) β first n R R' hR fun i hi => bit _ (by omega)
  have all (first n : ℕ) (hn : first + n ≤ 215) := rng first n (2 ^ n - 1) (2 ^ n - 1) (by rw [Nat.cast_pred (by positivity)]; simp) hn
  have on (M : List ℤ) (r : ℕ) (O : Fin 257 → ℤ) (hO : ∀ l : Fin 257, M[257 * r + l.val]! = O l) :
      φ (∑ i ∈ range 257, ((M[257 * r + i]! : ℤ) : F) • entry (272 + i)) = ∑ l : Fin 257, O l * at' .block (272 + l) := by
    rw [map_sum, sum_range]
    exact sum_congr rfl fun l _ => by rw [map_smul, ent (by omega), hO, smul_int]
  have shells (n k : ℕ) (hk : k + n ≤ 63) (w : ℕ → F) : φ (∑ i ∈ range n, w i • (const (m.flips[17 + (k + i)]! : ℕ) +
      (1 - 2 * ((m.flips[17 + (k + i)]! : ℕ) : F)) • entry (narrow.bits + (17 + (k + i))))) = ∑ i ∈ range n, w i • β (17 + (k + i)) := by
    rw [map_sum]; exact sum_congr rfl fun i hi => by have := mem_range.1 hi; rw [map_smul, bit _ (by omega)]
  have cc (x : F) := eval_c s.c _ h.c x
  have ff (x : F) : φ (∑ k ∈ range 256, x ^ k • ∑ i ∈ range 257, ((s.rotation[257 * k + i]! : ℤ) : F) • entry (272 + i)) =
      valueAt (fun k : Fin 256 => ∑ l, t.shown.O k.castSucc l * at' .block (272 + l.val)) x := by
    rw [map_sum, valueAt, sum_range]
    exact sum_congr rfl fun k _ => by rw [map_smul, on _ k _ (h.rotation k.castSucc)]
  obtain ⟨hr, hN⟩ := h.row; obtain ⟨ht, ho, hl⟩ := h.values
  unfold laws order
  simp only [← formL_apply]
  refine List.rel_append (List.rel_append (List.rel_append (List.rel_append (List.rel_append (List.rel_append
    (rel_range 215 _ _ fun i => ?_) ?_) (rel_range 128 _ _ fun j => ?_)) ?_) (rel_ofFn 4 _ _ fun j => ?_)) (rel_ofFn 4 _ _ fun j => ?_))
    (rel_range 70 _ _ fun j => ?_)
  · have := i.isLt
    rw [map_sub, ent (p := narrow.bits + i) (show 603 + i.val < 833 by omega), sqr (p := narrow.bits + i) (by right; right; show 35 ≤ (603 + i.val) / 17 ∧ (603 + i.val) / 17 < 49; omega)]
    exact (add_zero _).symm
  · refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))))
    · rw [map_sub, map_add, all 0 17 (by omega), cst, map_sum, sum_range, sum_congr rfl fun (i : Fin 257) _ => sqr (p := 272 + i.val) (by omega)]
      simp [Glaze.Game.Joined.Law.form, gap, hβ, map_ofNat]; norm_num
    · have := shells 63 0 (by omega) 1
      simp only [Pi.one_apply, one_smul, zero_add] at this
      rw [map_sub, this, cst]; simp [Glaze.Game.Joined.Law.form, gap, hβ]
    · have := shells 32 31 (by omega) 1
      simp only [Pi.one_apply, one_smul] at this
      rw [map_sub, this, ent (by omega)]; simp [Glaze.Game.Joined.Law.form, gap, hβ]
    · have := shells 31 0 (by omega) fun i => ((i + 32 - s.shifts.1) % 32 : ℕ)
      simp only [zero_add] at this
      rw [map_sub, map_add, this, map_smul, ent (by omega), ent (by omega), h.shifts]
      simp only [back_eq, MvPolynomial.smul_eq_C_mul, map_natCast]; simp [Glaze.Game.Joined.Law.form, gap, hβ]
    · rw [map_sub, shells 32 31 (by omega) fun i => ((i + 32 - s.shifts.2) % 32 : ℕ), prd (by omega) (by omega), h.shifts]
      simp only [back_eq, MvPolynomial.smul_eq_C_mul, map_natCast]; simp [Glaze.Game.Joined.Law.form, gap, hβ]
    · have := shells 63 0 (by omega) fun i => (low[i]! : ℕ)
      simp only [zero_add] at this
      rw [map_sub, map_sub, this, all 80 13 (by omega), ent (by omega)]
      simp only [MvPolynomial.smul_eq_C_mul, map_natCast, Glaze.Game.Joined.Law.form, gap, hβ, Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib, ← add_assoc]; ring
    · have := shells 63 0 (by omega) fun i => (high[i]! : ℕ)
      simp only [zero_add] at this
      rw [map_sub, map_sub, this, all 93 13 (by omega), ent (by omega)]
      simp only [MvPolynomial.smul_eq_C_mul, map_natCast, Glaze.Game.Joined.Law.form, gap, hβ, Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib, ← add_assoc]; ring
    · rw [map_sub, map_add, map_add, all 106 17 (by omega), cst, sqr (by omega), map_sum, sum_range,
        sum_congr rfl fun (j : Fin 128) _ => by rw [map_smul, sqr (p := j.val) (by omega), cc, cc], hr]
      simp [Glaze.Game.Joined.Law.form, gap, hβ, zeta_eq]
    · rw [map_sub, map_sub, all 106 17 (by omega), all 123 17 (by omega), map_smul, ent (by omega), MvPolynomial.smul_eq_C_mul]
      simp [Glaze.Game.Joined.Law.form, gap, hβ, map_ofNat]
  · rw [map_sub, map_smul, map_add, map_smul, map_smul, ff, ff, cc, cc, ent (by omega)]
    exact (add_zero _).symm
  · refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
    · rw [map_sub, ent (by omega), on _ 256 _ (h.rotation (Fin.last _))]; exact (add_zero _).symm
    · rw [map_add, map_sub, map_sub, map_add, all 162 20 (by omega), cst, prd (by omega) (by omega), map_smul, ent (by omega), map_sum,
        sum_congr rfl fun j hj => prd (p := j) (by have := mem_range.1 hj; omega) rfl, MvPolynomial.smul_eq_C_mul]
      simp only [Glaze.Game.Joined.Law.form, gap, hβ, map_pow, map_ofNat, add_zero]
    · rw [map_add, map_sub, ent (by omega), cst, rng 140 22 _ (2 * L.N₁) (by rw [hr]; simp only; omega) (by omega), hr]
      simp [Glaze.Game.Joined.Law.form, gap, hβ]
    · have : 0 ≤ L.slack := by unfold Line.slack; positivity
      rw [map_add, map_sub, map_add, map_add, map_sub, ent (by omega), cst, cst, map_smul, map_smul, prd (by omega) (by omega), sqr (by omega),
        rng 182 33 _ (2 * L.slack) (by rw [hr]; simp only; omega) (by omega), hr, smul_int, smul_int, ho, h.attempt]
      simp [Glaze.Game.Joined.Law.form, gap, hβ]; ring
  · rw [map_sub, map_add, ent (by omega), cst, map_sum, sum_range, hl, h.lambda,
      sum_congr rfl fun (p : Fin 4) _ => by rw [map_smul, ent (by omega), ofFn_get]]
    exact (add_zero _).symm
  · rw [map_sub, map_add, ent (by omega), cst, map_sum, sum_range, ht, h.upsilon,
      sum_congr rfl fun (p : Fin 128) _ => by rw [map_smul, ent (by omega), ofFn_get, ofFn_getD]]
    exact (add_zero _).symm
  · rw [map_sub, map_add, ent (by omega), cst, on _ _ _ (h.matrix j), h.z, ofFn_get, map_intCast]
    exact (add_zero _).symm

omit h in
theorem placed_at (x : List (ℕ × F)) (hn : (x.map (·.1)).Nodup) (p : ℕ) : (∀ y ∈ x, y.1 = p → placed x p = y.2) ∧ (p ∉ x.map (·.1) → placed x p = 0) := by
  induction x using List.reverseRecOn with
  | nil => simp [placed]
  | append_singleton x z ih =>
    rw [List.map_append, List.nodup_append] at hn
    have e : placed (x ++ [z]) = Function.update (placed x) z.1 z.2 := by simp [placed]
    obtain ⟨a, b⟩ := ih hn.1
    refine ⟨fun y hy q => ?_, fun q => ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      · rw [e, Function.update_of_ne, a y hy q]
        exact q ▸ hn.2.2 _ (List.mem_map_of_mem hy) _ (by simp)
      · rw [e, ← q, List.mem_singleton.1 hy, Function.update_self]
    · rw [List.map_append, List.mem_append, not_or] at q
      rw [e, Function.update_of_ne (by simpa using q.2), b q.1]
theorem block_offsets (p : ℕ) (hp : p < 833) : m.offsets p = Glaze.Game.Joined.offset (κ := .block) t (spot p) := by
  have num : (spot p : Spot .block).number = p := by
    show 17 * (p / 17 % 49) + p % 17 = p
    omega
  have ml : m.masked.length = 70 := by rw [h.masked, List.length_ofFn]
  have keys : (leafPlaces.zip m.leaf ++ (List.range' 533 m.masked.length).zip m.masked ++ laterPlaces.zip m.later).map (·.1) =
      leafPlaces ++ List.range' 533 70 ++ laterPlaces := by
    rw [List.map_append, List.map_append, List.map_fst_zip (by rw [h.leaf.1]; decide +kernel), List.map_fst_zip (by simp),
      List.map_fst_zip (by rw [h.later.1]; decide +kernel), ml]
  obtain ⟨a, b⟩ := placed_at _ (by rw [keys]; decide +kernel) p
  have pick {l : List ℕ} {v : List F} (e : l.length = v.length) (hm : p ∈ l) : ∃ y ∈ l.zip v, y.1 = p := by
    rw [← List.map_fst_zip e.le] at hm; simpa using hm
  have m1 : p ∈ leafPlaces ↔ IsLeaf (spot p) := by simp only [IsLeaf, num, leafPlaces, List.mem_append, List.mem_range'_1, List.mem_cons]; simp; omega
  have m2 : p ∈ laterPlaces ↔ IsLater (spot p) := by simp only [IsLater, num, laterPlaces, List.mem_append, List.mem_range'_1, List.mem_cons]; simp; omega
  unfold Sent.offsets Glaze.Game.Joined.offset
  simp only [num]
  split_ifs with h1 h2 h3
  · obtain ⟨y, hy, rfl⟩ := pick (v := m.leaf) (by rw [h.leaf.1]; decide +kernel) (m1.2 h1)
    rw [a y (by simp [hy]) rfl, h.leaf.2 y hy]
  · obtain ⟨y, hy, rfl⟩ := pick (v := m.later) (by rw [h.later.1]; decide +kernel) (m2.2 h2)
    rw [a y (by simp [hy]) rfl, h.later.2 y hy]
  · refine a (p, _) (List.mem_append_left _ (List.mem_append_right _ ?_)) rfl
    rw [ml, h.masked, List.mem_iff_getElem]
    refine ⟨p - 533, by simp; omega, ?_⟩
    rw [List.getElem_zip, List.getElem_range', List.getElem_ofFn]
    exact Prod.ext (by simp only; omega) (congrArg t.y (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm))
  · refine b ?_
    rw [keys, List.mem_append, List.mem_append, m1, m2, List.mem_range'_1]
    tauto

omit h in
theorem laws' : Laws := ⟨fun _ _ _ _ _ h => ⟨by simpa only [gap_zero, add_zero] using block_laws h, block_offsets h⟩, key_laws⟩

end Refine.GlazeJoined.Model
