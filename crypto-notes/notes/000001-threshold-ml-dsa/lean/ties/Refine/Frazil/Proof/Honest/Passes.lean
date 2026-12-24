import Refine.Frazil.Proof.Honest.KeyValues
/-! # A run of key generation that passes -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Keygen
open Refine.SeedEngine hiding Fp
open frazil.profile (Profile)
open seed_engine.run (Run)
open seed_engine.program (Wire Public)
open seed_engine.store (Data)
open Common (Bytes Pair)
open Refine.SeedEngine.Large (P Fp)
open Clearly

namespace Passing
/-! ## Levels -/
def vals (T : Level) : List Fp := T.forms.map fun x => x.1 * x.2.1 + x.2.2
/-- T holds the rows after n levels, with w nodes each. -/
def Grown (w n : ℕ) (rows : List (List Node)) (T : Level) : Prop := T = ⟨w, rows.map (settle n)⟩ ∧ ∀ row ∈ rows, (settle n row).length = w
theorem settle_succ (n : ℕ) : ∀ v, settle (n + 1) v = settle 1 (settle n v) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun v => ih _
theorem Grown.take {w n rows T} (h : Grown w n rows T) : Grown ((w + 1) / 2) (n + 1) rows (T.take (vals T)) := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨?_, fun row hr => by rw [settle_succ, ← h row hr]; simp [settle, joinedOf]⟩
  have := Keygen.Proof.compares_holds.1 ⟨w, rows.map (settle n)⟩ fun row hr => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr; exact h x hx
  show Level.mk _ _ = _
  congr 1
  refine this.trans ?_
  rw [List.map_map]
  exact List.map_congr_left fun x _ => (settle_succ n x).symm
theorem Grown.last {n rows T} (h : Grown 2 n rows T) : vals T = rows.flatMap fun row => (settle (n + 1) row).map (·.1) := by
  obtain ⟨rfl, h⟩ := h
  simp only [vals, Level.forms, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun row hr => ?_
  rw [settle_succ]
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 (h row hr)
  simp [e, settle, formsOf, joinedOf]
theorem fold_add {ι : Type} (f : ι → List Fp) (g : ι → ℕ) (l : List ι) : ∀ T : Level,
    l.foldl (fun T i => T.add (f i) (g i)) T = ⟨T.width, T.rows ++ l.map fun i => leaves T.width (f i) (g i)⟩ := by
  induction l with
  | nil => simp
  | cons i l ih => intro T; rw [List.foldl_cons, ih]; simp [Level.add]
theorem valueOf_eq {c : Run} {a : Factors} {T : Level} (h : points c a.val[0] = T.forms.map (·.1) ∧ points c a.val[1] = T.forms.map (·.2.1) ∧
    points c a.val[2] = T.forms.map (·.2.2)) : valueOf c a = vals T := by
  rw [valueOf, h.1, h.2.1, h.2.2, vals]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < T.forms.length := by simpa using h2
  simp [this]

/-! ## Bits -/
def IsBits (l : List Fp) : Prop := ∀ x ∈ l, x = 0 ∨ x = 1
def natOf (l : List Fp) : ℕ := Nat.ofDigits 2 (l.map fun x => if x = 1 then 1 else 0)
theorem natOf_lt (l : List Fp) : natOf l < 2 ^ l.length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := l.map fun x => if x = 1 then 1 else 0) (by norm_num) fun d hd => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hd; split <;> norm_num
  rwa [List.length_map] at this
theorem natOf_append (a b : List Fp) : natOf (a ++ b) = natOf a + 2 ^ a.length * natOf b := by
  rw [natOf, List.map_append, Nat.ofDigits_append, List.length_map]; rfl
theorem zero_ne : (0 : Fp) ≠ 1 := by decide +kernel
theorem bits_eq : ∀ {l : List Fp}, IsBits l → l = bitsOf l.length (natOf l) ∧ numberOf l = natOf l
  | [], _ => by simp [bitsOf, numberOf, natOf]
  | x :: l, h => by
    obtain ⟨a, b⟩ := bits_eq (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have e : natOf (x :: l) = (if x = 1 then 1 else 0) + 2 * natOf l := Nat.ofDigits_cons
    have n : numberOf (x :: l) = x + 2 * numberOf l := by
      rw [numberOf, List.mapIdx_cons, List.sum_cons, pow_zero, mul_one, numberOf]
      simp only [pow_succ, ← mul_assoc, List.mapIdx_eq_zipIdx_map]
      rw [List.sum_map_mul_right, mul_comm]
    refine ⟨?_, ?_⟩
    · rw [bitsOf, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, e]
      congr 1
      · rcases h x List.mem_cons_self with rfl | rfl <;> simp [zero_ne, Nat.testBit_zero, Nat.add_mod]
      · refine a.trans (List.map_congr_left fun i _ => ?_)
        rw [Function.comp_apply, Nat.testBit_succ, show ((if x = 1 then 1 else 0) + 2 * natOf l) / 2 = natOf l by split <;> omega]
    · rw [n, e, b]
      rcases h x List.mem_cons_self with rfl | rfl <;> simp [zero_ne]
theorem compare {w n y : ℕ} {l : List Fp} (h : IsBits (l.take w)) (hl : w ≤ l.length) (h1 : 1 ≤ w) (h2 : w ≤ 2 ^ n) (hy : y < 2 ^ w) :
    (settle n (leaves w l y)).map (·.1) = [if natOf (l.take w) < y then 1 else 0] := by
  have len : (l.take w).length = w := by rw [List.length_take]; omega
  have e : leaves w l y = leaves w (l.take w) y := List.map_congr_left fun i hi => by
    have := List.mem_range.1 hi
    rw [show (l.take w)[i]! = l[i]! by rw [getElem!_pos _ i (by omega), List.getElem_take, getElem!_pos l i (by omega)]]
  have lt := natOf_lt (l.take w)
  have b := (bits_eq h).1
  rw [len] at lt b
  rw [← Keygen.Proof.compares_holds.2.1 w n _ y h1 h2 lt hy, ← b, e]
theorem IsBits.drop {l : List Fp} (h : IsBits l) (a : ℕ) : IsBits (l.drop a) := fun x hx => h x (List.mem_of_mem_drop hx)
theorem IsBits.take {l : List Fp} (h : IsBits l) (a : ℕ) : IsBits (l.take a) := fun x hx => h x (List.mem_of_mem_take hx)
theorem IsBits.append {a b : List Fp} (h : IsBits a) (h' : IsBits b) : IsBits (a ++ b) := fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)
/-- A mask on a candidate under 460 is a number under P. -/
theorem mask_val {B : List Fp} (h : IsBits B) (hl : B.length = 134) {i n : ℕ} (hi : i < 6) (hn : n < 2) (c : natOf ((B.drop (9 * i)).take 9) < 460) :
    IsBits (maskBits B i n) ∧ (maskBits B i n).length = 49 ∧ (numberOf (maskBits B i n)).val = natOf (maskBits B i n) := by
  have b : IsBits (maskBits B i n) := ((h.drop _).take _).append ((h.drop _).take _)
  have l : ((B.drop (54 + 40 * n)).take 40).length = 40 := by rw [List.length_take, List.length_drop]; omega
  refine ⟨b, by rw [maskBits, List.length_append, l, List.length_take, List.length_drop]; omega, ?_⟩
  rw [(bits_eq b).2]
  refine ZMod.val_cast_of_lt ?_
  have := natOf_lt ((B.drop (54 + 40 * n)).take 40)
  rw [maskBits, natOf_append, l]
  rw [l] at this
  norm_num [P, q] at this ⊢
  omega
theorem chosen_some {u : List ℕ} {i j : ℕ} (h : Keygen.chosen u = some (i, j)) : (i < 6 ∧ u[i]! = 1) ∧ j < 6 ∧ u[j]! = 1 := by
  unfold Keygen.chosen at h
  split at h
  · rename_i a b _ e
    split at h
    · cases h
      have m : ∀ x ∈ (List.range 6).filter (u[·]! = 1), x < 6 ∧ u[x]! = 1 := fun x hx => by simpa using hx
      exact ⟨m _ (by rw [e]; simp), m _ (by rw [e]; simp)⟩
    · cases h
  · cases h

/-! ## Gifts -/
variable {c : Run}
theorem holds_large {w : Wire} {v : List Fp} (h : c.store.points.val[(large w v).1.val]? = some (large w v).2) (hv : v.length < 2 ^ 32) : points c w = v := by
  have := @usize_big
  rw [points, show c.store.points.val[w.val]? = _ from h, Mirror.read_large, if_pos (by omega)]
theorem holds_small {w : Wire} {v : List Fq} (h : c.store.points.val[(small w v).1.val]? = some (small w v).2) (hv : v.length < 2 ^ 32) : smalls c w = v := by
  have := @usize_big
  rw [smalls, show c.store.points.val[w.val]? = _ from h, Mirror.read_small, if_pos (by omega)]
/-- The pieces make up the vector. -/
theorem joined {α : Type} {p : Profile} (row : Listed p) {n : ℕ} {parts : List (Wire × Public)} {v : List α} (hp : parts.length = p.n.val) (hv : v.length = n)
    {f : Wire × Public → List α} (h : ∀ k (hk : k < parts.length), f parts[k] = (v.drop (cut p n k)).take (Keygen.size p n k)) : parts.flatMap f = v := by
  obtain ⟨c0, cn, mono⟩ := cut_le row.toTabled n
  have key : ∀ k ≤ parts.length, (parts.take k).flatMap f = v.take (cut p n k) := fun k => by
    induction k with
    | zero => simp [c0]
    | succ k ih =>
      intro hk
      rw [List.take_succ_eq_append_getElem (by omega), List.flatMap_append, ih (by omega), List.flatMap_singleton, h k (by omega), Keygen.size,
        ← List.take_add, Nat.add_sub_cancel' (mono _ _ (Nat.le_succ k))]
  have := key _ le_rfl
  rwa [List.take_length, hp, cn, ← hv, List.take_length] at this
theorem piece_mem {α : Type} (p : Profile) (n : ℕ) (parts : List (Wire × Public)) (v : List α) (f : Wire → List α → Wire × Data) {k : ℕ} (hk : k < parts.length) :
    f parts[k].1 ((v.drop (cut p n k)).take (Keygen.size p n k)) ∈ (inPieces p n parts v).map fun x => f x.1 x.2 :=
  List.mem_map.2 ⟨_, List.mem_mapIdx.2 ⟨k, hk, rfl⟩, rfl⟩
theorem need_ok {a : Prop} {x y} (h : need a x = .ok y) : a ∧ y = x := by
  unfold need at h; split at h
  · exact ⟨‹_›, (Except.ok.inj h).symm⟩
  · cases h
theorem keeps {τ p l H d x} (h : values τ p l c H d = .ok x) :
    (d ≠ 3 → x.1.opened = H.opened) ∧ (d ≠ 1 → d ≠ 5 → x.1.bits = H.bits) ∧ (d ≠ 1 → d ≠ 6 → x.1.level = H.level) := by
  unfold values at h
  split at h
  · rw [(need_ok h).2]; simp
  · rw [(need_ok h).2]; simp
  · cases h; simp
  · split at h
    · cases h; simp
    · cases h
  · cases h; simp
  · cases h; simp
  · rw [(need_ok h).2]; simp
  · split at h
    · cases h; simp
    · cases h
  · cases h; simp
/-- A round that takes a kept level, and gives the factors of the next. -/
theorem grows {τ p l d H H' w n rows k} (S : Steady τ p l c d H H') (h1 : d ≠ 1) (h6 : d ≠ 6) (hk : keptAt l d = some k) (G : Grown w n rows H.level)
    (hv : points c k = vals H.level) : Grown ((w + 1) / 2) (n + 1) rows H'.level ∧ ∀ a, factorsAt l d = some a → valueOf c a = vals H'.level := by
  obtain ⟨x, e, rfl, -, f⟩ := S
  refine ⟨?_, fun a ha => valueOf_eq (f a ha)⟩
  simp only [hk, Option.elim_some, (keeps e).2.2 h1 h6, hv]
  exact G.take
theorem get_mem {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem _
end Passing
open Passing

theorem passes_holds : Passes := by
  intro W aes all k p rid l c H D row fit ⟨_, lm, lt, lp, ls⟩ T τ h0 S
  have zero := (mirrors_holds W aes all k p rid D row fit).1
  have opened : ∀ d ≤ 14, d ≠ 3 → (H (d + 1)).opened = (H d).opened := fun d hd ne => by
    obtain ⟨x, e, e', -⟩ := S d hd; rw [e']; exact (keeps e).1 ne
  have bits : ∀ d ≤ 14, d ≠ 1 → d ≠ 5 → (H (d + 1)).bits = (H d).bits := fun d hd a b => by
    obtain ⟨x, e, e', -⟩ := S d hd; rw [e']; exact (keeps e).2.1 a b
  have pk : ∀ i < 3, points c l.picks.val[i]!.2 = valueOf c l.picks.val[i]!.1 := fun i hi => T.levels.1 _ (List.mem_append_left _ (get_mem (by omega)))
  have ts : ∀ i < 6, points c l.tests.val[i]!.2 = valueOf c l.tests.val[i]!.1 := fun i hi => T.levels.1 _ (List.mem_append_right _ (get_mem (by omega)))
  -- round 0 and the bits
  have l1 : (H 1).level = ⟨9, []⟩ := by
    obtain ⟨x, e, e', -⟩ := S 0 (by omega); rw [e', (keeps e).2.2 (by omega) (by omega), h0]; rfl
  obtain ⟨B, hB, bl, b2, G1, f1⟩ : ∃ B, IsBits B ∧ B.length = 134 ∧ (H 2).bits = B ∧
      Grown 9 0 ((List.range 6).map fun i => leaves 9 (B.drop (9 * i)) 460) (H 2).level ∧ valueOf c l.picks.val[0]!.1 = vals (H 2).level := by
    obtain ⟨x, e, e', -, f⟩ := S 1 (by omega)
    obtain ⟨sq, rfl⟩ := need_ok e
    refine ⟨bitPoints (points c l.bits.1) (shown c l.bits.2), fun x hx => ?_, by simp [bitPoints, T.bits.1, T.bits.2], by rw [e'], ⟨?_, fun row hr => ?_⟩,
      valueOf_eq (f _ rfl)⟩
    · rw [T.bits.2] at hx sq
      rw [bitPoints, List.zipWith_map_right, List.zipWith_self] at hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      rw [(Keygen.Proof.digits_holds a fun z => (sq _ (List.mem_map_of_mem ha)).1 (by rw [z]; ring)).2.2.1]
      split <;> simp
    · rw [e']; show List.foldl _ _ _ = _; rw [fold_add, l1]; simp [settle]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr; simp [settle, leaves]
  obtain ⟨G2, f2⟩ := grows (S 2 (by omega)) (by omega) (by omega) rfl G1 ((pk 0 (by omega)).trans f1)
  obtain ⟨G3, f3⟩ := grows (S 3 (by omega)) (by omega) (by omega) rfl G2 ((pk 1 (by omega)).trans (f2 _ rfl))
  obtain ⟨G4, f4⟩ := grows (S 4 (by omega)) (by omega) (by omega) rfl G3 ((pk 2 (by omega)).trans (f3 _ rfl))
  have picked : shown c l.picked.2 = (List.range 6).map fun i => if natOf ((B.drop (9 * i)).take 9) < 460 then 1 else 0 := by
    rw [T.levels.2, f4 _ rfl, G4.last, List.flatMap_map, List.map_eq_flatMap]
    exact List.flatMap_congr fun i hi => compare ((hB.drop _).take _) (by have := List.mem_range.1 hi; rw [List.length_drop]; omega)
      (by norm_num) (by norm_num) (by norm_num)
  -- the key
  obtain ⟨x2, e2, -, g2, -⟩ := S 2 (by omega)
  obtain ⟨cubes, rfl⟩ := need_ok e2
  set a := l.trits.val.flatMap (points c ·.1) with ha
  have one : ∀ a : List Fp, tritPoints a (a.map (· ^ 2)) (a.map (· ^ 3)) = a.map fun x => tritPoint x (x ^ 2) (x ^ 3) := fun a =>
    List.ext_getElem (by simp [tritPoints]) fun i h1 h2 => by
      have : i < a.length := by simpa using h2
      simp [tritPoints, this]
  have ey : (l.trits.val.flatMap fun x => tritPoints (points c x.1) (points c x.2.1) (shown c x.2.2)) = tritPoints a (a.map (· ^ 2)) (a.map (· ^ 3)) := by
    rw [one, ha, List.map_flatMap]
    exact List.flatMap_congr fun x hx => by rw [(T.trits.2 x hx).1, (T.trits.2 x hx).2, one]
  obtain ⟨e, es, s1, s2, -⟩ := keyValues_holds.1 a T.trits.1 fun y hy => by
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    exact fun z => (cubes x hx _ (by rw [(T.trits.2 x hx).2]; exact List.mem_map_of_mem hy)).1 (by rw [z]; ring)
  generalize MoulinCores.fromTrits e = s at es s1 s2
  simp only [ey, es] at g2
  obtain ⟨gΓ, gY, gT, gA⟩ := keyValues_holds.2 s
  have fl := flat_length s
  have γ : points c l.gamma.2 = (List.range 128).map (star (weighted (flat s)) (flat s)) := by
    have g0 := holds_large (g2 _ (List.mem_append_right _ (.head _))) (by rw [weighted, List.length_mapIdx, fl]; norm_num)
    have g1 := holds_large (g2 _ (List.mem_append_right _ (.tail _ (.head _)))) (by rw [fl]; norm_num)
    have g3 := holds_large (g2 _ (List.mem_append_right _ (.tail _ (.tail _ (.head _))))) (by rw [List.length_replicate]; norm_num)
    have := T.gamma
    simp only [getElem!_pos l.gamma.1.val 0 (by simp), getElem!_pos l.gamma.1.val 1 (by simp), getElem!_pos l.gamma.1.val 2 (by simp), g0, g1, g3] at this
    rw [this]
    exact List.map_congr_left fun i hi => by rw [getElem!_pos _ i (by simpa using hi), List.getElem_replicate, add_zero]
  have moved : (l.moved.val.flatMap fun x => shown c x.2) = (flat s).mapIdx fun i x => x + (atZero τ P).overM P 0 (τ.moving i) :=
    joined row (n := 2816) lm (by rw [List.length_mapIdx, fl]) fun k hk => (T.opened.1 _ (.tail _ (List.getElem_mem _))).trans
      (holds_large (g2 _ (List.mem_append_left _ (piece_mem p 2816 _ _ large hk))) (by
        rw [List.length_take, List.length_drop, List.length_mapIdx, fl]; omega))
  obtain ⟨x3, e3, e3', g3, -⟩ := S 3 (by omega)
  cases e3
  have o4 : ∀ i < 2816, (H 4).opened i = MoulinTables.unwrapped (coefficient s i + (∑ a ∈ τ.giving 0, τ.moving i a : ℕ)) := fun i hi => by
    rw [e3']
    show MoulinTables.unwrapped _ = _
    rw [moved, getElem!_pos _ i (by rwa [List.length_mapIdx, fl]), List.getElem_mapIdx, ← getElem!_pos (flat s) i (by rwa [fl]), flat_get s hi, (zero i).1]
  have same : ∀ d, 4 ≤ d → d ≤ 15 → (H d).opened = (H 4).opened := fun d h4 => by
    induction d, h4 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ d _ ih => exact fun h => (opened d (by omega) (by omega)).trans (ih (by omega))
  have spread : points c l.spread.2 = [star (0 :: (points c l.gamma.2).tail ++ List.replicate 128 0) (0 :: (points c l.gamma.2).tail ++ List.replicate 128 0) 0] := by
    have g0 := holds_large (g3 _ (.head _)) (by rw [γ]; simp)
    have g1 := holds_large (g3 _ (.tail _ (.head _))) (by simp)
    have := T.spread
    simp only [getElem!_pos l.spread.1.val 0 (by simp), getElem!_pos l.spread.1.val 1 (by simp), g0, g1] at this
    simpa using this
  -- the masks
  have b5 : (H 5).bits = B := by rw [bits 4 (by omega) (by omega) (by omega), bits 3 (by omega) (by omega) (by omega), bits 2 (by omega) (by omega) (by omega), b2]
  obtain ⟨x5, e5, e5', g5, -⟩ := S 5 (by omega)
  simp only [values] at e5
  split at e5
  swap; · cases e5
  rename_i i j ch
  cases e5
  have under : ∀ i < 6, ((shown c l.picked.2).map ZMod.val)[i]! = 1 → natOf ((B.drop (9 * i)).take 9) < 460 := fun i hi h => by
    rw [picked, List.map_map, at_range _ hi, Function.comp_apply] at h
    by_contra c'
    rw [if_neg c', ZMod.val_zero] at h
    omega
  obtain ⟨⟨i6, ci⟩, j6, cj⟩ := chosen_some ch
  obtain ⟨m0, n0, v0⟩ := mask_val hB bl i6 (n := 0) (by omega) (under i i6 ci)
  obtain ⟨m1, n1, v1⟩ := mask_val hB bl j6 (n := 1) (by omega) (under j j6 cj)
  rw [b5] at e5' g5
  have masked := (T.opened.1 _ (.head _)).trans (holds_large (g5 _ (.head _)) (by simp))
  have b6 : (H 6).bits = B ++ maskBits B i 0 ++ maskBits B j 1 := by rw [e5']
  generalize maskBits B i 0 = M0 at *
  generalize maskBits B j 1 = M1 at *
  generalize hY0 : (points c l.gamma.2)[0]! = Y0 at masked
  generalize hY1 : (points c l.spread.2)[0]! = Y1 at masked
  obtain ⟨x6, e6, e6', -, f6⟩ := S 6 (by omega)
  cases e6
  have d0 : (B ++ M0 ++ M1).drop 134 = M0 ++ M1 := by rw [List.append_assoc, List.drop_left' bl]
  have d1 : (B ++ M0 ++ M1).drop (134 + 49) = M1 := List.drop_left' (by rw [List.length_append, bl, n0])
  have G6 : Grown 49 0 [leaves 49 (M0 ++ M1) ((Y0 + numberOf M0).val + 1), leaves 49 (M0 ++ M1) (Y0 + numberOf M0 - cap 0).val,
      leaves 49 M1 ((Y1 + numberOf M1).val + 1), leaves 49 M1 (Y1 + numberOf M1 - cap 1).val] (H 7).level := by
    refine ⟨?_, by simp [settle, leaves]⟩
    rw [e6']
    simp [keptAt, List.range_succ, Level.add, settle, b6, masked, d0, d1, -List.append_assoc]
  obtain ⟨G7, f7⟩ := grows (S 7 (by omega)) (by omega) (by omega) rfl G6 ((ts 0 (by omega)).trans (valueOf_eq (f6 _ rfl)))
  obtain ⟨G8, f8⟩ := grows (S 8 (by omega)) (by omega) (by omega) rfl G7 ((ts 1 (by omega)).trans (f7 _ rfl))
  obtain ⟨G9, f9⟩ := grows (S 9 (by omega)) (by omega) (by omega) rfl G8 ((ts 2 (by omega)).trans (f8 _ rfl))
  obtain ⟨G10, f10⟩ := grows (S 10 (by omega)) (by omega) (by omega) rfl G9 ((ts 3 (by omega)).trans (f9 _ rfl))
  obtain ⟨G11, f11⟩ := grows (S 11 (by omega)) (by omega) (by omega) rfl G10 ((ts 4 (by omega)).trans (f10 _ rfl))
  have small : ∀ x : Fp, x.val + 1 < 2 ^ 49 := fun x => by have := ZMod.val_lt x; norm_num [P, q] at this ⊢; omega
  have t0 : (M0 ++ M1).take 49 = M0 := List.take_left' n0
  have t1 : M1.take 49 = M1 := List.take_of_length_le n1.le
  have c0 := fun y hy => compare (w := 49) (n := 6) (y := y) (l := M0 ++ M1) (t0.symm ▸ m0) (by rw [List.length_append]; omega) (by norm_num) (by norm_num) hy
  have c1 := fun y hy => compare (w := 49) (n := 6) (y := y) (l := M1) (t1.symm ▸ m1) n1.ge (by norm_num) (by norm_num) hy
  have roots := ((ts 5 (by omega)).trans (f11 _ rfl)).trans G11.last
  simp only [List.flatMap_cons, List.flatMap_nil, c0 _ (small _), c0 _ (Nat.lt_of_succ_lt (small _)), c1 _ (small _), c1 _ (Nat.lt_of_succ_lt (small _)),
    t0, t1, ← v0, ← v1, List.cons_append, List.nil_append] at roots
  obtain ⟨x12, e12, -, g12, -⟩ := S 12 (by omega)
  cases e12
  have w0 := holds_large (g12 _ (List.mem_map.2 ⟨0, by simp, rfl⟩)) (by simp)
  have w1 := holds_large (g12 _ (List.mem_map.2 ⟨1, by simp, rfl⟩)) (by simp)
  obtain ⟨x13, e13, -⟩ := S 13 (by omega)
  have verdict : tested 0 Y0 (numberOf M0) * tested 1 Y1 (numberOf M1) = 1 := by
    have := T.verdict.symm.trans (need_ok e13).1
    simp only [w0, w1, roots, masked] at this
    exact (List.cons.inj this).1
  rw [← hY0, ← hY1, spread, γ] at verdict
  obtain ⟨x14, e14, -, g14, -⟩ := S 14 (by omega)
  simp only [values] at e14
  split at e14
  swap; · cases e14
  rename_i A hA
  cases e14
  refine ⟨s, s1, s2, (gT s1 s2 _ _).1 verdict, fun i hi => γ ▸ gΓ i hi, fun i hi => by rw [same 15 (by omega) (by omega), o4 i hi], A, hA, ?_⟩
  have key : Keygen.image A (fun i => ((H 14).opened i : Fq) - (atZero τ q).overQ 0 (τ.moving i)) = Keygen.image A (coefficient s ·) := by
    have e : ∀ i < 2816, ((H 14).opened i : Fq) - (atZero τ q).overQ 0 (τ.moving i) = coefficient s i := fun i hi => by
      rw [same 14 (by omega) (by omega), o4 i hi, (zero i).2, opened_sum D aes rid i row fit _ (coefficient_abs s1 s2 hi)]
      push_cast; ring
    rw [Mirror.image_eq, Mirror.image_eq]
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [e _ (by omega), funext fun k : Fin (5 * 256) => e k.val (by omega)]
  have il : (Keygen.image A (coefficient s ·)).length = 1536 := by rw [Keygen.image, List.length_map, List.length_range]
  rw [← gA A, tIn, List.map_flatMap]
  refine joined row (n := 1536) lt il fun k hk => ?_
  rw [nats, List.map_map, ← key]
  refine (T.opened.2 _ (List.getElem_mem _)).trans (holds_small (g14 _ (piece_mem p 1536 _ _ Keygen.small hk)) ?_)
  rw [List.length_take, List.length_drop, Keygen.image, List.length_map, List.length_range]; omega

end Refine.Frazil.Honest
