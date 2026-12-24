import Flurry.Model.Bridge
import Common.Tools.Product
/-! # The draws of the model have the game's laws on a uniform stream -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Function
open scoped ENNReal

open Classical in
theorem card_restrict {N : ℕ} {J β : Type} [Fintype J] [Fintype β] (φ : J → Fin N) (hφ : Injective φ) (y : J → β) :
    Fintype.card {x : Fin N → β // ∀ j, x (φ j) = y j} = Fintype.card β ^ (N - Fintype.card J) := by
  let K := {k : Fin N // k ∉ Set.range φ}
  have e : {x : Fin N → β // ∀ j, x (φ j) = y j} ≃ (K → β) :=
    { toFun := fun x k => x.1 k.1
      invFun := fun z => ⟨fun k => if h : k ∈ Set.range φ then y (Classical.choose h) else z ⟨k, h⟩, fun j => by
        have h : φ j ∈ Set.range φ := ⟨j, rfl⟩
        simp only [h, dif_pos]
        congr 1; exact hφ (Classical.choose_spec h)⟩
      left_inv := fun x => by
        apply Subtype.ext; funext k
        by_cases h : k ∈ Set.range φ
        · simp only [h, dif_pos]; rw [← x.2, Classical.choose_spec h]
        · simp [h]
      right_inv := fun z => by funext k; simp [k.2] }
  rw [Fintype.card_congr e, Fintype.card_fun]
  congr 1
  have h1 := Fintype.card_subtype_compl (fun k : Fin N => k ∈ Set.range φ)
  have h2 : Fintype.card {k : Fin N // k ∈ Set.range φ} = Fintype.card J :=
    (Fintype.card_congr (Equiv.ofInjective φ hφ)).symm
  simp only [Fintype.card_fin] at h1
  rw [show Fintype.card K = Fintype.card {k : Fin N // ¬ k ∈ Set.range φ} from rfl, h1, h2]

theorem unif_restrict {N : ℕ} {J β : Type} [Fintype J] [DecidableEq J] [Fintype β] [Nonempty β] (φ : J → Fin N)
    (hφ : Injective φ) : (unif (Fin N → β)).map (fun x j => x (φ j)) = unif (J → β) := by
  classical
  ext y
  rw [PMF.map_apply, tsum_fintype]
  simp only [unif, PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun x : Fin N → β => y = fun j => x (φ j)).card =
      Fintype.card {x : Fin N → β // ∀ j, x (φ j) = y j} := by
    rw [Fintype.card_subtype]; congr 1; ext x; simp [funext_iff, eq_comm]
  rw [hc, card_restrict φ hφ y, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
  have hJ : Fintype.card J ≤ N := by simpa using Fintype.card_le_of_injective φ hφ
  have hb : (Fintype.card β : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hb' : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  push_cast
  rw [show N = (N - Fintype.card J) + Fintype.card J by omega, pow_add, Nat.add_sub_cancel, ENNReal.mul_inv
    (Or.inl (pow_ne_zero _ hb)) (Or.inl (ENNReal.pow_ne_top hb')), ← mul_assoc, ENNReal.mul_inv_cancel
    (pow_ne_zero _ hb) (ENNReal.pow_ne_top hb'), one_mul]

theorem pmfBind {α β : Type} (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem pmfPure {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem pmfMap {α β : Type} (f : α → β) (p : PMF α) : f <$> p = p.map f := rfl

open ShortLived.Draw in
theorem foldl_value (p : PMF ℤ) (ws : List ℕ) :
    ws.foldl (fun p (w : ℕ) => do let v ← p; let a ← base; pure (v + w * a)) p =
      (do let v0 ← p; let a ← each ws.length fun _ => base; pure (v0 + ∑ m : Fin ws.length, (ws[m] : ℤ) * a m)) := by
  induction ws generalizing p with
  | nil => simp [each, pmfBind, pmfPure]
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_cons, each, pmfBind, pmfPure, PMF.bind_bind, PMF.pure_bind, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, add_assoc]
    rfl

open ShortLived.Draw in
theorem value_eq (ws : List ℕ) : value ws =
    (fun a : Fin ws.length → ℤ => ∑ m : Fin ws.length, (ws[m] : ℤ) * a m) <$> each ws.length fun _ => base := by
  rw [value, foldl_value]
  simp only [pmfBind, pmfPure, pmfMap, PMF.pure_bind, zero_add]
  rfl

theorem mixed_inj {a X X' y y' : ℕ} (h : a * X + y = a * X' + y') (hy : y < a) (hy' : y' < a) : X = X' ∧ y = y' := by
  have h1 : (a * X + y) / a = X := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, add_zero]
  have h2 : (a * X' + y') / a = X' := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy', add_zero]
  have hX : X = X' := by rw [← h1, ← h2, h]
  subst hX; exact ⟨rfl, by omega⟩

/-- The place of byte b of block m of coefficient i in a vector of u blocks a coefficient, from place a. -/
def placeAt (a u i m b : ℕ) : ℕ := a + 4096 * (u * (i / 256) + m) + (16 * (i % 256) + b)

theorem placeAt_inj {a u i m b i' m' b' : ℕ} (hm : m < u) (hm' : m' < u) (hb : b < 16) (hb' : b' < 16)
    (h : placeAt a u i m b = placeAt a u i' m' b') : i = i' ∧ m = m' ∧ b = b' := by
  unfold placeAt at h
  have hr : 16 * (i % 256) + b < 4096 := by have := Nat.mod_lt i (show 0 < 256 by norm_num); omega
  have hr' : 16 * (i' % 256) + b' < 4096 := by have := Nat.mod_lt i' (show 0 < 256 by norm_num); omega
  obtain ⟨e1, e2⟩ := mixed_inj (a := 4096) (show 4096 * (u * (i / 256) + m) + (16 * (i % 256) + b) =
    4096 * (u * (i' / 256) + m') + (16 * (i' % 256) + b') by omega) hr hr'
  obtain ⟨e3, e4⟩ := mixed_inj (a := u) (show u * (i / 256) + m = u * (i' / 256) + m' by omega) hm hm'
  obtain ⟨e5, e6⟩ := mixed_inj (a := 16) (show 16 * (i % 256) + b = 16 * (i' % 256) + b' by omega) hb hb'
  refine ⟨?_, e4, e6⟩
  rw [← Nat.div_add_mod i 256, ← Nat.div_add_mod i' 256, e3, e5]

theorem placeAt_lt {a u i m b n : ℕ} (hi : i < n * 256) (hm : m < u) (hb : b < 16) :
    a ≤ placeAt a u i m b ∧ placeAt a u i m b < a + 4096 * (u * n) := by
  unfold placeAt
  have hq : i / 256 < n := by omega
  have hr : 16 * (i % 256) + b < 4096 := by have := Nat.mod_lt i (show 0 < 256 by norm_num); omega
  have : u * (i / 256) + m + 1 ≤ u * n := by nlinarith
  refine ⟨by omega, ?_⟩
  have : 4096 * (u * (i / 256) + m) + 4096 ≤ 4096 * (u * n) := by nlinarith
  omega

open ShortLived.Draw

/-- The places that a draw reads: the opening, then the blocks of the two parts. -/
abbrev Places (u1 u2 : ℕ) := Fin 48 ⊕ (Fin (5 * 256) × Fin u1 × Fin 16) ⊕ (Fin (6 * 256) × Fin u2 × Fin 16)

/-- Where each place lies in the stream. -/
def place {u1 u2 : ℕ} (h1 : u1 ≤ 6) (h2 : u2 ≤ 6) : Places u1 u2 → Fin (48 + 4096 * 6 * 11)
  | .inl k => ⟨k, by omega⟩
  | .inr (.inl (i, m, b)) => ⟨placeAt 48 u1 i m b, by
      have := (placeAt_lt (a := 48) (n := 5) i.2 m.2 b.2).2; have : u1 * 5 ≤ 30 := by omega
      omega⟩
  | .inr (.inr (i, m, b)) => ⟨placeAt (48 + 4096 * (u1 * 5)) u2 i m b, by
      have := (placeAt_lt (a := 48 + 4096 * (u1 * 5)) (n := 6) i.2 m.2 b.2).2
      have : u1 * 5 ≤ 30 := by omega
      have : u2 * 6 ≤ 36 := by omega
      omega⟩

theorem place_inj {u1 u2 : ℕ} (h1 : u1 ≤ 6) (h2 : u2 ≤ 6) : Function.Injective (place h1 h2) := by
  intro x y h
  rcases x with k | (⟨i, m, b⟩ | ⟨i, m, b⟩) <;> rcases y with k' | (⟨i', m', b'⟩ | ⟨i', m', b'⟩) <;>
    simp only [place, Fin.mk.injEq] at h
  · exact congrArg _ (Fin.ext h)
  · have := (placeAt_lt (a := 48) (n := 5) i'.2 m'.2 b'.2).1; omega
  · have := (placeAt_lt (a := 48 + 4096 * (u1 * 5)) (n := 6) i'.2 m'.2 b'.2).1; omega
  · have := (placeAt_lt (a := 48) (n := 5) i.2 m.2 b.2).1; omega
  · obtain ⟨e1, e2, e3⟩ := placeAt_inj m.2 m'.2 b.2 b'.2 h
    simp [Fin.ext e1, Fin.ext e2, Fin.ext e3]
  · have := (placeAt_lt (a := 48) (n := 5) i.2 m.2 b.2).2
    have := (placeAt_lt (a := 48 + 4096 * (u1 * 5)) (n := 6) i'.2 m'.2 b'.2).1; omega
  · have := (placeAt_lt (a := 48 + 4096 * (u1 * 5)) (n := 6) i.2 m.2 b.2).1; omega
  · have := (placeAt_lt (a := 48) (n := 5) i'.2 m'.2 b'.2).2
    have := (placeAt_lt (a := 48 + 4096 * (u1 * 5)) (n := 6) i.2 m.2 b.2).1; omega
  · obtain ⟨e1, e2, e3⟩ := placeAt_inj m.2 m'.2 b.2 b'.2 h
    simp [Fin.ext e1, Fin.ext e2, Fin.ext e3]



/-- The pair and the opening, from the bytes at the places. -/
def fromPlaces (ws ws' : List ℕ) (z : Places (used ws).length (used ws').length → Fin 256) : Pair × Seed :=
  ((fun i => ∑ m : Fin (used ws).length,
      ((used ws)[m] : ℤ) * ShortLived.Draw.signed (ShortLived.Draw.num fun b => z (.inr (.inl (i, m, b)))),
    fun i => ∑ m : Fin (used ws').length,
      ((used ws')[m] : ℤ) * ShortLived.Draw.signed (ShortLived.Draw.num fun b => z (.inr (.inr (i, m, b))))),
   fun k => z (.inl k))

theorem getD_used (ws : List ℕ) (m : ℕ) (hm : m < (used ws).length) : ws.getD m 0 = (used ws)[m] := by
  unfold used at *
  rw [List.getD_eq_getElem _ _ (lt_of_lt_of_le hm (List.takeWhile_prefix _).length_le),
    ((List.takeWhile_prefix _).getElem hm)]

theorem byteAt_eq (x : Stream) (k : ℕ) (hk : k < 48 + 4096 * 6 * 11) : byteAt x k = x ⟨k, hk⟩ := by
  simp [byteAt, hk]

theorem drawn_eq (w : List ℕ × List ℕ) (h1 : (used w.1).length ≤ 6) (h2 : (used w.2).length ≤ 6) (x : Stream) :
    ((drawn w x).1, (drawn w x).2.1) = fromPlaces w.1 w.2 (fun j => x (place h1 h2 j)) := by
  unfold drawn polysAt fromPlaces
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (funext fun k => ?_)
  · dsimp only
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [getD_used _ _ m.2]
    congr 3; funext b
    have e : 48 + 4096 * (used w.1).length * (i.val / 256) + 4096 * m.val + 16 * (i.val % 256) + b.val =
      placeAt 48 (used w.1).length i m b := by unfold placeAt; ring
    rw [e, byteAt_eq]; rfl
  · dsimp only
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [getD_used _ _ m.2]
    congr 3; funext b
    have e : 48 + 4096 * (used w.1).length * 5 + 4096 * (used w.2).length * (i.val / 256) + 4096 * m.val +
      16 * (i.val % 256) + b.val = placeAt (48 + 4096 * ((used w.1).length * 5)) (used w.2).length i m b := by
      unfold placeAt; ring
    rw [e, byteAt_eq]; rfl
  · have := k.2
    dsimp only
    rw [byteAt_eq _ _ (by omega)]; rfl


open Common.Subgaussian

theorem unif_fun_each {n : ℕ} {T U : Type} [Fintype T] [Nonempty T] (g : T → U) :
    (unif (Fin n → T)).map (fun Z i => g (Z i)) = each n fun _ => (unif T).map g := by
  rw [unif_pi, ← pi_eq_each, ← pi_eq_each, pi_map]

theorem coef_law (ws : List ℕ) :
    (unif (Fin ws.length → Fin 16 → Fin 256)).map (fun Y => ∑ m : Fin ws.length,
      (ws[m] : ℤ) * ShortLived.Draw.signed (ShortLived.Draw.num (Y m))) = ShortLived.Draw.value ws := by
  rw [value_eq, pmfMap, show (fun Y : Fin ws.length → Fin 16 → Fin 256 => ∑ m : Fin ws.length,
      (ws[m] : ℤ) * ShortLived.Draw.signed (ShortLived.Draw.num (Y m))) =
    (fun a : Fin ws.length → ℤ => ∑ m : Fin ws.length, (ws[m] : ℤ) * a m) ∘
      (fun Y i => ShortLived.Draw.signed (ShortLived.Draw.num (Y i))) from rfl, ← PMF.map_comp,
    unif_fun_each (fun y : Fin 16 → Fin 256 => ShortLived.Draw.signed (ShortLived.Draw.num y))]
  rfl



theorem blocks_law (n : ℕ) (ws : List ℕ) :
    (unif (Fin n × Fin ws.length × Fin 16 → Fin 256)).map (fun z => fun i : Fin n => ∑ m : Fin ws.length,
      (ws[m] : ℤ) * ShortLived.Draw.signed (ShortLived.Draw.num fun b => z (i, m, b))) =
      each n fun _ => ShortLived.Draw.value ws := by
  let e : (Fin n × Fin ws.length × Fin 16 → Fin 256) ≃ (Fin n → Fin ws.length → Fin 16 → Fin 256) :=
    (Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) (Equiv.curry _ _ _))
  rw [← unif_map_equiv e.symm, PMF.map_comp, ← coef_law ws, ← unif_fun_each]
  rfl



theorem used_length_le {ws : List ℕ} (h : ws.length ≤ 6) : (used ws).length ≤ 6 :=
  (List.takeWhile_prefix _).length_le.trans h

theorem laws_pair (w : List ℕ × List ℕ) (h1 : (used w.1).length ≤ 6) (h2 : (used w.2).length ≤ 6) :
    (fun x => ((drawn w x).1, (drawn w x).2.1)) <$> unif Stream = (do pure (← drawLaw w.1 w.2, ← unif Seed)) := by
  let B1 := Fin (5 * 256) × Fin (used w.1).length × Fin 16
  let B2 := Fin (6 * 256) × Fin (used w.2).length × Fin 16
  let e : (Places (used w.1).length (used w.2).length → Fin 256) ≃ (Fin 48 → Fin 256) × (B1 → Fin 256) × (B2 → Fin 256) :=
    (Equiv.sumArrowEquivProdArrow (Fin 48) (B1 ⊕ B2) (Fin 256)).trans
      (Equiv.prodCongr (Equiv.refl (Fin 48 → Fin 256)) (Equiv.sumArrowEquivProdArrow B1 B2 (Fin 256)))
  have hu : (unif Stream).map (fun x : Stream => fun j => x (place h1 h2 j)) =
      (unif ((Fin 48 → Fin 256) × (B1 → Fin 256) × (B2 → Fin 256))).map e.symm := by
    rw [unif_restrict _ (place_inj h1 h2), unif_map_equiv e.symm]
  let C1 := fun (z : B1 → Fin 256) (i : Fin (5 * 256)) => ∑ m : Fin (used w.1).length, ((used w.1)[m] : ℤ) *
          ShortLived.Draw.signed (ShortLived.Draw.num fun b => z (i, m, b))
  let C2 := fun (z : B2 → Fin 256) (i : Fin (6 * 256)) => ∑ m : Fin (used w.2).length, ((used w.2)[m] : ℤ) *
          ShortLived.Draw.signed (ShortLived.Draw.num fun b => z (i, m, b))
  let F := fun t : (Fin 48 → Fin 256) × (B1 → Fin 256) × (B2 → Fin 256) => ((C1 t.2.1, C2 t.2.2), t.1)
  have hf : (fun x : Stream => ((drawn w x).1, (drawn w x).2.1)) = (F ∘ e) ∘ (fun x : Stream => fun j => x (place h1 h2 j)) := by
    funext x; rw [drawn_eq w h1 h2]; rfl
  have h3 : (F ∘ e) ∘ e.symm = F := by funext t; simp
  have l1 : (unif (B1 → Fin 256)).map C1 = each (5 * 256) fun _ => ShortLived.Draw.value (used w.1) := blocks_law _ _
  have l2 : (unif (B2 → Fin 256)).map C2 = each (6 * 256) fun _ => ShortLived.Draw.value (used w.2) := blocks_law _ _
  rw [pmfMap, hf, ← PMF.map_comp, hu, PMF.map_comp, h3, unif_prod, unif_prod]
  rw [show (do pure (← drawLaw w.1 w.2, ← unif Seed)) = (drawLaw w.1 w.2).bind fun p => (unif Seed).map (p, ·) from rfl]
  simp only [drawLaw, ShortLived.Draw.pair, pmfBind, pmfPure, ← l1, ← l2,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp]
  rw [PMF.bind_comm (unif (Fin 48 → Fin 256))]
  refine congrArg _ (funext fun b => ?_)
  rw [PMF.bind_comm (unif (Fin 48 → Fin 256))]

theorem laws_of : Laws := by
  intro w h1 h2
  refine ⟨laws_pair w (used_length_le h1) (used_length_le h2), ?_⟩
  have e : (fun x : Stream => (drawn w x).2.2) = fun x j => x (Fin.castLE (by norm_num) j) := by
    funext x j; simp only [drawn]; exact byteAt_eq x j (by omega)
  rw [pmfMap, e, unif_restrict _ (Fin.castLE_injective _)]

end Flurry.Model.Bridge
