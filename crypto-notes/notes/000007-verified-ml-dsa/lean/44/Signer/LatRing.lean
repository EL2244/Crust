import Signer.LatRingA
/-! Polynomials, lists and views, read as vectors modulo q. -/
namespace MlDsa.Signer.Lat
open Skel Classical Spec Rejected.Lat
open Rejected (Zq Idx app size)
open Problems (Y Mat polysQ tOf tab)
open Sig.Polys (Rq coef toq matVec)
noncomputable section

abbrev V (k : Nat) := Rejected.Vec k
def toZ (k : Nat) (p : Nat → Rq) : V k := fun i => ((coef (p i.1) i.2 : Int) : Zq)
def ofZ (k : Nat) (y : Nat → Int) : V k := fun i => ((y (256 * i.1 + i.2) : Int) : Zq)
def rejA (A : Mat) : Rejected.Mat 4 4 := fun i l j => ((coef (A i l) j : Int) : Zq)
/-- The entries in the order of flat vectors. -/
def lst {α : Type} [Inhabited α] (k : Nat) (f : Idx k → α) : List α :=
  tab (256 * k) fun n => if h : n / 256 < k then f (⟨n / 256, h⟩, ⟨n % 256, Nat.mod_lt _ (by decide)⟩) else default
def enc (h : V 4) : Bytes :=
  Sig.Encode.w1Encode fun i j => if c : i < 4 ∧ j < 256 then ((h (⟨i, c.1⟩, ⟨j, c.2⟩)).val : Int) else 0
def ints (z : V 4) : List Int := lst 4 fun i => (z i).valMinAbs
def mk (y : Y) (h : V 4) (fz : Idx 4 → Bool) (fr : Idx 4 → Bool) (o : Option (V 4)) : View := ⟨y, enc h, lst 4 fz, lst 4 fr, o.map ints⟩
/-- c s₁ and c s₂. -/
def c1 (c : Sig.NP Int) (s : Nat → Int) : V 4 := toZ 4 fun l => toq c * polysQ s l
def c2 (c : Sig.NP Int) (s : Nat → Int) : V 4 := toZ 4 fun i => toq c * polysQ s (4 + i)

theorem tab_congr {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) : tab n f = tab n g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem tab_lst {α : Type} [Inhabited α] (k : Nat) (f : Idx k → α) (g : Nat → α) (h : ∀ i : Idx k, g (256 * i.1 + i.2) = f i) :
    tab (256 * k) g = lst k f := tab_congr fun n hn => by
  rw [dif_pos (show n / 256 < k by omega), ← h]
  exact congrArg g (Nat.div_add_mod n 256).symm
theorem lst_getD {α : Type} [Inhabited α] (k : Nat) (f : Idx k → α) (i : Idx k) (a : α) :
    (lst k f).getD (256 * i.1 + i.2) a = f i := by
  have h1 := i.1.2
  have h2 := i.2.2
  unfold lst
  rw [Problems.PF.tab_getD _ _ (by omega), dif_pos (show (256 * i.1.val + i.2.val) / 256 < k by omega)]
  exact congrArg f (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
theorem lst_or (k : Nat) (f : Idx k → Bool) : (lst k f).or = false ↔ ∀ i, f i = false := by
  have e : ∀ l : List Bool, l.or = false ↔ ∀ b ∈ l, b = false := fun l => by
    unfold List.or; rw [List.any_eq_false]; simp
  rw [e]
  constructor
  · intro h i
    rw [← lst_getD k f i false]
    by_cases c : 256 * i.1.val + i.2.val < (lst k f).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c]; exact h _ (List.getElem_mem c)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  · intro h b hb
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hb
    split
    · exact h _
    · rfl
theorem view_mk (y : Y) (h : V 4) (fz : Idx 4 → Bool) (fr : Idx 4 → Bool) {z : Nat → Int} {Z : V 4} (e : tab 1024 z = ints Z) (p : V 4 → Bool) :
    view y (enc h) (lst 4 fz) (lst 4 fr) z (p Z) = mk y h fz fr ((shown fz fr Z).filter p) := by
  unfold view mk shown
  refine congrArg (View.mk y (enc h) (lst 4 fz) (lst 4 fr)) ?_
  by_cases c : (∀ i, fz i = false) ∧ ∀ j, fr j = false
  · rw [if_pos c, (lst_or 4 fz).2 c.1, (lst_or 4 fr).2 c.2, e]
    show (if (false || false || !p Z) = true then none else some (ints Z)) = Option.map ints (if p Z = true then some Z else none)
    generalize p Z = b
    cases b <;> rfl
  · rw [if_neg c, if_pos]
    · rfl
    · cases a : (lst 4 fz).or
      · cases b : (lst 4 fr).or
        · exact absurd ⟨(lst_or 4 fz).1 a, (lst_or 4 fr).1 b⟩ c
        · rfl
      · rfl

theorem toZ_add (k : Nat) (p p' : Nat → Rq) : toZ k (fun i => p i + p' i) = toZ k p + toZ k p' := funext fun i =>
  cv_add ((p i.1).coeff i.2) ((p' i.1).coeff i.2)
theorem toZ_sub (k : Nat) (p p' : Nat → Rq) : toZ k (fun i => p i - p' i) = toZ k p - toZ k p' := funext fun i => by
  show ((coef (p i.1 - p' i.1) i.2 : Int) : Zq) = ((coef (p i.1) i.2 : Int) : Zq) - ((coef (p' i.1) i.2 : Int) : Zq)
  rw [← Int.cast_sub, Sig.Polys.coef_sub]
  exact cast_congr (by omega)
theorem toZ_polysQ (k : Nat) (m : Nat → Int) : toZ k (polysQ m) = ofZ k m := funext fun i => by
  show ((coef (polysQ m i.1) i.2 : Int) : Zq) = ((m (256 * i.1 + i.2) : Int) : Zq)
  unfold polysQ
  rw [Sig.Polys.coef_ofInts _ i.2.2]
  exact cast_congr (by omega)
theorem toZ_matVec (A : Mat) (p : Nat → Rq) : toZ 4 (matVec A p) = app (Rejected.flat (rejA A)) (toZ 4 p) := funext fun i => by
  unfold app
  rw [Fintype.sum_prod_type]
  exact cv_matVec A p i.1 i.2
theorem toZ_commitment (A : Mat) (r : Req) (m : Nat → Int) :
    toZ 4 (commitment A r m) = app (Rejected.flat (rejA A)) (ofZ 4 m) + toZ 4 (polys r.v) := by
  rw [← toZ_polysQ, ← toZ_matVec, ← toZ_add]; rfl
theorem high_eq (w : Nat → Rq) : high w = enc (hi6 (toZ 4 w)) := Sig.Encode.w1Encode_congr fun i j hi hj => by
  rw [dif_pos ⟨hi, hj⟩]
  exact (high_cast (Sig.Polys.coef_range (w i) j)).symm
theorem flat_idx {k : Nat} (p : Nat → Rq) (i : Idx k) : flat p (256 * i.1 + i.2) = coef (p i.1) i.2 := by
  have := i.2.2
  unfold flat
  rw [show (256 * i.1.val + i.2.val) / 256 = i.1.val by omega, show (256 * i.1.val + i.2.val) % 256 = i.2.val by omega]
theorem failR_eq (r : Nat → Rq) : failR r = lst 4 (fR (toZ 4 r)) := tab_lst 4 _ _ fun i => by
  unfold fR toZ
  rw [flat_idx, low_cast (Sig.Polys.coef_range _ _), ← Int.natCast_natAbs]
  exact decide_eq_decide.2 (by omega)
theorem failZ_eq (b : Fin (2 ^ 16)) {z : Nat → Int} {Z : V 4} (h : ∀ i : Idx 4, z (256 * i.1 + i.2) = (Z i).valMinAbs) :
    failZ b z = lst 4 (fZ (130994 - b) Z) := tab_lst 4 _ _ fun i => by
  have := b.2
  unfold fZ size
  rw [h, ← Int.natCast_natAbs]
  exact decide_eq_decide.2 (by omega)
theorem cent_idx (p : Nat → Rq) (i : Idx 4) : cent p (256 * i.1 + i.2) = (toZ 4 p i).valMinAbs := by
  unfold cent toZ
  rw [flat_idx, min_cast]
theorem small_idx {z : Nat → Int} (hz : ∀ n, n < 1024 → (z n).natAbs ≤ 131072) (i : Idx 4) :
    z (256 * i.1 + i.2) = (ofZ 4 z i).valMinAbs := by
  have h1 := i.1.2
  have h2 := i.2.2
  exact (min_small (hz _ (by omega))).symm

theorem ints_inj {z z' : V 4} (h : ints z = ints z') : z = z' := funext fun i => ZMod.injective_valMinAbs (by
  have a := lst_getD 4 (fun i => (z i).valMinAbs) i 0
  have b := lst_getD 4 (fun i => (z' i).valMinAbs) i 0
  unfold ints at h
  rw [h] at a
  exact a.symm.trans b)
theorem enc_inj {w w' : V 4} (h : enc (hi6 w) = enc (hi6 w')) : hi6 w = hi6 w' := funext fun i => by
  have b : ∀ (w : V 4) i j, 0 ≤ (if c : i < 4 ∧ j < 256 then ((hi6 w (⟨i, c.1⟩, ⟨j, c.2⟩)).val : Int) else 0) ∧
      (if c : i < 4 ∧ j < 256 then ((hi6 w (⟨i, c.1⟩, ⟨j, c.2⟩)).val : Int) else 0) < 44 := fun w i j => by
    split
    · exact ⟨Int.natCast_nonneg _, high_val _⟩
    · decide
  have e := Sig.Encode.w1Encode_inj (b w) (b w') h i.1 i.2 i.1.2 i.2.2
  rw [dif_pos ⟨i.1.2, i.2.2⟩, dif_pos ⟨i.1.2, i.2.2⟩] at e
  rw [← Rejected.Fips.cast_val (hi6 w i), ← Rejected.Fips.cast_val (hi6 w' i)]
  exact congrArg _ e
theorem size_c {c : Sig.NP Int} {s : Nat → Int} (hs : Problems.Short s) (hc : ∃ n : Nat, n ≤ 39 ∧ Sig.IsChallenge n c) :
    (∀ i, size (c1 c s i) ≤ 78) ∧ ∀ j, size (c2 c s j) ≤ 78 :=
  ⟨fun i => size_mul hs hc (by have := i.1.2; omega) _, fun j => size_mul hs hc (by have := j.1.2; omega) _⟩
theorem high_commitment (A : Mat) (r : Req) (m : Nat → Int) :
    high (commitment A r m) = enc (hi6 (app (Rejected.flat (rejA A)) (ofZ 4 m) + toZ 4 (polys r.v))) := by
  rw [high_eq, toZ_commitment]
/-- The test on the hint, on the vector A z + v - c t. -/
def passes (A : Mat) (c : Sig.NP Int) (t : List Modular.Fq) (r : Req) (z : V 4) : Bool :=
  hintPasses t (toq c) fun i => Sig.Polys.ofInts fun j => if h : i < 4 ∧ j < 256 then
    (((app (Rejected.flat (rejA A)) z + toZ 4 (polys r.v) - toZ 4 fun i => toq c * polys t i) (⟨i, h.1⟩, ⟨j, h.2⟩)).val : Int) else 0
theorem passes_eq {A : Mat} {c : Sig.NP Int} {t : List Modular.Fq} {r : Req} {z : V 4} {u : Nat → Rq}
    (e : toZ 4 u = app (Rejected.flat (rejA A)) z + toZ 4 (polys r.v) - toZ 4 fun i => toq c * polys t i) :
    hintPasses t (toq c) u = passes A c t r z := by
  unfold passes hintPasses hintOk; simp only [Sig.Encode.weight_to]
  rw [← e, Sig.Encode.weightTo_congr 4 fun i j hi hj => ?_]
  unfold hint
  have := Sig.Polys.coef_range (u i) j
  rw [Sig.Polys.coef_ofInts _ hj, dif_pos ⟨hi, hj⟩]
  unfold Lat.toZ
  rw [val_cast, show coef (u i) j % 8380417 % 8380417 = coef (u i) j by omega]
theorem key_back (A : Mat) (c : Sig.NP Int) (s : Nat → Int) :
    (toZ 4 fun i => toq c * polys (tOf A s) i) = app (Rejected.flat (rejA A)) (c1 c s) + c2 c s := by
  unfold c1 c2
  rw [← toZ_matVec A fun l => toq c * polysQ s l, ← toZ_add 4 (matVec A fun l => toq c * polysQ s l)]
  exact funext fun i => congrArg (fun a : Rq => ((coef a i.2 : Int) : Zq)) (mul_tOf A _ s i.1.2)
theorem real_eq (A : Mat) (chal : Y → Sig.NP Int) (s : Nat → Int) (r : Req) (m : Nat → Int) (y : Y) :
    let w := app (Rejected.flat (rejA A)) (ofZ 4 m) + toZ 4 (polys r.v)
    let z := ofZ 4 m + c1 (chal y) s
    realView A chal s r m y = mk y (hi6 w) (fZ (130994 - r.b) z) (fR (w - c2 (chal y) s))
      ((shown (fZ (130994 - r.b) z) (fR (w - c2 (chal y) s)) z).filter (passes A (chal y) (tOf A s) r)) := by
  intro w z
  have e : toZ 4 (fun l => polysQ m l + toq (chal y) * polysQ s l) = z := by rw [toZ_add, toZ_polysQ]; rfl
  have c := cent_idx fun l => polysQ m l + toq (chal y) * polysQ s l
  rw [e] at c
  show view y (high (commitment A r m)) (failZ r.b (cent fun l => polysQ m l + toq (chal y) * polysQ s l))
    (failR fun i => commitment A r m i - toq (chal y) * polysQ s (4 + i)) (cent fun l => polysQ m l + toq (chal y) * polysQ s l)
    (hintPasses (tOf A s) (toq (chal y)) fun i => commitment A r m i - toq (chal y) * polysQ s (4 + i)) = _
  rw [passes_eq (A := A) (r := r) (z := z) (by
    rw [toZ_sub, toZ_commitment, key_back]
    show _ - c2 (chal y) s = app _ (ofZ 4 m + c1 (chal y) s) + _ - _
    rw [app_add]
    exact funext fun j => by simp only [Pi.add_apply, Pi.sub_apply]; ring)]
  rw [high_commitment, failZ_eq r.b c, failR_eq, toZ_sub, toZ_commitment]
  exact view_mk y _ _ _ (tab_lst 4 _ _ c) _
/-- The vector that the simulator rounds, for any t and for t = A s₁ + s₂. -/
def back (A : Mat) (c : Sig.NP Int) (t : List Modular.Fq) (r : Req) (z : V 4) : V 4 :=
  app (Rejected.flat (rejA A)) z + toZ 4 (polys r.v) - toZ 4 fun i => toq c * polys t i
theorem back_key (A : Mat) (c : Sig.NP Int) (s : Nat → Int) (r : Req) (z : V 4) : back A c (tOf A s) r z =
    app (Rejected.flat (rejA A)) z + toZ 4 (polys r.v) - (app (Rejected.flat (rejA A)) (c1 c s) + c2 c s) := by
  unfold back c1 c2
  rw [← toZ_matVec A fun l => toq c * polysQ s l, ← toZ_add 4 (matVec A fun l => toq c * polysQ s l)]
  refine congrArg (fun u : V 4 => app (Rejected.flat (rejA A)) z + toZ 4 (polys r.v) - u) (funext fun i => ?_)
  exact congrArg (fun a : Rq => ((coef a i.2 : Int) : Zq)) (mul_tOf A _ s i.1.2)
theorem sim_eq (A : Mat) (c : Sig.NP Int) (t : List Modular.Fq) (r : Req) (y : Y) (m z : Nat → Int)
    (hm : ∀ n, n < 1024 → (m n).natAbs ≤ 131072) (hz : ∀ n, n < 1024 → (z n).natAbs ≤ 131072) :
    let u := fun i => commitment A r z i - toq c * polys t i
    let w := back A c t r (ofZ 4 z)
    view y (high u) (failZ r.b m) (failR u) z (hintPasses t (toq c) u) =
      mk y (hi6 w) (fZ (130994 - r.b) (ofZ 4 m)) (fR w) ((shown (fZ (130994 - r.b) (ofZ 4 m)) (fR w) (ofZ 4 z)).filter (passes A c t r)) ∧
    tab 1024 z = ints (ofZ 4 z) := by
  intro u w
  have e : toZ 4 u = w := by rw [toZ_sub, toZ_commitment]; rfl
  have l : tab 1024 z = ints (ofZ 4 z) := tab_lst 4 _ _ (small_idx hz)
  rw [passes_eq e, high_eq, failR_eq, e, failZ_eq r.b (small_idx hm)]
  exact ⟨view_mk y _ _ _ l _, l⟩
end
end MlDsa.Signer.Lat
