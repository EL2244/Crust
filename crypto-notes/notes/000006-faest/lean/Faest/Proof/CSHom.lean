import Faest.Proof.CSDefs
/-! The gadgets commute with homomorphisms of the operations. -/
namespace Faest

def Byte.map {Z W : Type} (f : Z → W) (x : Byte Z) : Byte W :=
  ⟨f x.b0, f x.b1, f x.b2, f x.b3, f x.b4, f x.b5, f x.b6, f x.b7⟩

theorem map_tab {α β : Type} (f : α → β) (n : Nat) (g : Nat → α) :
    (tab n g).map f = tab n fun i => f (g i) := by simp [tab]

theorem map_getD {α β : Type} (f : α → β) (l : List α) (i : Nat) (d : α) :
    f (l.getD i d) = (l.map f).getD i (f d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl

theorem map_word {α β : Type} (f : α → β) (l : List α) (j : Nat) :
    (word l j).map f = word (l.map f) j := by simp [word]
theorem map_rotWord {α β : Type} (f : α → β) (l : List α) :
    (rotWord l).map f = rotWord (l.map f) := by simp [rotWord]
theorem map_roundKey {α β : Type} (f : α → β) (N : Nat) (l : List α) (j : Nat) :
    (roundKey N l j).map f = roundKey N (l.map f) j := by simp [roundKey]
theorem map_shiftRows {α β : Type} (f : α → β) (d : α) (N : Nat) (l : List α) :
    (shiftRows d N l).map f = shiftRows (f d) N (l.map f) := by
  simp only [shiftRows, map_tab, map_getD f]

theorem map_zipWith' {α β γ α' β' γ' : Type} {f : α → β → γ} {g : α' → β' → γ'} {a : α → α'}
    {b : β → β'} {c : γ → γ'} (h : ∀ x y, c (f x y) = g (a x) (b y)) (l : List α) (m : List β) :
    (List.zipWith f l m).map c = List.zipWith g (l.map a) (m.map b) := by
  rw [List.map_zipWith, List.zipWith_map]; congr; funext x y; exact h x y

theorem map_flatten_tab {α β : Type} (f : α → β) (n : Nat) (g : Nat → List α) :
    (tab n g).flatten.map f = (tab n fun i => (g i).map f).flatten := by
  rw [List.map_flatten, map_tab]

namespace ZK
variable {n : Nat} {Z W : Type} {A : Alg (GF n) Z} {B : Alg (GF n) W} {φ : Z → W}
  (h : A.Hom B φ)
include h

local notation "a" => mkZK A
local notation "b" => mkZK B
local notation "Φ" => Byte.map φ

theorem h_add (x y : Z) : φ ((a).A.add x y) = (b).A.add (φ x) (φ y) := h.add x y
theorem h_mul (x y : Z) : φ ((a).A.mul x y) = (b).A.mul (φ x) (φ y) := h.mul x y
theorem h_smul (c) (y : Z) : φ ((a).A.smul c y) = (b).A.smul c (φ y) := h.smul c y
theorem h_addc (x : Z) (c) : φ ((a).A.addc x c) = (b).A.addc (φ x) c := h.addc x c
theorem h_cbit (x : Bool) : φ ((a).cbit x) = (b).cbit x := h.const _
theorem h_cbyte (c : B8) : Φ ((a).cbyte c) = (b).cbyte c := by
  simp only [cbyte, Byte.ofFn, Byte.map, h_cbit h]
theorem h_z1 : φ (a).z1 = (b).z1 := h_cbit h _
theorem h_z8 : Φ (a).z8 = (b).z8 := h_cbyte h _
theorem h_addByte (x y) : Φ ((a).addByte x y) = (b).addByte (Φ x) (Φ y) := by
  simp only [addByte, Byte.zipWith, Byte.map, h_add h]
theorem h_addBits (x y) : ((a).addBits x y).map Φ = (b).addBits (x.map Φ) (y.map Φ) :=
  map_zipWith' (h_addByte h) x y
theorem h_byteCombine (x) : φ ((a).byteCombine x) = (b).byteCombine (Φ x) := by
  simp only [byteCombine, h_add h, h_smul h]; rfl
theorem h_squareBits (x) : Φ ((a).squareBits x) = (b).squareBits (Φ x) := by
  simp only [squareBits, Byte.map, h_add h]
theorem h_squareAndCombine (x) : φ ((a).squareAndCombine x) = (b).squareAndCombine (Φ x) := by
  rw [squareAndCombine, h_byteCombine h, h_squareBits h]; rfl
theorem h_conjugates (x) : Φ ((a).conjugates x) = (b).conjugates (Φ x) := by
  simp only [conjugates, ← h_squareBits h, ← h_byteCombine h]; rfl
theorem h_inverseAffine (x) : Φ ((a).inverseAffine x) = (b).inverseAffine (Φ x) := by
  simp only [inverseAffine, Byte.map, h_add h, h_cbit h]
theorem h_inverseSBoxEval (x) : φ ((a).inverseSBoxEval x) = (b).inverseSBoxEval (Φ x) := by
  simp only [inverseSBoxEval, h_mul h, ← h_inverseAffine h, ← h_conjugates h]; rfl
theorem h_sBoxEval (x) : φ ((a).sBoxEval x) = (b).sBoxEval (Φ x) := by
  simp only [sBoxEval, h_mul h, h_add h, h_smul h, h_addc h, ← h_conjugates h]; rfl
theorem h_mixColumnsBytes (N s) :
    ((a).mixColumnsBytes N s).map φ = (b).mixColumnsBytes N (s.map φ) := by
  simp only [mixColumnsBytes, map_flatten_tab, List.map_cons, List.map_nil, h_add h, h_smul h,
    map_getD φ, h_z1 h]; rfl
theorem h_xtimeBits (x) : Φ ((a).xtimeBits x) = (b).xtimeBits (Φ x) := by
  simp only [xtimeBits, Byte.map, h_add h]
theorem h_bitwiseMixColumns (N s) :
    ((a).bitwiseMixColumns N s).map Φ = (b).bitwiseMixColumns N (s.map Φ) := by
  simp only [bitwiseMixColumns, map_flatten_tab, List.map_cons, List.map_nil, h_addByte h,
    h_xtimeBits h, map_getD Φ, h_z8 h]
theorem h_inverseShiftRows (N s) :
    ((a).inverseShiftRows N s).map Φ = (b).inverseShiftRows N (s.map Φ) := by
  simp only [inverseShiftRows, map_tab, map_getD Φ, h_z8 h]
theorem h_addRoundKeyBytes (s k) :
    ((a).addRoundKeyBytes s k).map φ = (b).addRoundKeyBytes (s.map φ) (k.map Φ) :=
  map_zipWith' (fun x y => by rw [h_add h, h_byteCombine h]) s k

variable (p : OWF)

theorem h_keyExpFwd (w) : ((a).keyExpFwd p w).map Φ = (b).keyExpFwd p (w.map Φ) := by
  unfold keyExpFwd
  rw [← List.map_take]
  generalize w.take (4 * p.Nk) = y0
  generalize hN : p.Nk = N
  conv => lhs; enter [2, 1, 2, 2]; rw [← hN]
  conv => rhs; enter [1, 2, 2]; rw [← hN]
  generalize p.Nk = i0
  generalize List.range' N _ = l
  induction l generalizing y0 i0 with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    split
    · rw [ih, List.map_append, map_word]
    · rw [ih, List.map_append, h_addBits h, map_word, map_word]

theorem h_keyExpBkwd (x k) :
    ((a).keyExpBkwd p x k).map Φ = (b).keyExpBkwd p (x.map Φ) (k.map Φ) := by
  simp only [keyExpBkwd, map_tab, h_inverseAffine h]
  congr; funext j; congr 1
  rw [← h_z8 h, ← map_getD Φ, ← map_getD Φ, ← h_addByte h]
  split
  · simp only [Byte.zipWith, Byte.map, h_addc h]
  · rfl

theorem h_keyExpCstrnts (w) :
    ((a).keyExpCstrnts p w).1.map φ = ((b).keyExpCstrnts p (w.map Φ)).1 ∧
    ((a).keyExpCstrnts p w).2.map Φ = ((b).keyExpCstrnts p (w.map Φ)).2 := by
  refine ⟨?_, h_keyExpFwd h p w⟩
  simp only [keyExpCstrnts, map_flatten_tab, List.map_cons, List.map_nil, h_add h, h_mul h,
    h_squareAndCombine h, h_byteCombine h, map_getD Φ, h_z8 h, h_keyExpBkwd h, List.map_drop,
    apply_ite (List.map Φ), map_rotWord, map_word, h_keyExpFwd h]

theorem h_encMid (o w k r) :
    ((a).encMid p o w k r).map Φ = (b).encMid p (o.map Φ) (w.map Φ) (k.map Φ) r := by
  simp only [encMid, apply_ite (List.map Φ), h_addBits h, map_roundKey]

theorem h_encState (i o w k r) : ((a).encState p i o w k r).map Φ =
    (b).encState p (i.map Φ) (o.map Φ) (w.map Φ) (k.map Φ) r := by
  cases r <;> simp only [encState, h_addBits h, map_roundKey, h_bitwiseMixColumns h, h_encMid h]

theorem h_encCstrnts (i o w k) : ((a).encCstrnts p i o w k).map φ =
    (b).encCstrnts p (i.map Φ) (o.map Φ) (w.map Φ) (k.map Φ) := by
  simp only [encCstrnts, map_flatten_tab]
  congr; funext r
  rw [map_zipWith' (h_add h), h_addRoundKeyBytes h, h_mixColumnsBytes h, map_shiftRows, h_z1 h,
    map_roundKey, ← h_encState h, ← h_encMid h, ← h_inverseShiftRows h]
  simp only [List.map_map, Function.comp_def, h_sBoxEval h, h_inverseSBoxEval h]

omit h in
/-- The constraints of degree 2, before lifting. -/
def part2 (z : ZK n Z) {m : Nat} (w : Vector Z m) : List Z :=
  let g := z.groupBytes w
  w.toList.map (fun wi => z.A.mul wi (z.A.add (z.cbit true) wi)) ++
    z.A.mul (g.getD 0 z.z8).b0 (g.getD 0 z.z8).b1 ::
      if p.em then [] else (z.keyExpCstrnts p (g.take (p.lke / 8))).1

omit h in
/-- The encryption constraints, on the grouped witness. -/
def part7 (z : ZK n Z) (w : List (Byte Z)) (x y : List B8) : List Z :=
  let wt (c : Nat) := (w.drop ((p.lke + c * p.lenc) / 8)).take (p.lenc / 8)
  if p.em then
    z.encCstrnts p (w.take (p.lam / 8)) (z.addBits (w.take (p.lam / 8)) (y.map z.cbyte)) (wt 0)
      ((p.expand x).map z.cbyte)
  else
    (tab p.beta fun c =>
      let inp := x.map z.cbyte
      let inb := if c = 1 then inp.modify 0 fun t => { t with b0 := z.A.add t.b0 (z.cbit true) } else inp
      z.encCstrnts p inb (roundKey 4 (y.map z.cbyte) c) (wt c)
        (z.keyExpCstrnts p (w.take (p.lke / 8))).2).flatten

omit h in
theorem allConstraints_eq (z : ZK n Z) {m : Nat} (w : Vector Z m) (x y : List B8) :
    z.allConstraints p w x y = (part2 p z w).map (z.A.lift · 5) ++ part7 p z (z.groupBytes w) x y := by
  simp only [allConstraints, owfConstraints, part2, part7]
  split <;> simp

theorem h_groupBytes {m : Nat} (w : Vector Z m) :
    ((a).groupBytes w).map Φ = (b).groupBytes (w.map φ) := by
  simp only [groupBytes, map_tab]
  congr; funext i
  have e : ∀ j, φ (w.getD j (a).z1) = (w.map φ).getD j (b).z1 := by
    intro j
    simp only [Vector.getD, Array.getD_eq_getD_getElem?, Vector.toArray_map, Array.getElem?_map]
    cases w.toArray[j]? <;> simp [h_z1 h]
  simp only [Byte.ofFn, Byte.map, e]

theorem h_part2 {m : Nat} (w : Vector Z m) : (part2 p a w).map φ = part2 p b (w.map φ) := by
  simp only [part2, List.map_append, List.map_cons, List.map_map, Vector.toList_map, Function.comp_def,
    h_mul h, h_add h, h_cbit h, ← h_groupBytes h, ← h_z8 h, ← map_getD Φ, apply_ite (List.map φ),
    (h_keyExpCstrnts h p _).1, List.map_take, List.map_nil]
  rfl

theorem h_part7 (w x y) : (part7 p a w x y).map φ = part7 p b (w.map Φ) x y := by
  have hc : ∀ l : List B8, (l.map (a).cbyte).map Φ = l.map (b).cbyte := fun l => by
    simp only [List.map_map, Function.comp_def, h_cbyte h]
  simp only [part7]
  split
  · simp only [h_encCstrnts h, h_addBits h, hc, List.map_take, List.map_drop]
  · simp only [map_flatten_tab, h_encCstrnts h, map_roundKey, hc, List.map_take, List.map_drop,
      (h_keyExpCstrnts h p _).2]
    congr; funext c; congr 1
    split
    · rw [← hc]
      cases x.map (a).cbyte with
      | nil => rfl
      | cons t l => simp [Byte.map, h_add h, h_cbit h]
    · exact hc x

end ZK
end Faest
