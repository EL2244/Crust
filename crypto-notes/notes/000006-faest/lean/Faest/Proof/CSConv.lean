import Faest.Proof.CSHom
/-! Conversions between bit strings and byte lists; parameter facts. -/
namespace Faest

@[simp] theorem length_tab {α : Type} (n : Nat) (f : Nat → α) : (tab n f).length = n := by simp [tab]

theorem getD_tab {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (h : i < n) (d : α) :
    (tab n f).getD i d = f i := by
  simp [tab, List.getD_eq_getElem?_getD, List.getElem?_range h]

theorem getElem_tab {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (h : i < (tab n f).length) :
    (tab n f)[i] = f i := by simp [tab]

@[simp] theorem length_bytesOf {n : Nat} (x : BitVec n) : (bytesOf x).length = n / 8 := by
  simp [bytesOf]

theorem getLsbD_ofBytes (n : Nat) (l : List B8) (i : Nat) :
    (ofBytes n l).getLsbD i = (decide (i < n) && (l.getD (i / 8) 0).val.getLsbD (i % 8)) := by
  simp [ofBytes, getLsbD_bvOfFn, List.getD_eq_getElem?_getD]

theorem bytesOf_ofBytes {n : Nat} {l : List B8} (h : n = 8 * l.length) : bytesOf (ofBytes n l) = l := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [bytesOf, getElem_tab]
  apply GF.ext; apply bv_ext; intro j hj
  simp only [BitVec.getLsbD_extractLsb', getLsbD_ofBytes, hj, decide_true, Bool.true_and]
  rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega,
    decide_eq_true (show 8 * i + j < n by omega)]
  simp [List.getD_eq_getElem?_getD, h2]

theorem bit_bytesOf {n : Nat} (x : BitVec n) (i : Nat) (h : i / 8 < n / 8) :
    ((bytesOf x).getD (i / 8) 0).val.getLsbD (i % 8) = x.getLsbD i := by
  rw [bytesOf, getD_tab _ _ _ h]
  simp only [BitVec.getLsbD_extractLsb']
  rw [show 8 * (i / 8) + i % 8 = i by omega, decide_eq_true (show i % 8 < 8 by omega)]; rfl

theorem ofBytes_bytesOf {n : Nat} (h : n % 8 = 0) (x : BitVec n) : ofBytes n (bytesOf x) = x := by
  apply bv_ext; intro i hi
  rw [getLsbD_ofBytes, bit_bytesOf x i (by omega)]; simp [hi]

theorem bytesOf_setWidth {n m : Nat} (hm : m % 8 = 0) (h : m ≤ n) (x : BitVec n) :
    bytesOf (x.setWidth m) = (bytesOf x).take (m / 8) := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [bytesOf, List.getElem_take, getElem_tab]
  simp at h1
  apply GF.ext; apply bv_ext; intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  rw [decide_eq_true (show 8 * i + j < m by omega)]; simp

theorem bytesOf_inj {n : Nat} (h : n % 8 = 0) {x y : BitVec n} (e : bytesOf x = bytesOf y) : x = y := by
  rw [← ofBytes_bytesOf h x, e, ofBytes_bytesOf h]

/-- A bit witness in the plain algebra. -/
def bitVecP (n : Nat) {m : Nat} (b : BitVec m) : Vector (GF n × Nat) m :=
  Vector.ofFn fun i => (.ofBool (b.getLsbD i), 1)

theorem groupBytes_bits (n : Nat) {m : Nat} (b : BitVec m) :
    (pz n).groupBytes (bitVecP n b) = (bytesOf b).map (pz n).cbyte := by
  have e : ∀ j, (bitVecP n b).getD j (pz n).z1 = (pz n).cbit (b.getLsbD j) := by
    intro j
    by_cases hj : j < m
    · simp [bitVecP, Vector.getD, hj]; rfl
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [Vector.getD, hj]; rfl
  simp only [ZK.groupBytes, bytesOf, map_tab, e, ZK.cbyte, Byte.ofFn, BitVec.getLsbD_extractLsb']
  rfl

theorem ParamSet.paramsOK (s : ParamSet) : Ctx.ParamsOK s.params := by
  have hc : ∀ s : ParamSet, ∀ i, i < s.params.tau →
      s.params.ncom * s.params.N i ≠ 2 * s.params.lam * s.params.tau := by
    intro s; cases s <;> decide +kernel
  cases s <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, hc _, by decide, by decide +kernel⟩

theorem ParamSet.owf_std (s : ParamSet) : s.owf.Std := by cases s <;> simp [OWF.Std, owf, row]
theorem ParamSet.ell_eq (s : ParamSet) : s.params.ell = s.owf.ell := by cases s <;> decide

end Faest
