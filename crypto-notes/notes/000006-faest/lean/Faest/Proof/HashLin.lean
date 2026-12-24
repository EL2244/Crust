import Faest.Proof.CtxOK
import Faest.Proof.UPolyGF
import Faest.Proof.BitsLin
/-! Linearity of the universal hashes. -/
namespace Faest
open UPoly
namespace Ctx
variable (C : Ctx)

theorem horner_eq {n : Nat} (s : GF n) (x : List (GF n)) : horner s x = evalHigh s x := rfl

theorem horner_lin {n : Nat} (s a b : GF n) {x y z : List (GF n)} (hx : x.length = z.length)
    (hy : y.length = z.length)
    (h : ∀ i, i < z.length → z.getD i 0 = a * x.getD i 0 + b * y.getD i 0) :
    horner s z = a * horner s x + b * horner s y := by
  simp only [horner_eq]
  induction z generalizing x y with
  | nil =>
    cases x with
    | cons => simp at hx
    | nil => cases y with
      | cons => simp at hy
      | nil => simp only [evalHigh_nil]; grind
  | cons c z ih =>
    cases x with
    | nil => simp at hx
    | cons p x => cases y with
      | nil => simp at hy
      | cons q y =>
        have hx' : x.length = z.length := by simpa using hx
        have hy' : y.length = z.length := by simpa using hy
        have h0 : c = a * p + b * q := by simpa using h 0 (by simp)
        have := ih hx' hy' (fun i hi => by simpa using h (i + 1) (by simpa using hi))
        rw [evalHigh_cons, evalHigh_cons, evalHigh_cons, this, h0, hx', hy']; grind

/-- the hashed vector `x₀` of VOLEHash -/
def vh0 (x : Vector C.K C.P.ell) (m : Vector C.K 10) : List C.K := x.toList ++ m.toList.take 6

theorem vh0_length (x : Vector C.K C.P.ell) (m : Vector C.K 10) : (C.vh0 x m).length = C.P.ell + 6 := by
  simp [vh0]

theorem vh0_getD (x : Vector C.K C.P.ell) (m : Vector C.K 10) (i : Nat) (hi : i < C.P.ell + 6) :
    (C.vh0 x m).getD i 0 = if i < C.P.ell then x.getD i 0 else m.getD (i - C.P.ell) 0 := by
  unfold vh0
  split
  · rename_i h
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h, Vector.getD]
  · rename_i h
    have h2 : i - C.P.ell < 6 := by omega
    have h3 : i - C.P.ell < 10 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using h)]
    simp [h2, h3, Vector.getD]

/-- field element `i` of a challenge -/
def chF {n : Nat} (ch : BitVec n) (i : Nat) : C.K := ⟨ch.extractLsb' (i * C.P.lam) _⟩
/-- the 64-bit evaluation point after `i` field elements -/
def chT {n : Nat} (ch : BitVec n) (i : Nat) : C.K := ⟨(ch.extractLsb' (i * C.P.lam) 64).setWidth _⟩
def vhS (ch : C.Ch1) (j : Nat) : C.K := if j < 4 then C.chF ch (4 + j) else C.chT ch 8

theorem voleHash_getElem (ch : C.Ch1) (x : Vector C.K C.P.ell) (m : Vector C.K 10) (j : Nat) (hj : j < 4) :
    (C.voleHash ch x m)[j] = C.chF ch j * horner (C.vhS ch 0) (C.vh0 x m)
      + horner (C.vhS ch (j + 1)) (C.vh0 x m) + m.getD (6 + j) 0 := by
  simp only [voleHash, Vector.getElem_ofFn]; rfl

theorem zkHash_eq (ch : C.Ch2) (x0 : List C.K) (x1 : C.K) :
    C.zkHash ch x0 x1 = C.chF ch 0 * horner (C.chF ch 2) x0 + C.chF ch 1 * horner (C.chT ch 3) x0 + x1 := rfl

/-- VOLEHash is `K`-linear. -/
theorem voleHash_lin (ch : C.Ch1) (a b : C.K) {x y z : Vector C.K C.P.ell} {mx my mz : Vector C.K 10}
    (hz : ∀ i (h : i < C.P.ell), z[i] = a * x[i] + b * y[i])
    (hm : ∀ i (h : i < 10), mz[i] = a * mx[i] + b * my[i]) (j : Nat) (hj : j < 4) :
    (C.voleHash ch z mz)[j] = a * (C.voleHash ch x mx)[j] + b * (C.voleHash ch y my)[j] := by
  have hl : ∀ s, horner s (C.vh0 z mz) = a * horner s (C.vh0 x mx) + b * horner s (C.vh0 y my) := fun s =>
    horner_lin s a b (by simp [vh0_length]) (by simp [vh0_length]) (fun i hi => by
      rw [vh0_length] at hi
      rw [vh0_getD _ _ _ _ hi, vh0_getD _ _ _ _ hi, vh0_getD _ _ _ _ hi]
      split
      · rename_i h; rw [vec_getD_eq _ _ h, vec_getD_eq _ _ h, vec_getD_eq _ _ h]; exact hz i h
      · have h : i - C.P.ell < 10 := by omega
        rw [vec_getD_eq _ _ h, vec_getD_eq _ _ h, vec_getD_eq _ _ h]; exact hm _ h)
  have h : 6 + j < 10 := by omega
  rw [voleHash_getElem _ _ _ _ _ hj, voleHash_getElem _ _ _ _ _ hj, voleHash_getElem _ _ _ _ _ hj, hl, hl,
    vec_getD_eq _ _ h, vec_getD_eq _ _ h, vec_getD_eq _ _ h, hm _ h]
  grind

/-- `z = x + c·y` form. -/
theorem voleHash_add_smul (ch : C.Ch1) (c : C.K) {x y z : Vector C.K C.P.ell} {mx my mz : Vector C.K 10}
    (hz : ∀ i (h : i < C.P.ell), z[i] = x[i] + c * y[i])
    (hm : ∀ i (h : i < 10), mz[i] = mx[i] + c * my[i]) (j : Nat) (hj : j < 4) :
    (C.voleHash ch z mz)[j] = (C.voleHash ch x mx)[j] + c * (C.voleHash ch y my)[j] := by
  have := C.voleHash_lin ch 1 c (x := x) (y := y) (z := z) (mx := mx) (my := my) (mz := mz)
    (fun i h => by rw [hz i h, GF.one_mul]) (fun i h => by rw [hm i h, GF.one_mul]) j hj
  rw [this, GF.one_mul]

/-- The last four masks enter as the identity. -/
theorem voleHash_last4 (ch : C.Ch1) (x : Vector C.K C.P.ell) {m m' : Vector C.K 10}
    (h : ∀ i (hi : i < 6), m[i] = m'[i]) (j : Nat) (hj : j < 4) :
    (C.voleHash ch x m)[j] + m[6 + j] = (C.voleHash ch x m')[j] + m'[6 + j] := by
  have e : C.vh0 x m = C.vh0 x m' := by
    unfold vh0; congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have : i < 6 := by simp at h1; omega
    simpa using h i this
  have h6 : 6 + j < 10 := by omega
  rw [voleHash_getElem _ _ _ _ _ hj, voleHash_getElem _ _ _ _ _ hj, e, vec_getD_eq _ _ h6, vec_getD_eq _ _ h6,
    GF.add_assoc, GF.add_self, GF.add_assoc _ m'[6 + j], GF.add_self]

/-- If the first six masks agree and the hashes agree, all masks agree. -/
theorem voleHash_mask_inj (ch : C.Ch1) (x : Vector C.K C.P.ell) {m m' : Vector C.K 10}
    (h : ∀ i (hi : i < 6), m[i] = m'[i]) (e : C.voleHash ch x m = C.voleHash ch x m') : m = m' := by
  apply Vector.ext; intro i hi
  by_cases h6 : i < 6
  · exact h i h6
  · have := C.voleHash_last4 ch x h (i - 6) (by omega)
    rw [e] at this
    have e2 : 6 + (i - 6) = i := by omega
    simp only [e2] at this
    have t := congrArg (fun z => (C.voleHash ch x m')[i - 6]'(by omega) + z) this
    simpa only [← GF.add_assoc, GF.add_self, GF.zero_add] using t

theorem zkHash_add_mask (ch : C.Ch2) (x0 : List C.K) (x1 : C.K) :
    C.zkHash ch x0 x1 = C.zkHash ch x0 0 + x1 := by
  rw [zkHash_eq, zkHash_eq, GF.add_zero]

theorem zkHash_of_all_zero (ch : C.Ch2) {x : List C.K} (h : ∀ t ∈ x, t = 0) : C.zkHash ch x 0 = 0 := by
  rw [zkHash_eq, horner_eq, horner_eq, evalHigh_of_all_zero h, evalHigh_of_all_zero h]; grind

end Ctx
end Faest
