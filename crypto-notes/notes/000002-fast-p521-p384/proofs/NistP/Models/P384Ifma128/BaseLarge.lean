import NistP.Models.P384Ifma128.Join
import NistP.Scalar.CombData.P384Ifma128BaseLarge
import NistP.Formulas.Shipped.TwoColumnsFirst
import NistP.Formulas.Shipped.TwoColumnsStep
import NistP.Formulas.Shipped.TwoColumnsEnd

/-!
# P-384, IFMA on 128-bit registers: `[k]G` with the large table

Lane `l` has two columns of fourteen entries, at the bit offsets `2 l` and `2 l + 1`.
-/
namespace NistP.Models.P384Ifma128
open NistP.Formulas NistP.Sched

section Model
variable {F : Type*} [CommRing F]

/-- The entries of the tables `m` and `m + 1` at bit offset `j`. -/
def twoEntries (tx ty : ℕ → ℕ → F) (u j m : ℕ) : List F :=
  look tx ty u m (topLarge m j) (lowLarge m j) ++ look tx ty u (m + 1) (topLarge (m + 1) j) (lowLarge (m + 1) j)

/-- A lane, from the pairs of entries `a m` and `b m` of its two columns: `[X, N, F]` of `A + 2 B`. -/
def laneLarge (a b : ℕ → List F) : List F :=
  two_columns_end.prog.eval
    ([4, 6, 8, 10, 12].foldl (fun s m => two_columns_step.prog.eval (s ++ (a m ++ b m)))
      (two_columns_first.prog.eval (a 0 ++ a 2 ++ (b 0 ++ b 2))))

def combLarge (tx ty : ℕ → ℕ → F) (u : ℕ) : List F :=
  join 2 (laneLarge (twoEntries tx ty u 0) (twoEntries tx ty u 1))
    (laneLarge (twoEntries tx ty u 2) (twoEntries tx ty u 3))

/-- The model of `[k]G` with the large table. -/
def coreBaseLarge (tx ty : ℕ → ℕ → F) (ex ey : ℕ → F) (k : ℕ) : List F :=
  patch exceptionalLarge ex ey k (combLarge tx ty (k + offsetLarge))

end Model

theorem reg_dblAdd_opp {A : Type*} [AddCommGroup A] {S : Schedule} {T : ℕ → ℕ → A} {x i a b : ℕ}
    (hs : S.Safe T x) (h : S.steps[i]? = some (.dblAdd a b true)) (ha : a < i) (hb : b < i) :
    S.reg T x i = S.reg T x a + S.reg T x a + S.reg T x b ∧ S.reg T x a ≠ S.reg T x b ∧
      S.reg T x a + S.reg T x a + S.reg T x b ≠ 0 := by
  have := Schedule.step_spec (T := T) (x := x) h
  have t : ∀ (l : List A) {j}, j < i → (l.take i).getD j 0 = l.getD j 0 := fun l j h => by
    simp [List.getD_eq_getElem?_getD, h]
  dsimp only at this
  rw [eval_dblAdd, ok_dblAdd_opp, t _ ha, t _ hb] at this
  exact ⟨this.1, (this.2 hs).2.2⟩

attribute [local irreducible] Schedule.reg Slp.eval

variable {H : P384.Point} {T : ℕ → ℕ → P384.Point} {tx ty : ℕ → ℕ → P384.F}

/-- The steps from `s` on look up the column at bit offset `j`, add its entries in pairs and add up the pairs. -/
def IsColumn (s j : ℕ) : Prop :=
  (∀ m < 14, p384_ifma128_base_large.steps[s + m]? = some (.look m (topLarge m j) (lowLarge m j)) ∧
    2 ^ (lowLarge m j).length = if m = 0 then 32 else 64) ∧
  (∀ i < 7, p384_ifma128_base_large.steps[s + if i = 0 then 14 else 13 + 2 * i]? =
    some (.add (s + 2 * i) (s + (2 * i + 1)))) ∧
  (∀ i < 6, p384_ifma128_base_large.steps[s + (16 + 2 * i)]? = some (.add (s + (14 + 2 * i)) (s + (15 + 2 * i))))

instance (s j : ℕ) : Decidable (IsColumn s j) := by unfold IsColumn; infer_instance

section Lanes
variable {u : ℕ} (hs : p384_ifma128_base_large.Safe T u)
  (ht : ∀ m < 14, ∀ i < (if m = 0 then 32 else 64), IsAff (T m i) (tx m i) (ty m i))
include hs ht

local notation "ρ" => Schedule.reg p384_ifma128_base_large T u

theorem two_points {s j : ℕ} (hc : IsColumn s j) (i : ℕ) (hi : i < 7) :
    ∃ P Q x y x' y', twoEntries tx ty u j (2 * i) = [x, y, x', y'] ∧ Rep.aff P x y ∧ Rep.aff Q x' y' ∧ AddOk P Q ∧
      ρ (s + if i = 0 then 14 else 13 + 2 * i) = P + Q := by
  have l := fun m (hm : m < 14) =>
    look_aff (u := u) (t := topLarge m j) (l := lowLarge m j) ((hc.1 m hm).2 ▸ ht m hm)
  obtain ⟨x, y, e, h⟩ := l (2 * i) (by omega)
  obtain ⟨x', y', e', h'⟩ := l (2 * i + 1) (by omega)
  rw [← Schedule.reg_look (hc.1 _ (by omega)).1] at h h'
  obtain ⟨r, ok⟩ := Schedule.reg_add hs (hc.2.1 i hi) (by split <;> omega) (by split <;> omega)
  exact ⟨_, _, x, y, x', y', by rw [twoEntries, e, e']; rfl, h, h', ok, r⟩

/-- Both columns as pairs of points that are still to be added, after `i` rows. -/
def Pending (T : ℕ → ℕ → P384.Point) (u s s' i : ℕ) (st : List P384.F) : Prop :=
  ∃ xR NR xU NU xS NS xV NV F, st = [xR, NR, xU, NU, xS, NS, xV, NV, F] ∧
    Rep.jacN (p384_ifma128_base_large.reg T u (s + (14 + 2 * i))) xR NR F ∧
    Rep.jacN (p384_ifma128_base_large.reg T u (s + (15 + 2 * i))) xU NU F ∧
    Rep.jacN (p384_ifma128_base_large.reg T u (s' + (14 + 2 * i))) xS NS F ∧
    Rep.jacN (p384_ifma128_base_large.reg T u (s' + (15 + 2 * i))) xV NV F

variable {s s' j j' : ℕ} (hc : IsColumn s j) (hc' : IsColumn s' j')
include hc hc'

theorem pending_first : Pending T u s s' 0 (two_columns_first.prog.eval
    (twoEntries tx ty u j 0 ++ twoEntries tx ty u j 2 ++ (twoEntries tx ty u j' 0 ++ twoEntries tx ty u j' 2))) := by
  obtain ⟨_, _, x0, y0, x1, y1, e0, a0, b0, k0, r0⟩ := two_points hs ht hc 0 (by decide)
  obtain ⟨_, _, x2, y2, x3, y3, e1, a1, b1, k1, r1⟩ := two_points hs ht hc 1 (by decide)
  obtain ⟨_, _, x4, y4, x5, y5, e2, a2, b2, k2, r2⟩ := two_points hs ht hc' 0 (by decide)
  obtain ⟨_, _, x6, y6, x7, y7, e3, a3, b3, k3, r3⟩ := two_points hs ht hc' 1 (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, _, e⟩ := two_columns_first.shape x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7
  erw [e0, e1, e2, e3]
  refine ⟨_, _, _, _, _, _, _, _, _, e, ?_⟩
  erw [r0, r1, r2, r3]
  exact two_columns_first.correct h₂ h₃ a0 b0 a1 b1 a2 b2 a3 b3 e k0.ne k0.ne_neg k1.ne k1.ne_neg k2.ne k2.ne_neg
    k3.ne k3.ne_neg

theorem pending_row {i : ℕ} (hi : i < 5) {st : List P384.F} (h : Pending T u s s' i st) :
    Pending T u s s' (i + 1) (two_columns_step.prog.eval
      (st ++ (twoEntries tx ty u j (2 * (i + 2)) ++ twoEntries tx ty u j' (2 * (i + 2))))) := by
  obtain ⟨xR, NR, xU, NU, xS, NS, xV, NV, F, rfl, hR, hU, hS, hV⟩ := h
  obtain ⟨_, _, x0, y0, x1, y1, e0, a0, b0, k0, r0⟩ := two_points hs ht hc (i + 2) (by omega)
  obtain ⟨_, _, x2, y2, x3, y3, e1, a1, b1, k1, r1⟩ := two_points hs ht hc' (i + 2) (by omega)
  obtain ⟨r2, k2⟩ := Schedule.reg_add hs (hc.2.2 i (by omega)) (by omega) (by omega)
  obtain ⟨r3, k3⟩ := Schedule.reg_add hs (hc'.2.2 i (by omega)) (by omega) (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, e⟩ := two_columns_step.shape xR NR xU NU xS NS xV NV F x0 y0 x1 y1 x2 y2 x3 y3
  rw [e0, e1]
  refine ⟨_, _, _, _, _, _, _, _, _, e, ?_⟩
  rw [ite_eq_right (by omega), show 13 + 2 * (i + 2) = 15 + 2 * (i + 1) by omega] at r0 r1
  rw [show 14 + 2 * (i + 1) = 16 + 2 * i by omega, r0, r1, r2, r3]
  exact two_columns_step.correct h₂ h₃ hR hU hS hV a0 b0 a1 b1 e k2.ne k2.ne_neg k3.ne k3.ne_neg k0.ne k0.ne_neg
    k1.ne k1.ne_neg

theorem laneLarge_spec (hlt : s < s')
    (hd : p384_ifma128_base_large.steps[s' + 27]? = some (.dblAdd (s' + 26) (s + 26) true)) :
    ∃ X N F, laneLarge (twoEntries tx ty u j) (twoEntries tx ty u j') = [X, N, F] ∧ Rep.jacN (ρ (s' + 27)) X N F := by
  have p := fun i hi st h => pending_row hs ht hc hc' (i := i) hi (st := st) h
  obtain ⟨xR, NR, xU, NU, xS, NS, xV, NV, F, e, hR, hU, hS, hV⟩ := p 4 (by decide) _ (p 3 (by decide) _
    (p 2 (by decide) _ (p 1 (by decide) _ (p 0 (by decide) _ (pending_first hs ht hc hc')))))
  obtain ⟨r2, k2⟩ := Schedule.reg_add hs (hc.2.2 5 (by omega)) (by omega) (by omega)
  obtain ⟨r3, k3⟩ := Schedule.reg_add hs (hc'.2.2 5 (by omega)) (by omega) (by omega)
  obtain ⟨r, ne, nz⟩ := reg_dblAdd_opp hs hd (by omega) (by omega)
  erw [r2, r3] at r ne nz
  simp only [laneLarge, List.foldl_cons, List.foldl_nil]
  erw [e]
  refine (two_columns_end.shape _ _ _ _ _ _ _ _ _).imp fun _ => Exists.imp fun _ => Exists.imp fun _ e' => ⟨e', ?_⟩
  have := two_columns_end.correct h₂ h₃ hR hU hS hV e' k2.ne k2.ne_neg k3.ne k3.ne_neg ne.symm
    fun z => nz (by rw [← z]; module)
  rw [r]
  convert this using 1
  module

end Lanes

/-- STATUS: P-384, IFMA on 128-bit registers, `[k]G` with the large table: if the tables are right, the comb gives Jacobian coordinates of `k G` for every
`1 ≤ k < n` but two. -/
theorem combLarge_correct (hH : (2 : ℤ) • H = P384.G) (hT : p384_ifma128_base_large.TablesOk H T)
    (ht : ∀ m < 14, ∀ i < (if m = 0 then 32 else 64), IsAff (T m i) (tx m i) (ty m i))
    {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) (he : k ∉ exceptionalLarge) :
    ∃ X Y Z, combLarge tx ty (k + offsetLarge) = [X, Y, Z] ∧ Rep.jac (k • P384.G) X Y Z := by
  obtain ⟨hres, hs⟩ := (Certified.fixedBase P384 p384_ifma128_base_large.certified) H T hH hT k h0 hk
  have eo : p384_ifma128_base_large.recoding.x P384.n k = k + offsetLarge :=
    congrArg (k + ·) (by decide +kernel : 0x1c4e593f05e4691053f2f926dba7ac428989f34a999d6b41 = offsetLarge)
  rw [eo] at hres hs
  have hs := hs (by
    have : p384_ifma128_base_large.except = exceptionalLarge.map (· + offsetLarge) := by decide +kernel
    rw [this]; simpa using he)
  rw [Schedule.result_eq] at hres
  have hres : p384_ifma128_base_large.reg T (k + offsetLarge) 112 = k • P384.G := (one_smul ℤ _).symm.trans hres
  obtain ⟨_, _, _, eA, hA⟩ := laneLarge_spec (s := 0) (s' := 27) (j := 0) (j' := 1) hs ht (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)
  obtain ⟨_, _, _, eB, hB⟩ := laneLarge_spec (s := 55) (s' := 82) (j := 2) (j' := 3) hs ht (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)
  have d := fun i (hi : i < 2) => (Schedule.reg_dbl hs
    ((by decide +kernel : ∀ i < 2, p384_ifma128_base_large.steps[110 + i]? = some (.dbl (109 + i))) i hi) (by omega)).1
  obtain ⟨r, ok⟩ := Schedule.reg_add (i := 112) (a := 54) (b := 111) hs (by decide +kernel) (by decide) (by decide)
  have e : p384_ifma128_base_large.reg T (k + offsetLarge) 111 =
      2 ^ 2 • p384_ifma128_base_large.reg T (k + offsetLarge) 109 := by
    erw [d 1 (by decide), d 0 (by decide)]; module
  rw [← hres, r, e]
  rw [e] at ok
  rw [combLarge, eA, eB]
  exact join_correct hA hB 2 ok

/-- STATUS: P-384, IFMA on 128-bit registers: the model of `[k]G` with the large table gives Jacobian coordinates of `k G`
with `Z ≠ 0` for every `1 ≤ k < n`, if the tables and the two stored points are right. -/
theorem coreBaseLarge_correct (hH : (2 : ℤ) • H = P384.G) (hT : p384_ifma128_base_large.TablesOk H T)
    (ht : ∀ m < 14, ∀ i < (if m = 0 then 32 else 64), IsAff (T m i) (tx m i) (ty m i))
    {ex ey : ℕ → P384.F} (hx : ∀ i < 2, IsAff (exceptionalLarge.getD i 0 • P384.G) (ex i) (ey i))
    {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, coreBaseLarge tx ty ex ey k = [X, Y, Z] ∧ Rep.jac (k • P384.G) X Y Z :=
  patch_correct hx (combLarge_correct hH hT ht h0 hk)

end NistP.Models.P384Ifma128
