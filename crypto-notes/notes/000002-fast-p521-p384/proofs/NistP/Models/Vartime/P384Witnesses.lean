import NistP.Protocol.RecoderExec
import NistP.Protocol.VartimeIfma256Tables
import NistP.Protocol.VartimeTables

/-!
# P-384, variable time: the models do not always give up

The theorems about these models allow `Z = 0`. Here the sums of two and of four multiples, as they stand in the theorems
`…_publicApi` and `p384Ifma256_publicApi_tables`, are run on one input each by native evaluation: they give `Z ≠ 0` and
the point that affine arithmetic gives. Where a theorem holds for any recoder, the recoder is `NistP.Vartime.recode`.
How often the models decide is bounded in `NistP.Protocol.RareSteps`, `RareIfma384` and `RareDoubles384`.
-/
namespace NistP.Models.Vartime.Witnesses384
open NistP.Vartime

def a : ℕ := 3 ^ 200
def b : ℕ := 5 ^ 150

/-- The point `c`, given a check that it is `k G`. -/
def point (k : ℕ) (c : ℕ × ℕ) (h : P384.isMul k (P384.gx, P384.gy) c = true) : P384.Point :=
  .some c.1 c.2 (Curve.isMul_sound (A := (P384.gx, P384.gy)) P384.G_isAff h).1

/-- `a G`. -/
def A : P384.Point := point a
  (0x8431f65646f1a9fd64333da2687925c55eafa25a69e476e3da1cf415a1f05db42c4c05ea4469179ee0f90c2d70213dac,
   0xb0162f02d0ff9d64a3f6f92c0017504ee441ea61242f1bdbdd6fcab0eb2915b91c538d435c6d3f400315c42c60e7a4a5) (by decide +kernel)

/-- `b G`. -/
def B : P384.Point := point b
  (0xbce7a67d9505ff55a262c2fac40acdce8734c996271cfda9efc30321f9bd609b456060ac5b6636c0086868f451417b7,
   0x8ca7ac3503ff17009c9c2fb184cef0e742ec4a28a1b994f1e63d1bdbaba2563ed98bd1f008aab00dd493f3bcbea042ff) (by decide +kernel)

/-- `Z ≠ 0`, and `X, Y, Z` are Jacobian coordinates of `k G` as affine arithmetic computes it. -/
def gives (k : ℤ) (r : Fast P384) : Bool :=
  (params384.mul (k % params384.n).toNat params384.g).any fun e =>
    r.2.2 != 0 && r.1 == e.1 * r.2.2 ^ 2 && r.2.1 == e.2 * r.2.2 ^ 3

/-- `f` gives `7 ^ 136 G + 11 ^ 110 A`. -/
def two (f : P384.S → P384.S → P384.Point → Fast P384) : Bool :=
  gives (7 ^ 136 + 11 ^ 110 * a) (f (7 ^ 136) (11 ^ 110) A)

/-- `f` gives `7 ^ 68 A - 11 ^ 55 B + (13 ^ 51 + 2 ^ 192 17 ^ 46) G`. -/
def four (f : ℤ → ℤ → ℤ → ℤ → Bool → P384.Point → P384.Point → Fast P384) : Bool :=
  gives (7 ^ 68 * a - 11 ^ 55 * b + 13 ^ 51 + 2 ^ 192 * 17 ^ 46) (f (7 ^ 68) (-11 ^ 55) (13 ^ 51) (17 ^ 46) true A B)

/-- The sums over tables of 16 odd multiples of the given points, with the stored tables of `G` of the ADX design. -/
def summers {make} (hm : MakesTables (C := P384) make) (signed : Bool) (w : ℕ) :
    Summer P384 192 × Summer P384 192 :=
  (tableSummer hm (h := P384Adx.pair 1) (ng := 256) (nh := 0) ⟨P384Adx.constants.g, nofun⟩ signed false 120 384 (recode [6, 1, 10, 1]),
    tableSummer hm P384Adx.constants signed true 120 384 (recode [6, 6, w, 9]))

def adx := summers makeSteps_ok true 10

def portable := summers (makePortable_ok (C := P384) (mul_inv_cancel₀ P384.two_ne_zero_F)) false 9

theorem tables_two : [adx.1.sum2, portable.1.sum2].all two = true := by native_decide

theorem tables_four : [adx.2.sum4, portable.2.sum4].all four = true := by native_decide

theorem ifma128_two : two (p384Ifma128Steps (recode [7, 1, 10, 1])).sum2 = true := by native_decide

theorem ifma256_two : two p384Ifma256Two = true := by native_decide

theorem ifma256_four : four p384Ifma256Four = true := by native_decide

theorem ifma512_two : two p384Ifma512Two = true := by native_decide

theorem ifma512_four : four p384Ifma512Four = true := by native_decide

theorem avx2_two : two p384Avx2Two = true := by native_decide

theorem avx512f_four : four p384Avx512fFour = true := by native_decide

/-! The models give tables as functions, which are computed again at every look-up; three runs keep the values in arrays. -/

def store {α : Type} (n : ℕ) (f : ℕ → α) : Array α := Array.ofFn (n := n) fun i => f i

def recall {α : Type} (s : Array α) (f : ℕ → α) (i : ℕ) : α := if h : i < s.size then s[i] else f i

theorem recall_store {α : Type} (n : ℕ) (f : ℕ → α) : recall (store n f) f = f :=
  funext fun i => by simp [recall, store]

open P384Ifma128.Half in
theorem ifma128_four : four p384Ifma128Four = true := by
  have : p384Ifma128Four = fun k₀ k₁ k₂ k₃ (good : Bool) P Q =>
      let p := co (NistP.Vartime.coords P)
      let q := co (NistP.Vartime.coords Q)
      let u := ofP (multiple p (q 15).Z) (bits k₀)
      let v := ofQ (multiple q (p 15).Z) (bits k₀) (bits k₁)
      let u := recall (store 40 u) u
      let v := recall (store 40 v) v
      if good ∧ Ok k₀ k₁ k₂ k₃ then
        P384Ifma128.Half.second pair (bits k₀) (bits (oddPair k₂ k₃).1) (bits (oddPair k₂ k₃).2) 3⁻¹ 4⁻¹ ((q 15).Z * (p 15).Z * factor u v)
          (recall (store 40 (level u v)) (level u v))
      else (0, 0, 0) := by
    simp only [recall_store]; rfl
  rw [this]
  native_decide

open P384Avx2.Half in
theorem avx2_four : four p384Avx2Four = true := by
  have : p384Avx2Four = fun k₀ k₁ k₂ k₃ (good : Bool) P Q =>
      let p := both (NistP.Vartime.coords P) (NistP.Vartime.coords Q)
      guarded (fun _ => True) (fromTables 3⁻¹ (recall (store 4 (table p)) (table p)) (P384Avx2.Half.frame p)
        (entryAt (doubleTables P384Avx2.halfWords 2))) k₀ k₁ k₂ k₃ good := by
    simp only [recall_store]; rfl
  rw [this]
  native_decide

open P384Avx512f in
theorem avx512f_two : two p384Avx512fTwo = true := by
  have : p384Avx512fTwo = fun a b P =>
      let s := run (NistP.Vartime.coords P).1 (NistP.Vartime.coords P).2
      let s := recall (store 384 s) s
      triple (mul2FromTables 2⁻¹ (recall (store 8 (table s)) (table s)) (prodAll (share s))
        (entryAt (doubleTables sumsWords 4)) a.val b.val) := by
    simp only [recall_store]; rfl
  rw [this]
  native_decide

/-- STATUS: P-384, all designs: on one input each, the field-level models of the variable-time sums of two and of four
multiples give `Z ≠ 0` and the point that affine arithmetic gives (native evaluation; the formulas of the portable design with the
stored tables of the ADX design; lists of steps from `NistP.Vartime.recode`). -/
theorem decided :
    ([adx.1.sum2, portable.1.sum2].all two && [adx.2.sum4, portable.2.sum4].all four &&
      [(p384Ifma128Steps (recode [7, 1, 10, 1])).sum2, p384Ifma256Two, p384Ifma512Two, p384Avx2Two,
        p384Avx512fTwo].all two &&
      [p384Ifma128Four, p384Ifma256Four, p384Ifma512Four, p384Avx2Four, p384Avx512fFour].all four) = true := by
  rw [tables_two, tables_four]
  simp only [List.all_cons, List.all_nil, ifma128_two, ifma256_two, ifma512_two, avx2_two, avx512f_two, ifma128_four,
    ifma256_four, ifma512_four, avx2_four, avx512f_four, Bool.and_self]

end NistP.Models.Vartime.Witnesses384
