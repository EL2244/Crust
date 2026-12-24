import NistP.Scalar.RecodeThm
import NistP.Spec.Curve

/-!
# The double-scalar multiplication `a G + b P` for secret scalars, by one complete addition

The two multiples are made apart and joined by one addition that is right for every pair of points.
The digits of `a` cannot be added inside the chain of `P` with incomplete formulas: `P` is the caller's,
and some valid `P` makes such a step exceptional (`exists_exceptional_point` has the conditions);
BoringSSL's `EC_POINT_mul` keeps the two products apart for this reason.
Selections are plain `if` here; nothing in this file is about time.  `Curve.jacJoin` in `WindowInstance` is a
`Join` on Jacobian coordinates.
-/
namespace NistP

variable {G : Type*} [AddCommGroup G] {S : Type*}

/-- What a complete addition by selection is made of: an incomplete addition that also tells whether
its operands are equal, a doubling, and a test for the point at infinity. -/
structure Join (G : Type*) [AddCommGroup G] (S : Type*) where
  Rep : S → G → Prop
  /-- the sum, and the flag "the operands are equal" -/
  addRaw : S → S → S × Bool
  dbl : S → S
  isInf : S → Bool
  isInf_iff : ∀ {s A}, Rep s A → (isInf s = true ↔ A = 0)
  /-- right for finite, different points; opposite ones give a representation of infinity -/
  addRaw_rep : ∀ {s t A B}, Rep s A → Rep t B → A ≠ 0 → B ≠ 0 → A ≠ B → Rep (addRaw s t).1 (A + B)
  addRaw_flag : ∀ {s t A B}, Rep s A → Rep t B → A ≠ 0 → B ≠ 0 → ((addRaw s t).2 = true ↔ A = B)
  dbl_rep : ∀ {s A}, Rep s A → A ≠ 0 → Rep (dbl s) (A + A)

namespace Join
variable (j : Join G S)

/-- The sum of two finite points: sum and double are both computed, and one is selected. -/
def addFinite (s t : S) : S := if (j.addRaw s t).2 then j.dbl s else (j.addRaw s t).1

/-- The complete addition: three selections, in the order in which code makes them. -/
def addComplete (s t : S) : S :=
  let r := j.addFinite s t
  let r := if j.isInf t then s else r
  if j.isInf s then t else r

theorem addFinite_rep {s t : S} {A B : G} (hs : j.Rep s A) (ht : j.Rep t B) (hA : A ≠ 0)
    (hB : B ≠ 0) : j.Rep (j.addFinite s t) (A + B) := by
  unfold addFinite
  split
  · rename_i h
    rw [← (j.addRaw_flag hs ht hA hB).1 h]
    exact j.dbl_rep hs hA
  · rename_i h
    exact j.addRaw_rep hs ht hA hB fun e => h ((j.addRaw_flag hs ht hA hB).2 e)

/-- STATUS: The addition by selection is right for every pair of points: equal, opposite, or at
infinity. -/
theorem addComplete_rep {s t : S} {A B : G} (hs : j.Rep s A) (ht : j.Rep t B) :
    j.Rep (j.addComplete s t) (A + B) := by
  simp only [addComplete]
  split
  · rename_i h
    rw [(j.isInf_iff hs).1 h, zero_add]; exact ht
  · rename_i hA
    split
    · rename_i h
      rw [(j.isInf_iff ht).1 h, add_zero]; exact hs
    · rename_i hB
      exact j.addFinite_rep hs ht (fun e => hA ((j.isInf_iff hs).2 e))
        fun e => hB ((j.isInf_iff ht).2 e)

/-- STATUS: Two multiplications that are right for all scalars (with infinity for the scalar zero) and
one complete addition give `a G + b P`. -/
theorem double_base {s t : S} {Gen P : G} {a b : ℕ} (hs : j.Rep s (a • Gen))
    (ht : j.Rep t (b • P)) : j.Rep (j.addComplete s t) (a • Gen + b • P) :=
  j.addComplete_rep hs ht

end Join

/-- The group itself is such a structure (the hypotheses can be met). -/
noncomputable example (G : Type*) [AddCommGroup G] : Join G G :=
  open Classical in
  { Rep := Eq
    addRaw := fun A B => (if A = B then 0 else A + B, decide (A = B))
    dbl := fun A => A + A
    isInf := fun A => decide (A = 0)
    isInf_iff := by rintro _ _ rfl; simp
    addRaw_rep := by rintro _ _ _ _ rfl rfl _ _ h; simp [h]
    addRaw_flag := by rintro _ _ _ _ rfl rfl _ _; simp
    dbl_rep := by rintro _ _ rfl _; rfl }

/-! ## Stand-ins

The multiplications need never meet infinity: the scalar zero is replaced by one, and masks say which
summands are to be dropped. -/

/-- One in place of zero. -/
def standIn (k : ℕ) : ℕ := if k = 0 then 1 else k

theorem standIn_range {n k : ℕ} (hn : 1 < n) (hk : k < n) : 1 ≤ standIn k ∧ standIn k < n := by
  unfold standIn; split <;> omega

theorem nsmul_ne_zero_of_lt {P : G} {n k : ℕ} (hP : addOrderOf P = n) (h1 : 1 ≤ k) (hk : k < n) :
    k • P ≠ 0 := by
  rw [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, hP]
  exact Nat.not_dvd_of_pos_of_lt h1 hk

/-- The join by masks: `mA` and `mB` say that the first and the second summand are to be dropped. -/
def joinMasked (addFin : S → S → S) (zero : S) (mA mB : Bool) (s t : S) : S :=
  if mA then (if mB then zero else t) else if mB then s else addFin s t

theorem joinMasked_rep {Rep : S → G → Prop} {addFin : S → S → S} {zero : S} (h0 : Rep zero 0)
    (hadd : ∀ {s t A B}, Rep s A → Rep t B → A ≠ 0 → B ≠ 0 → Rep (addFin s t) (A + B))
    {s t : S} {A B : G} (hs : Rep s A) (ht : Rep t B) (hA : A ≠ 0) (hB : B ≠ 0) (mA mB : Bool) :
    Rep (joinMasked addFin zero mA mB s t) ((if mA then 0 else A) + if mB then 0 else B) := by
  cases mA <;> cases mB <;> simp [joinMasked, hadd hs ht hA hB, hs, ht, h0]

/-- STATUS: If a multiplication is right for scalars in `[1, n)`, then running it on 1 in place of 0 and
selecting infinity for the scalar zero is right for all scalars in `[0, n)`. -/
theorem mul_standIn {Rep : S → G → Prop} {zero : S} (h0 : Rep zero 0) {P : G} {n : ℕ} (hn : 1 < n)
    {core : ℕ → S} (hcore : ∀ k, 1 ≤ k → k < n → Rep (core k) (k • P)) {k : ℕ} (hk : k < n) :
    Rep (if k = 0 then zero else core (standIn k)) (k • P) := by
  split
  · rename_i h; subst h; simpa using h0
  · rename_i h
    have := standIn_range hn hk
    simpa [standIn, h] using hcore _ this.1 this.2

/-- STATUS: The double-scalar multiplication without infinity in the multiplications. These are right for scalars in `[1,
n)` and points of order `n`; zero scalars are replaced by one, and `P = O` (flag `noP`) by any point `Q`
of order `n`, `G` say. An addition that is right for any two finite points and selections then give `a G
+ b P` for all `a, b < n` and `P` infinite or of order `n`. -/
theorem double_base_standIn {Rep : S → G → Prop} {addFin : S → S → S} {zero : S} (h0 : Rep zero 0)
    (hadd : ∀ {s t A B}, Rep s A → Rep t B → A ≠ 0 → B ≠ 0 → Rep (addFin s t) (A + B))
    {Gen P Q : G} {n : ℕ} (hn : 1 < n) (hG : addOrderOf Gen = n) (hQ : addOrderOf Q = n)
    {noP : Bool} (hP : if noP then P = 0 else P = Q)
    {base mul : ℕ → S} (hbase : ∀ k, 1 ≤ k → k < n → Rep (base k) (k • Gen))
    (hmul : ∀ k, 1 ≤ k → k < n → Rep (mul k) (k • Q)) {a b : ℕ} (ha : a < n) (hb : b < n) :
    Rep (joinMasked addFin zero (decide (a = 0)) (decide (b = 0) || noP)
      (base (standIn a)) (mul (standIn b))) (a • Gen + b • P) := by
  have ra := standIn_range hn ha
  have rb := standIn_range hn hb
  have := joinMasked_rep h0 hadd (hbase _ ra.1 ra.2) (hmul _ rb.1 rb.2)
    (nsmul_ne_zero_of_lt hG ra.1 ra.2) (nsmul_ne_zero_of_lt hQ rb.1 rb.2)
    (decide (a = 0)) (decide (b = 0) || noP)
  convert this using 2
  · by_cases h : a = 0 <;> simp [h, standIn]
  · cases noP <;> by_cases h : b = 0 <;> simp_all [standIn]

/-! ## Why the two chains are not interleaved -/

/-- STATUS: In a chain that mixes multiples of `G` and of `P`, let `u G + v P` be the accumulator and `d
G + e P` the point added. Unless `u ≡ d` or `v ≡ e` modulo the prime order `n`, there is a finite
multiple `P` of `G` for which the two are equal, so that the addition is exceptional. -/
theorem exists_exceptional_point {Gen : G} {n : ℕ} (hn : n.Prime) (hG : addOrderOf Gen = n)
    {u v d e : ℤ} (hu : NzMod n (u - d)) (hv : NzMod n (v - e)) :
    ∃ c : ℤ, c • Gen ≠ 0 ∧ u • Gen + v • c • Gen = d • Gen + e • c • Gen := by
  have hp : Prime (n : ℤ) := Nat.prime_iff_prime_int.1 hn
  obtain ⟨x, y, hxy⟩ := (hp.coprime_iff_not_dvd).2 hv
  have key : (n : ℤ) ∣ (u + v * ((d - u) * y)) - (d + e * ((d - u) * y)) :=
    ⟨(u - d) * x, by linear_combination (d - u) * hxy⟩
  refine ⟨(d - u) * y, (nzMod_iff hG _).1 fun h => hu ?_, ?_⟩
  · have := dvd_sub key (h.mul_left (v - e))
    convert this using 1; ring
  · simp only [smul_smul, ← add_smul]
    exact zsmul_congr hG key

/-- STATUS: On P-384 and P-521: whatever nonzero multiple `v P` the accumulator holds when a nonzero
multiple `d G` is first added, some finite point `P` of the curve makes this addition exceptional. -/
theorem mixing_is_exceptional (C : Curve) {v d : ℤ} (hv : NzMod C.n v) (hd : NzMod C.n d) :
    ∃ P : C.Point, P ≠ 0 ∧ ¬ AddOk (v • P) (d • C.G) := by
  obtain ⟨c, hc, h⟩ := exists_exceptional_point C.n_prime (C.addOrderOf_eq C.G_ne_zero)
    (u := 0) (v := v) (d := d) (e := 0) (by simpa using hd.neg) (by simpa using hv)
  exact ⟨c • C.G, hc, fun hok => hok.ne (by simpa using h)⟩

/-- The simplest case: `P = G` and equal digits. -/
example (Gen : G) (d : ℤ) : ¬ AddOk (d • Gen) (d • Gen) := fun h => h.ne rfl

end NistP
