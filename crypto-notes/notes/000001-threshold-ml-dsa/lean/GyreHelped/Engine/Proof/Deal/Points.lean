import GyreHelped.Engine.Statement.Deal
import GyreHelped.Engine.Proof.Deal.Maps
/-! # Points, interpolation and members from a start, for the proofs of dealing

The weights `helperWeight` are the values of Lagrange's basis, so `throughLanes` is the value at the lanes of the
interpolation through the helpers that it reads, and it gives the lanes of any polynomial of degree below their number
(`throughLanes_toHelpers`). `within m start n` has `n` members for `n ≤ m`. -/
noncomputable section
namespace GyreHelped.Engine.Deal
open Classical Finset Function Common Polynomial
open scoped BigOperators

theorem q_val : q = 8380417 := rfl

theorem helper_inj {M : ℕ} (hM : M ≤ 1024) : Injective (helperPt (M := M)) := helperPt_injective (by rw [q_val]; omega)
theorem lane_inj {κ : ℕ} (hκ : κ ≤ 1024) : Injective (lanePt (κ := κ)) := lanePt_injective (by rw [q_val]; omega)
theorem helper_ne_lane {M κ : ℕ} (hM : M ≤ 1024) (hκ : κ ≤ 1024) (a : Fin M) (s : Fin κ) : helperPt a ≠ lanePt s :=
  helperPt_ne_lanePt (by rw [q_val]; omega) a s

theorem helperPt_ne_zero {M : ℕ} (hM : M ≤ 1024) (a : Fin M) : helperPt a ≠ 0 := fun h => by
  have := natCast_inj_lt (a := a.val + 1) (b := 0) (by have := a.2; rw [q_val]; omega) (by rw [q_val]; omega)
    (by rw [Nat.cast_zero]; exact h)
  omega

/-! ## Interpolation -/

theorem interpolate_congr {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → Fq) {r r' : ι → Fq} (h : ∀ i ∈ s, r i = r' i) :
    Lagrange.interpolate s x r = Lagrange.interpolate s x r' := by
  simp only [Lagrange.interpolate_apply]
  exact sum_congr rfl fun i hi => by rw [h i hi]

theorem natDegree_interpolate_le {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → Fq) (hx : Set.InjOn x s) (r : ι → Fq)
    {d : ℕ} (hd : #s ≤ d + 1) : (Lagrange.interpolate s x r).natDegree ≤ d := by
  have h := Lagrange.degree_interpolate_lt r hx (s := s)
  by_cases h0 : Lagrange.interpolate s x r = 0
  · rw [h0]; simp
  · have := (natDegree_lt_iff_degree_lt h0).2 (h.trans_le (by exact_mod_cast hd)); omega

theorem degree_lt_of_natDegree_le {P : Fq[X]} {d n : ℕ} (hP : P.natDegree ≤ d) (hn : d < n) : P.degree < n :=
  lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (lt_of_le_of_lt hP hn))

/-- A polynomial of degree below `#s` is its own interpolation through `s`. -/
theorem interpolate_eval_self {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → Fq) (hx : Set.InjOn x s) (P : Fq[X])
    (hP : P.degree < #s) : Lagrange.interpolate s x (fun i => P.eval (x i)) = P :=
  (Lagrange.eq_interpolate_of_eval_eq _ hx hP fun _ _ => rfl).symm

/-- The interpolation of values that agree on `s` with those of a polynomial of degree below `#s` is that polynomial. -/
theorem interpolate_eq_of_agree {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → Fq) (hx : Set.InjOn x s) (P : Fq[X])
    (hP : P.degree < #s) {r : ι → Fq} (h : ∀ i ∈ s, r i = P.eval (x i)) : Lagrange.interpolate s x r = P := by
  rw [interpolate_congr s x h, interpolate_eval_self s x hx P hP]

theorem throughLanes_eq_eval {M : ℕ} (κ : ℕ) (J : Finset (Fin M)) (v : Fin M → Fq) (s : Fin κ) :
    throughLanes κ J v s = (Lagrange.interpolate J helperPt v).eval (lanePt s) := by
  rw [throughLanes_apply, sum_helperWeight]

/-- Through any helpers `J`, the lanes of the points of a polynomial of degree below `#J` are its lanes. -/
theorem throughLanes_toHelpers {M : ℕ} (hM : M ≤ 1024) (κ : ℕ) (J : Finset (Fin M)) (P : Fq[X]) (hP : P.degree < #J) :
    throughLanes κ J (toHelpers M P) = toLanes κ P := by
  funext s
  rw [throughLanes_eq_eval, Maps.toLanes_apply]
  have e : (toHelpers M P : Fin M → Fq) = fun j => P.eval (helperPt j) := funext (toHelpers_apply M P)
  rw [e]
  exact congrArg (Polynomial.eval (lanePt s)) (interpolate_eval_self J helperPt (helper_inj hM).injOn P hP)

theorem degree_lanePoly_lt {κ : ℕ} (hκ : κ ≤ 1024) (ℓ : Fin κ → Fq) : (lanePoly κ ℓ).degree < κ := by
  rw [lanePoly_eq]
  simpa using Lagrange.degree_interpolate_lt ℓ (lane_inj hκ).injOn (s := univ)


/-! ## Members from a start, cyclically -/

theorem mod_lt_two {x m : ℕ} (h : x < 2 * m) : x % m = if x < m then x else x - m := by
  split_ifs with hx
  · exact Nat.mod_eq_of_lt hx
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem offset_of_add {s t m : ℕ} (hs : s < m) (ht : t < m) : ((s + t) % m + m - s) % m = t := by
  rcases lt_or_ge (s + t) m with h | h
  · rw [Nat.mod_eq_of_lt h, show s + t + m - s = t + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have h1 : (s + t) % m = s + t - m := by rw [mod_lt_two (by omega), if_neg (by omega)]
    rw [h1, show s + t - m + m - s = t by omega, Nat.mod_eq_of_lt ht]

theorem add_of_offset {s b m : ℕ} (hs : s < m) (hb : b < m) : (s + (b + m - s) % m) % m = b := by
  rcases lt_or_ge b s with h | h
  · rw [Nat.mod_eq_of_lt (show b + m - s < m by omega), show s + (b + m - s) = b + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hb]
  · rw [show b + m - s = (b - s) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show b - s < m by omega),
      show s + (b - s) = b by omega, Nat.mod_eq_of_lt hb]

theorem mem_within {m start n : ℕ} (b : Fin m) : b ∈ within m start n ↔ (b.val + m - start % m) % m < n := by
  simp [within]

theorem card_within {m start n : ℕ} (hn : n ≤ m) : #(within m start n) = n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : n = 0 := by omega
    subst this; simp [within]
  have hsm : start % m < m := Nat.mod_lt _ hm
  refine (card_nbij' (s := within m start n) (t := range n) (fun b => (b.val + m - start % m) % m)
    (fun t => ⟨(start % m + t) % m, Nat.mod_lt _ hm⟩) ?_ ?_ ?_ ?_).trans (card_range n)
  · intro b hb; simpa [mem_within] using hb
  · intro t ht
    have ht' : t < n := by simpa using ht
    rw [mem_coe, mem_within]; simp only
    rw [offset_of_add hsm (by omega)]; exact ht'
  · intro b _; exact Fin.ext (add_of_offset hsm b.2)
  · intro t ht
    have ht' : t < n := by simpa using ht
    exact offset_of_add hsm (by omega)

end GyreHelped.Engine.Deal
