import Rep3.Spec.ConstraintCircuit
import Rep3.Circuit.Logic
import Potluck.Threshold.Lagrange
/-! Products of secret polynomials, by evaluation and interpolation. -/
namespace Faest.Rep3.Constraint
open UPoly
variable {n : Nat} {X : Type} {R : Quads X}

theorem valueAt_eq (p : List (GF n)) (i) : valueAt p i = evalLow p (point i) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [evalLow_cons, ← ih]; rfl

theorem point_inj (hn : n = 128) {i j} (hi : i < 8) (hj : j < 8) (h : (point i : GF n) = point j) : i = j := by
  have := congrArg (·.val.toNat) h
  simp only [point, BitVec.toNat_ofNat] at this
  subst hn; omega

theorem length_mul {p q : List (GF n)} {d e} (hp : p.length = d + 1) (hq : q.length = e + 1) : (mulCoeffs p q).length = d + e + 1 := by
  have := length_mulCoeffs (p := p) (q := q) (by rintro rfl; simp at hp) (by rintro rfl; simp at hq)
  omega

theorem length_vanishing (k) : (vanishing k : List (GF n)).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [vanishing, length_mul (d := 1) rfl ih]; omega

theorem length_interpolate (v : Nat → GF n) (k) : (interpolate v k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [interpolate, length_addCoeffs, ih, length_vanishing]

section
variable [F : GF.IsField n] (hn : n = 128)
include hn

theorem vanishing_zero {k i} (hk : k ≤ 8) (hi : i < 8) : evalLow (vanishing k) (point i : GF n) = 0 ↔ i < k := by
  induction k with
  | zero => have := GF.zero_ne_one_of_pos F.pos; simp only [vanishing, evalLow_cons, evalLow_nil]; clear hn; grind
  | succ k ih =>
    have e : evalLow [point k, 1] (point i : GF n) = point k + point i := by simp only [evalLow_cons, evalLow_nil]; clear hn ih; grind
    rw [vanishing, evalLow_mulCoeffs, e]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases F.noZeroDiv _ _ h with h | h
      · have := point_inj hn (by omega) hi (GF.add_eq_zero_iff.1 h); omega
      · have := (ih (by omega)).1 h; omega
    · by_cases c : i = k
      · rw [c, GF.add_self, GF.zero_mul]
      · rw [(ih (by omega)).2 (by omega), GF.mul_zero]

theorem eval_interpolate (v : Nat → GF n) {k i} (hk : k ≤ 8) (hi : i < k) : evalLow (interpolate v k) (point i) = v i := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [interpolate, evalLow_addCoeffs, evalLow_map_mul, valueAt_eq]
    have z := vanishing_zero hn (k := k) (i := i) (by omega) (by omega)
    by_cases c : i < k
    · rw [z.2 c, GF.mul_zero, GF.add_zero, ih (by omega) c]
    · obtain rfl : i = k := by omega
      have := GF.mul_inverse (c ∘ z.1)
      clear hn ih z; grind

theorem poly_ext {p q : List (GF n)} {k} (hk : k ≤ 8) (hp : p.length = k) (hq : q.length = k)
    (h : ∀ i, i < k → evalLow p (point i) = evalLow q (point i)) : p = q := by
  refine List.ext_getElem (hp.trans hq.symm) fun j h1 h2 => Classical.byContradiction fun ne => ?_
  have := roots_lt F.noZeroDiv (p := List.zipWith (· + ·) p q) (l := (List.range k).map point)
    ⟨p[j] + q[j], List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩, ne ∘ GF.add_eq_zero_iff.1⟩
    (List.pairwise_map.2 (List.nodup_range.imp_of_mem fun a b ne e => ne
      (point_inj hn (by have := List.mem_range.1 a; omega) (by have := List.mem_range.1 b; omega) e)))
    (by simp only [List.forall_mem_map, List.mem_range]; intro i hi
        rw [evalLow_zipWith_add (hp.trans hq.symm), h i hi, GF.add_self])
  simp [hp, hq] at this
end

section
variable {p q : X → List (GF n)}

theorem aff_valueAt (h : Aff R p) (i) : Aff R fun s => valueAt (p s) i := ⟨fun {a b c d} r => by
  have h : BalList _ _ _ _ := h.bal r
  generalize p a = a', p b = b', p c = c', p d = d' at h
  induction h with
  | nil => exact Space.refl _
  | cons e _ ih =>
    change _ = _ at e ih ⊢
    simp only [valueAt_eq, evalLow_cons] at ih ⊢; rw [e, ih]; grind⟩

theorem aff_addCoeffs (hp : Aff R p) (hq : Aff R q) : Aff R fun s => addCoeffs (p s) (q s) :=
  .of_getD 0 (by simpa only [length_addCoeffs] using hp.length.map₂ max hq.length) fun i =>
    ((hp.getD i 0).add (hq.getD i 0)).congr fun _ => getD_addCoeffs ..

theorem aff_interpolate {v : Nat → X → GF n} {k} (h : ∀ i, i < k → Aff R (v i)) : Aff R fun s => interpolate (v · s) k := by
  induction k with
  | zero => exact .const []
  | succ k ih =>
    have ih := ih fun i _ => h i (by omega)
    exact aff_addCoeffs ih (.mapOver fun _ _ => (((h k (by omega)).add (aff_valueAt ih k)).muls _).muls _)

theorem aff_add (hp : Aff R p) (hq : Aff R q) : Aff R fun s => (signerAlg n).add (p s) (q s) :=
  aff_addCoeffs ((hp.length.map₂ (fun a b => List.replicate (max a b - a) (0 : GF n)) hq.length).aff.append hp)
    ((hp.length.map₂ (fun a b => List.replicate (max a b - b) (0 : GF n)) hq.length).aff.append hq)

theorem aff_addc (hp : Aff R p) (c) : Aff R fun s => (signerAlg n).addc (p s) c :=
  aff_addCoeffs hp (hp.length.map fun a => List.replicate (a - 1) (0 : GF n) ++ [c]).aff

theorem aff_lift (hp : Aff R p) (f) : Aff R fun s => (signerAlg n).lift (p s) f := by
  refine ((Aff.const (List.replicate f 0)).append (m := fun s => (p s).dropLast) ?_).append (.const [0])
  refine (hp.length.param (fun k s => tab (k - 1) fun i => (p s).getD i 0) fun _ => .tab fun i _ => hp.getD i 0).congr fun s => ?_
  refine List.ext_getElem (by simp [tab]) fun i hi _ => ?_
  have : i < (p s).length := by simp at hi; omega
  simp [tab, this]
end

/-- Known after `t` rounds, and of formal degree `d`. -/
structure Ready (Γ : Frame) (t d : Nat) (p : Poly n) : Prop where
  aff : Aff (Γ.At t) p
  length : (p Γ.s).length = d + 1

variable {Γ : Frame} {t t' d e : Nat} {p q : Poly n}

theorem Ready.mono (h : Ready Γ t d p) (ht : t ≤ t' := by omega) : Ready Γ t' d p := ⟨h.aff.mono, h.length⟩
theorem Ready.add (hp : Ready Γ t d p) (hq : Ready Γ t d q) : Ready Γ t d ((mkZK (onSecrets n)).A.add p q) :=
  ⟨aff_add hp.aff hq.aff, by simp [mkZK, onSecrets, signerAlg, length_addCoeffs, hp.length, hq.length]⟩
theorem Ready.smul (hp : Ready Γ t d p) (c) : Ready Γ t d ((mkZK (onSecrets n)).A.smul c p) :=
  ⟨hp.aff.map (Aff.id.smul c), (List.length_map _).trans hp.length⟩
theorem Ready.addc (hp : Ready Γ t d p) (c) : Ready Γ t d ((mkZK (onSecrets n)).A.addc p c) :=
  ⟨aff_addc hp.aff c, by simp [mkZK, onSecrets, signerAlg, length_addCoeffs, hp.length]⟩

theorem holds_times [GF.IsField n] (hn : n = 128) (hp : Ready Γ t d p) (hq : Ready Γ t e q) (ht : t < Γ.last := by omega)
    (hd : d + e < 8 := by omega) :
    Holds Γ (times t (d + e) p q) fun y => Ready Γ (t + 1) (d + e) y ∧ y Γ.s = mulCoeffs (p Γ.s) (q Γ.s) := by
  refine (Holds.each fun i _ => Holds.mulField hn ht (aff_valueAt hp.aff i) (aff_valueAt hq.aff i)).bind fun v h => .pure ?_
  have h i hi := h.1 i (List.mem_range.2 hi)
  refine ⟨⟨aff_interpolate fun i hi => (h i hi).1.mono, length_interpolate ..⟩, ?_⟩
  refine poly_ext hn hd (length_interpolate ..) (length_mul hp.length hq.length) fun i hi => ?_
  rw [eval_interpolate hn _ hd hi, (h i hi).2, evalLow_mulCoeffs, valueAt_eq, valueAt_eq]

end Faest.Rep3.Constraint
