import Rep3.Circuit.SboxAlgebra
/-! The two S-boxes compute the inverse, in their rounds and under condition (L1). -/
namespace Faest.Rep3.Sbox
open Tower
variable {X : Type} {R : Quads X} {Γ : Frame} {t t₀ ρ : Nat} {c x : Sec B8}

theorem holds_scale (ht : t < Γ.last) (hc : Aff (Γ.R t ρ) c) (hx : Aff (Γ.R t ρ) x) (mc : c Γ.s ^ 16 = c Γ.s) :
    Holds Γ (scale t c x) fun z => Aff (Γ.R (t + 1) ρ) z ∧ z Γ.s = c Γ.s * x Γ.s :=
  (Holds.mulBytes (F := .F16) ht hc hx.lo (.const 0) mc (lo_mem _) (mem_le zero_mem)).bind fun _ a =>
  (Holds.mulBytes (F := .F16) ht hc hx.hi (.const 0) mc (hi_mem _) (mem_le zero_mem)).bind fun _ b =>
  .pure ⟨a.1.add (b.1.muls _), by simp only [a.2, b.2, lo]; clear a b mc; grind⟩

theorem holds_scale' (ht : t < Γ.last) (hc : Aff (Γ.R t ρ) c) (hx : Aff (Γ.R t ρ) x) (mc : c Γ.s ^ 4 = c Γ.s) (mx : x Γ.s ^ 16 = x Γ.s) :
    Holds Γ (scale' t c x) fun z => Aff (Γ.R (t + 1) ρ) z ∧ z Γ.s = c Γ.s * x Γ.s :=
  (Holds.mulBytes (F := .F4) ht hc hx.lo' (.const 0) mc (mem' mx).1 zero_mem).bind fun _ a =>
  (Holds.mulBytes (F := .F4) ht hc hx.hi' (.const 0) mc (mem' mx).2 zero_mem).bind fun _ b =>
  .pure ⟨a.1.add (b.1.muls _), by simp only [a.2, b.2, lo']; clear a b mc mx; grind⟩

theorem holds_norm (ht : t < Γ.last) (hx : Aff (Γ.R t ρ) x) :
    Holds Γ (norm t x) fun z => Aff (Γ.R (t + 1) ρ) z ∧ z Γ.s = x Γ.s ^ 17 :=
  (Holds.mulBytes (F := .F16) ht hx.lo hx.hi (hx.lo.pow2.add (hx.hi.pow2.smul (g * w))) (lo_mem _) (hi_mem _) (by
    simp only [Subfield.Has, add_pow16, mul_pow, pow_comm _ 2 16, lo_mem, hi_mem, w_mem, mem_le g_mem])).imp
    fun _ h => ⟨h.1, h.2.trans (norm_eq _)⟩

theorem holds_norm' (ht : t < Γ.last) (hx : Aff (Γ.R t ρ) x) (mx : x Γ.s ^ 16 = x Γ.s) :
    Holds Γ (norm' t x) fun z => Aff (Γ.R (t + 1) ρ) z ∧ z Γ.s = x Γ.s ^ 5 :=
  (Holds.mulBytes (F := .F4) ht hx.lo' hx.hi' (hx.lo'.pow2.add (hx.hi'.pow2.smul g)) (mem' mx).1 (mem' mx).2 (by
    simp only [Subfield.Has, add_pow4, mul_pow, pow_comm _ 2 4, mem' mx, g_mem])).imp
    fun _ h => ⟨h.1, h.2.trans (norm'_eq _)⟩

theorem holds_direct (ht : t + 4 ≤ Γ.last) (hx : Aff (Γ.R t ρ) x) :
    Holds Γ (direct t x) fun z => Aff (Γ.R (t + 4) ρ) z ∧ z Γ.s = x Γ.s ^ 254 := by
  refine (holds_norm (by omega) hx.pow16).bind fun N ⟨aN, eN⟩ => ?_
  have eN : N Γ.s ^ 4 = x Γ.s ^ 68 := by rw [eN, conj _ 16 17 17, conj _ 17 4 68]
  have mN : (N Γ.s ^ 4) ^ 16 = N Γ.s ^ 4 := by rw [eN, conj _ 68 16 68]
  refine (holds_norm' (by omega) aN.pow4 mN).bind fun n ⟨an, en⟩ => ?_
  have en : n Γ.s ^ 2 = x Γ.s ^ 170 := by rw [en, eN, conj _ 68 5 85, conj _ 85 2 170]
  refine (holds_scale' (t := t + 2) (by omega) an.pow2 aN.pow4.mono (by rw [en, conj _ 170 4 170]) mN).bind fun i ⟨ai, ei⟩ => ?_
  have ei : i Γ.s = x Γ.s ^ 238 := by rw [ei, en, eN, pow_add]
  exact (holds_scale (t := t + 3) (by omega) ai hx.pow16.mono (by rw [ei, conj _ 238 16 238])).imp fun z ⟨az, ez⟩ =>
    ⟨az, by rw [ez, ei, pow_add]⟩

theorem aff_coord {x : X → B8} (h : Aff R x) : ∀ i, Aff R fun s => coord (x s) i
  | 0 => h.lo.lo' | 1 => h.lo.hi' | 2 => h.hi.lo' | 3 => h.hi.hi'
theorem aff_sum {f : X → Fin 4 → B8} (h : ∀ i, Aff R fun s => f s i) : Aff R fun s => sum (f s) :=
  (((h 0).add (h 1)).add (h 2)).add (h 3)
theorem aff_form (n) {r : X → B8} {cross : Fin 4 × Fin 4 → X → B8} (hr : Aff R r) (h : ∀ p ∈ pairs, Aff R (cross p)) :
    Aff R fun s => form n (r s) (cross · s) := by
  unfold form; generalize pairs = l at h
  induction l with
  | nil => exact aff_sum fun i => (aff_coord hr i).pow2.muls _
  | cons p l ih => exact ((h p (.head _)).muls _).add (ih fun q hq => h q (.tail _ hq))

/-- For every `m`, both powers of `m + r` are affine in the prepared wires. -/
theorem holds_prepare (ht : t + 2 ≤ Γ.last) (hx : Aff (Γ.R t ρ) x) : Holds Γ (prepare t x) fun p =>
    p.Are Γ.s (x Γ.s) ∧ ∀ m, Aff (Γ.R (t + 2) ρ) (p.x21 m) ∧ Aff (Γ.R (t + 2) ρ) (p.x85 m) := by
  refine (Holds.each fun (p : Fin 4 × Fin 4) _ => Holds.mulBytes (F := .F4) (by omega) (aff_coord hx p.1) (aff_coord hx p.2) (.const 0)
    (coord_mem _ _) (coord_mem _ _) zero_mem).bind fun cross ⟨h, _⟩ => ?_
  have a (n) := aff_form n (hx.mono (t' := t + 1) (ρ' := ρ)) fun p hp => (h p hp).1
  have e (p) (hp : p ∈ pairs) := (h p hp).2.trans (Lean.Grind.Semiring.add_zero _)
  have e5 : _ = _ ^ 5 := form_eq add_pow4 (coord_mem _) e
  have e17 : _ = _ ^ 17 := form_eq add_pow16 (fun i => mem_le (coord_mem _ i)) e
  refine (holds_scale (by omega) (a 16) hx.pow4.mono (by rw [e17, conj _ 17 16 17])).bind fun r21 ⟨a21, e21⟩ => ?_
  refine (holds_norm' (by omega) (a 16) (by rw [e17, conj _ 17 16 17])).bind fun r85 ⟨a85, e85⟩ => ?_
  rw [e17] at e21 e85
  refine .pure ⟨⟨rfl, e5, e17, e21.trans (pow_add ..), e85.trans (pow_pow ..)⟩, fun m => ?_⟩
  have a5 := a 4; have a17 := a 16
  unfold Powers.x85 Powers.x21; dsimp only
  constructor <;> aff

attribute [local irreducible] GF.npow Powers.x21 Powers.x85 coord sum prepare maskedBytes Build.each in
theorem holds_oneRound {x : Held B8} (h₀ : t₀ + 2 ≤ t) (ht : t < Γ.last) (hx : x.Ok Γ t₀ t (16 * t)) :
    Holds Γ (oneRound t₀ t x) fun z => z.Ok Γ 0 (t + 1) (16 * t + 1) ∧ z.m Γ.s + z.r Γ.s = (x.m Γ.s + x.r Γ.s) ^ 254 := by
  refine (holds_prepare (by omega) hx.r).bind fun p ⟨e, a⟩ => ?_
  have hm : Fixed (Γ.R t (16 * t + 0)) x.m := hx.m.mono
  have a21 := hm.param p.x21 fun m => (a m).1.mono
  have a85 := hm.param p.x85 fun m => (a m).2.mono
  have mem : (p.x85 (x.m Γ.s) Γ.s ^ 2) ^ 4 = p.x85 (x.m Γ.s) Γ.s ^ 2 := by rw [e.x85, conj _ 85 2 170, conj _ 170 4 170]
  have one (i) := Holds.maskedBytes (F := .F4) (o := 0) ht (by omega) a85.pow2 (aff_coord a21 i) (.const 0) mem (coord_mem _ _) zero_mem
  refine (Holds.each fun i _ => one i).bind fun z ⟨h, _⟩ => ?_
  replace h (i : Fin 4) := h i (by revert i; decide)
  refine .pure ⟨⟨(Fixed.pi fun i => (h i).1.m).map fun m => (sum fun i => m i * basis i) ^ 4,
    (aff_sum fun i => (h i).1.r.muls (basis i)).pow4⟩, ?_⟩
  dsimp only
  rw [← add_pow4, ← inverse_eq, ← e.x85, ← e.x21, ← sum_coord (p.x21 _ _)]
  refine congrArg (· ^ 4) ?_
  have := (h 0).2; have := (h 1).2; have := (h 2).2; have := (h 3).2
  clear h one mem; simp only [sum]; grind only

end Faest.Rep3.Sbox
