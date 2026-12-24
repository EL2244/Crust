import Rep3.Circuit.TwoLayersAlgebra
/-! The gadget for two layers of S-boxes is correct and satisfies (L1) in the printed order. No step relies on paths that cancel. -/
namespace Faest.Rep3
namespace TwoLayers
open Tower (lo hi Y)
variable {Γ : Frame} {t₀ t ρ o : Nat} {R : Quads State} {x y a : Sec B8} {ι : Type}

theorem aff_sum {f : State → ι → B8} : ∀ {l : List ι}, (∀ i ∈ l, Aff R fun s => f s i) → Aff R fun s => sum l (f s)
  | [], _ => .const 0
  | _ :: _, h => (h _ (.head _)).add (aff_sum fun i hi => h i (.tail _ hi))
theorem fixed_sum {f : State → ι → B8} : ∀ {l : List ι}, (∀ i ∈ l, Fixed R fun s => f s i) → Fixed R fun s => sum l (f s)
  | [], _ => .const 0
  | _ :: _, h => (h _ (.head _)).map₂ (· + ·) (fixed_sum fun i hi => h i (.tail _ hi))
theorem aff_join (hx : Aff R x) (hy : Aff R y) (ha : Aff R a) : Aff R (join x y a) := by unfold join; aff
theorem fixed_join (hx : Fixed R x) (hy : Fixed R y) (ha : Fixed R a) : Fixed R (join x y a) :=
  ⟨fun q => by simp only [join, hx.eq q, hy.eq q, ha.eq q, and_self]⟩
theorem aff_low (hx : Aff R x) : Aff R (low x) := hx.lo
theorem aff_high (hx : Aff R x) : Aff R (high x) := hx.hi
theorem aff_both (hx : Aff R x) : Aff R (both x) := hx.lo.add hx.hi
theorem aff_conj (hx : Aff R x) (k) : Aff R (conj x k) := hx.frob k

theorem holds_prepare (ht : t < Γ.last) (hx : Aff (Γ.R t ρ) x) (hy : Aff (Γ.R t ρ) y) :
    Holds Γ (prepare t x y) fun z => Aff (Γ.R (t + 1) ρ) z ∧ z Γ.s = x Γ.s * y Γ.s := by
  refine (Holds.mulBytes ht (aff_low hx) (aff_low hy) (.const 0) (has_lo _) (has_lo _) has_zero).bind fun p hp => ?_
  refine (Holds.mulBytes ht (aff_high hx) (aff_high hy) (.const 0) (has_hi _) (has_hi _) has_zero).bind fun q hq => ?_
  refine (Holds.mulBytes ht (aff_both hx) (aff_both hy) (.const 0) (has_both _) (has_both _) has_zero).bind fun r hr => ?_
  refine .pure ⟨aff_join hp.1 hq.1 hr.1, ?_⟩
  simp only [join, hp.2, hq.2, hr.2, low, high, both, lo]; grind

theorem holds_publish (ht : t < Γ.last) (ho : o < 16) (hx : Aff (Γ.R t (16 * t + o)) x) (hy : Aff (Γ.R t (16 * t + o)) y)
    (ha : Aff (Γ.R t (16 * t + o)) a) :
    Holds Γ (publish t o x y a) fun z => z.Ok Γ 0 (t + 1) (16 * t + o + 1) ∧ z.m Γ.s + z.r Γ.s = x Γ.s * y Γ.s + a Γ.s := by
  refine (Holds.maskedBytes ht ho (aff_low hx) (aff_low hy) (aff_low ha) (has_lo _) (has_lo _) (has_lo _)).bind fun p hp => ?_
  refine (Holds.maskedBytes ht ho (aff_high hx) (aff_high hy) (.const 0) (has_hi _) (has_hi _) has_zero).bind fun q hq => ?_
  refine (Holds.maskedBytes ht ho (aff_both hx) (aff_both hy) (aff_both ha) (has_both _) (has_both _) (has_both _)).bind fun r hr => ?_
  refine .pure ⟨⟨fixed_join hp.1.m hq.1.m hr.1.m, aff_join hp.1.r hq.1.r hr.1.r⟩, ?_⟩
  have mv (a b c : B8) (h : a + b = c) : a = c + b := by clear hp hq hr; grind
  simp only [join, mv _ _ _ hp.2, mv _ _ _ hq.2, mv _ _ _ hr.2, low, high, both, lo]; clear mv hp hq hr; grind

theorem holds_monomials (hx : Aff (Γ.R t₀ ρ) x) : ∀ n, t₀ + n ≤ Γ.last → Holds Γ (prepareMonomials t₀ x n) fun μ =>
    ∀ S ∈ monomials, S.length ≤ 2 ^ n → Aff (Γ.R (t₀ + n) ρ) (μ S) ∧ μ S Γ.s = S.all (x Γ.s).val.getLsbD
  | 0, _ => .pure fun
    | [], _, _ => ⟨.const true, rfl⟩
    | [i], _, _ => ⟨hx.val.getLsbD i, (Bool.and_true _).symm⟩
    | _ :: _ :: _, _, h => by simp at h
  | n + 1, hn => by
    rw [prepareMonomials]
    refine (holds_monomials hx n (by omega)).bind fun μ hμ => ?_
    refine (Holds.each (Q := fun S z => Aff (Γ.R (t₀ + (n + 1)) ρ) z ∧ z Γ.s = S.all (x Γ.s).val.getLsbD) fun S hS => ?_).imp
      fun ν hν S hS len => ?_
    · rw [List.mem_filter, decide_eq_true_eq] at hS
      have p := hμ _ (monomials_sub hS.1 (S.take_sublist (2 ^ n))) (by rw [List.length_take]; omega)
      have q := hμ _ (monomials_sub hS.1 (S.drop_sublist (2 ^ n))) (by rw [List.length_drop]; omega)
      exact (Holds.mulBits (by omega) p.1 q.1 (.const false)).imp fun z hz => ⟨hz.1, by
        rw [hz.2, p.2, q.2, Bool.xor_false, ← List.all_append, List.take_append_drop]⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at hν
      by_cases c : S.length ≤ 2 ^ n
      · rw [hν.2 S fun h => by omega]; exact ⟨(hμ S hS c).1.mono, (hμ S hS c).2⟩
      · exact hν.1 S ⟨hS, by omega, len⟩

attribute [local irreducible] monomials coefficient sum GF.npow prepareMonomials publish

/-- The byte `v`, as a wire before round `t` and as held after it. -/
structure Middle (Γ : Frame) (t₀ t : Nat) (v : B8) (z : Sec B8 × Held B8) : Prop where
  aff : Aff (Γ.At t) z.1
  val : z.1 Γ.s = v
  held : z.2.Ok Γ t₀ (t + 1) (16 * (t + 1)) ∧ z.2.m Γ.s + z.2.r Γ.s = v

theorem holds_first {h : Held B8} {v} (h₀ : t₀ + 3 ≤ t) (ht : t < Γ.last) (ok : h.Ok Γ t₀ t (16 * t)) (hv : h.m Γ.s + h.r Γ.s = v) :
    Holds Γ (first t₀ t h) (Middle Γ t₀ t (v ^ 254)) := by
  unfold first
  refine (holds_monomials ok.r 3 (by omega)).bind fun μ hμ => ?_
  replace hμ := fun S hS => hμ S hS (by have := (mem_monomials.1 hS).2; omega)
  extract_lets y
  have ay : Aff (Γ.At t) y := (ok.m.mono (t' := t) (ρ' := 16 * t)).param
    (fun m s => sum monomials fun S => coefficient (· ^ 254) S m * .ofBool (μ S s)) fun m =>
      aff_sum fun S hS => (((hμ S hS).1.mono (t' := t) (ρ' := 16 * t)).ofBool).smul _
  have vy : y Γ.s = v ^ 254 := by rw [← hv, ← lookUp]; exact sum_congr fun S hS => by rw [(hμ S hS).2]
  clear_value y; clear hμ
  generalize v ^ 254 = w at vy
  exact (holds_publish (o := 0) ht (by omega) (.const 1) ay (.const 0)).bind fun z hz => .pure ⟨ay, vy, hz.1.mono, hz.2.trans (by
    rw [vy, Lean.Grind.Semiring.add_zero, Lean.Grind.Semiring.one_mul])⟩

theorem unit_ok : unit.Ok Γ t₀ t ρ := ⟨.const 0, .const 1⟩

/-- `e₁` to `e_n` have been published. Only the masks of `e₁` to `e_k` reach `s_k`. -/
structure HasE (Γ : Frame) (t : Nat) (x : B8) (n : Nat) (e : Nat → Held B8) : Prop where
  one : (e 0).r Γ.s = 1
  ok : ∀ k, (e k).Ok Γ 0 (t + 1) (16 * t + k + 1)
  val : ∀ k, 1 ≤ k → k ≤ n → (e k).m Γ.s = (e k).r Γ.s + (e (k - 1)).r Γ.s * x ^ 2 ^ k

theorem holds_E (ht : t < Γ.last) (hx : Aff (Γ.R t (16 * t + 1)) x) : ∀ n, n ≤ 6 → Holds Γ (publishE t x n) (HasE Γ t (x Γ.s) n)
  | 0, _ => .pure ⟨rfl, fun _ => unit_ok, by omega⟩
  | n + 1, hn => by
    rw [publishE]
    refine (holds_E ht hx n (by omega)).bind fun e he => ?_
    refine (holds_publish (o := n + 1) ht (by omega) (he.ok n).r.mono (aff_conj hx _).mono (.const 0)).bind fun z hz => ?_
    refine .pure ⟨by rw [ite_eq_right (by omega)]; exact he.one, fun k => ?_, fun k k1 kn => ?_⟩
    · split; exact hz.1.mono; exact he.ok k
    · rw [ite_eq_right (show k - 1 ≠ n + 1 by omega)]
      split
      next c =>
        subst c; have := hz.2; unfold conj at this
        rw [Nat.add_sub_cancel]; generalize x Γ.s ^ 2 ^ (n + 1) = X at this; grind
      next => exact he.val k k1 (by omega)

/-- The first `n` of `f₆, …, f₀` have been published. No mask of a later one reaches `t_i`. -/
structure HasF (Γ : Frame) (t : Nat) (x : B8) (e : Nat → Held B8) (n : Nat) (f : Nat → Held B8) : Prop where
  one : (f 7).r Γ.s = 1
  ok : ∀ i, (f i).Ok Γ 0 (t + 1) (16 * t + (14 - i))
  val : ∀ i, i ≤ 6 → 7 ≤ n + i → (f i).m Γ.s =
    sum (toSix i) fun j => (e (j - i)).r Γ.s ^ 2 ^ i * ((f j).r Γ.s + (f (j + 1)).r Γ.s * x ^ 2 ^ (j + 1))

theorem holds_term {e f n i j} (h₀ : t₀ < t) (ht : t < Γ.last) (hx : Aff (Γ.R t (16 * t + 1)) x) (he : HasE Γ t (x Γ.s) 6 e)
    (hf : HasF Γ t (x Γ.s) e n f) (hj : j ∈ toSix i) : Holds Γ (term t₀ t x e f i j) fun z =>
      z.Ok Γ 0 (t + 1) (16 * t + (14 - i)) ∧ z.m Γ.s + z.r Γ.s =
        (e (j - i)).r Γ.s ^ 2 ^ i * ((if j = i then 0 else (f j).r Γ.s) + (f (j + 1)).r Γ.s * x Γ.s ^ 2 ^ (j + 1)) := by
  rw [mem_toSix] at hj
  show Holds Γ _ fun z : Held B8 => _ ∧ _ = conj (e (j - i)).r i Γ.s * (_ + _ * conj x (j + 1) Γ.s)
  have aS : Aff (Γ.R t₀ (16 * t + (13 - i))) (conj (e (j - i)).r i) := (aff_conj (he.ok _).r _).mono
  have one (c : j = i) : conj (e (j - i)).r i Γ.s = 1 := by rw [c, Nat.sub_self, conj, he.one, frob_one]
  unfold term
  generalize conj (e (j - i)).r i = S at aS one
  refine Holds.bind (P := fun z : Sec B8 => Aff (Γ.R t (16 * t + (13 - i))) z ∧ z Γ.s = S Γ.s * (f (j + 1)).r Γ.s) ?_ fun p hp => ?_
  · split
    next c => exact .pure ⟨(hf.ok _).r.mono, by rw [one c]; grind⟩
    split
    next c => exact .pure ⟨aS.mono, by rw [c, hf.one]; grind⟩
    exact (holds_prepare (by omega) aS (hf.ok (j + 1)).r.mono).imp fun z hz => ⟨hz.1.mono, hz.2⟩
  refine Holds.bind (P := fun z : Sec B8 => Aff (Γ.R t (16 * t + (13 - i))) z ∧ z Γ.s = S Γ.s * if j = i then 0 else (f j).r Γ.s) ?_
    fun q hq => ?_
  · split
    · exact .pure ⟨.const 0, by grind⟩
    exact (holds_prepare (by omega) aS (hf.ok j).r.mono).imp fun z hz => ⟨hz.1.mono, hz.2⟩
  exact (holds_publish ht (by omega) hp.1 (aff_conj hx _).mono hq.1).imp fun z hz => ⟨hz.1.mono, by rw [hz.2, hp.2, hq.2]; grind⟩

theorem holds_F {e} (h₀ : t₀ < t) (ht : t < Γ.last) (hx : Aff (Γ.R t (16 * t + 1)) x) (he : HasE Γ t (x Γ.s) 6 e) :
    ∀ n, n ≤ 7 → Holds Γ (publishF t₀ t x e n) (HasF Γ t (x Γ.s) e n)
  | 0, _ => .pure ⟨rfl, fun _ => unit_ok, by omega⟩
  | n + 1, hn => by
    rw [publishF]
    generalize hi : 6 - n = i
    refine (holds_F h₀ ht hx he n (by omega)).bind fun f hf => ?_
    refine (Holds.each fun j hj => holds_term h₀ ht hx he hf hj).bind fun z ⟨hz, _⟩ => ?_
    extract_lets new
    have ok : new.Ok Γ 0 (t + 1) (16 * t + (14 - i)) := ⟨fixed_sum fun j hj => (hz j hj).1.m, aff_sum fun j hj => (hz j hj).1.r⟩
    have val : new.m Γ.s + new.r Γ.s = _ := (sum_add ..).trans (sum_congr fun j hj => (hz j hj).2)
    clear_value new; clear hz
    refine .pure ⟨by rw [ite_eq_right (by omega)]; exact hf.one, fun k => ?_, fun k k6 kn => ?_⟩
    · split; exact ok.mono; exact hf.ok k
    by_cases c : k = i
    · subst c
      rw [toSix_cons k6, sum_cons, ite_eq_left rfl, Nat.sub_self, he.one, frob_one] at val ⊢
      rw [ite_eq_right (Nat.succ_ne_self k)]
      refine (by clear val; grind : ∀ m r a b c : B8, m + r = 1 * (0 + a) + b → b = c → m = 1 * (r + a) + c) _ _ _ _ _ val
        (sum_congr fun j hj => ?_)
      rw [mem_toSix] at hj
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right c, hf.val k k6 (by omega)]
      refine sum_congr fun j hj => ?_
      rw [mem_toSix] at hj
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

attribute [local irreducible] solve

/-- The masks of the first layer may reach `x`, as they do in the code. -/
theorem holds_second (h₀ : t₀ < t) (ht : t < Γ.last) (hx : Aff (Γ.R t (16 * t + 1)) x) :
    Holds Γ (second t₀ t x) fun z => z.Ok Γ t₀ (t + 1) (16 * (t + 1)) ∧ z.m Γ.s + z.r Γ.s = x Γ.s ^ 254 := by
  unfold second
  refine (holds_E ht hx 6 (by omega)).bind fun e he => (holds_F h₀ ht hx he 7 (by omega)).bind fun f hf => .pure ⟨⟨?_, (hf.ok 0).r.mono⟩, ?_⟩
  · exact (Fixed.pi fun k => (he.ok k).m).map₂ (solve · · 7 0) (Fixed.pi fun k => (hf.ok k).m)
  · exact solve_eq (s := fun k => (e k).r Γ.s) (t := fun k => (f k).r Γ.s) he.one hf.one he.val fun i h => hf.val i h (by omega)

end TwoLayers
open TwoLayers

theorem Holds.twoLayers {Γ : Frame} {t₀ t : Nat} {κ : Type} [DecidableEq κ] {l₁ l₂ : Layer κ} {h : κ → Held B8} {v : κ → B8}
    (a₁ : l₁.Affine) (a₂ : l₂.Affine) (h₀ : t₀ + 3 ≤ t) (ht : t < Γ.last) (hv : HoldsBytes Γ t₀ t h v) :
    Holds Γ (twoLayers t₀ t l₁ l₂ h) fun h' => HoldsBytes Γ t₀ (t + 1) h' (l₂.eval (l₁.eval v)) := by
  have k := hv.onHeld a₁
  unfold Rep3.twoLayers
  generalize l₁.onHeld h = h₁ at k
  refine (Holds.each fun i _ => holds_first h₀ ht (k i).1 (k i).2).bind fun mid hm => ?_
  have m (i) : Middle Γ t₀ t (l₁.eval v i) (mid i) := by
    unfold Layer.eval; split
    next c => exact hm.1 i c
    next c => rw [hm.2 i c]; exact ⟨Aff.add (k i).1.m.aff.mono (k i).1.r.mono, (k i).2, (k i).1.mono, (k i).2⟩
  generalize l₁.eval v = w at m
  refine (Holds.each fun i _ => holds_second (t₀ := t₀) (by omega) ht (Aff.mix a₂ (fun j => (m j).aff) i).mono).imp fun z hz i => ?_
  unfold Layer.eval; split
  next c => have := hz.1 i c; rwa [funext fun j => (m j).val] at this
  next c => rw [hz.2 i c]; exact HoldsBytes.onHeld a₂ (fun j => (m j).held) i

end Faest.Rep3
