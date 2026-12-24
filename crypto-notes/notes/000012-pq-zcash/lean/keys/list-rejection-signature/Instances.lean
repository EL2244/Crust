import OneActionUnlinkability
import ForkingTheorem
import WeightTest
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Algebra.Field.ZMod

/-! Small instances of the hypotheses. -/
set_option linter.unusedSectionVars false
open Finset Function Matrix
namespace ListRejectionSig

namespace ListSignerMasking

/-- a trial on two points with a list of two entries -/
theorem trial_instance : (⟨fun _ => 1, fun _ => 1 / 2, fun _ a => if a = 0 then 0 else 1,
    fun _ _ z => if z = 0 then 3 / 4 else 1 / 4, fun _ _ _ => 3 / 2, 3⟩ : Trial Unit (ZMod 2) 2).OK :=
  ⟨⟨fun _ => by simp, by simp⟩, ⟨fun _ => by norm_num, by simp⟩, fun _ _ _ => by dsimp only; split_ifs <;> norm_num,
    fun _ _ _ => by norm_num, by norm_num, two_pos⟩

theorem fib_of_inj {X Z W : Type*} [Fintype X] [DecidableEq Z] [Fintype W] (π : X → Z) (g : X → W) {m : ℝ}
    (hg : ∀ x y, π x = π y → g x = g y → x = y) (hm : (Fintype.card W : ℝ) ≤ m) : Fib π univ m := by
  intro x _
  have : (univ.filter fun y => π y = π x).card ≤ (univ : Finset W).card :=
    card_le_card_of_injOn g (fun _ _ => mem_coe.mpr (mem_univ _)) fun y hy z hz e =>
      hg y z ((mem_filter.mp (mem_coe.mp hy)).2.trans (mem_filter.mp (mem_coe.mp hz)).2.symm) e
  exact le_trans (by exact_mod_cast this) hm

/-- a uniform randomizer over both fields, with no grid -/
theorem geo_instance (F F' a c : Type*) [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F'] [DecidableEq F']
    [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c]
    (n : ℝ) (h : (Fintype.card (a → F) : ℝ) ≤ n) (h' : (Fintype.card (a → F') : ℝ) ≤ n) :
    Geo (Prod.fst : (a → F) × (a → F') → _) Prod.snd (fun _ : Unit => (0 : (c → F) × (c → F'))) univ n n 1 where
  T0 := univ_nonempty
  n0 := le_trans (Nat.cast_nonneg _) h
  inj := fib_of_inj _ (fun _ => ()) (fun x y e _ => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e)) rfl)
    (by simp)
  fib := fib_of_inj _ (fun x => x.1.2) (fun x y e e' => Prod.ext (Prod.ext (congrArg (·.1) e) e') rfl) h'
  fib' := fib_of_inj _ (fun x => x.1.1) (fun x y e e' => Prod.ext (Prod.ext e' (congrArg (·.1) e)) rfl) h
  fib1 := fib_of_inj _ Prod.snd (fun x y e e' => Prod.ext e e') h'
  fib1' := fib_of_inj _ Prod.fst (fun x y e e' => Prod.ext e' e) h
  tile := fun _ _ _ _ _ => rfl
  c1 := le_rfl
  c2 := by rw [card_univ, Fintype.card_unit, Nat.cast_one, mul_one]; exact div_self_le_one _

/-- a uniform weight meets the order-2 hypothesis with its collision probability -/
theorem ord_instance (X : Type*) [Fintype X] [Nonempty X] :
    Ord 1 1 (1 / Fintype.card X) (fun _ : X × Unit => 1 / (Fintype.card X : ℝ)) (fun _ => 1 / (Fintype.card X : ℝ))
      (fun _ => 1) Set.univ := by
  have : (0 : ℝ) < Fintype.card X := by positivity
  refine ⟨one_pos, le_rfl, one_pos, fun _ => by positivity, fun _ => one_pos, by simp, fun _ => by positivity,
    fun _ => by simp, fun _ h => absurd (Set.mem_univ _) h, by simp [this.ne'], by positivity, le_of_eq ?_⟩
  simp only [Xo, Real.one_rpow, mul_one, sum_const, card_univ, Fintype.card_prod, Fintype.card_unit, nsmul_eq_mul]
  rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; field_simp

/-- With 20 coordinates over two fields of two elements, one equation and one key, the bound is below 1 / 100. -/
theorem leftover_small : epsL 1 1 (1 / 2 ^ 40) (Qtwo (ZMod 2) (ZMod 2) (Fin 1) (2 ^ 20))
    (1 ^ 2 * (2 * 2 ^ 20 * (1 / 2 ^ 40))) 1 1 < 1 / 100 := by
  have q : Qtwo (ZMod 2) (ZMod 2) (Fin 1) (2 ^ 20) ≤ (2 ^ 12) ^ 2 := by norm_num [Qtwo]
  have q0 : 0 ≤ Qtwo (ZMod 2) (ZMod 2) (Fin 1) (2 ^ 20) := (Qtwo_pos (by positivity)).le
  have h : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  have b1 : ((1 : ℝ) / 2 ^ 40) ^ ((1 : ℝ) / 2) = 1 / 2 ^ 20 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have b2 : (1 * Qtwo (ZMod 2) (ZMod 2) (Fin 1) (2 ^ 20)) ^ ((1 : ℝ) / 2) ≤ 2 ^ 12 := by
    rw [one_mul, ← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by positivity, q⟩
  have b3 : Real.sqrt (1 * (1 ^ 2 * (2 * 2 ^ 20 * (1 / 2 ^ 40)))) ≤ 1 / 2 ^ 9 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
  rw [epsL, bal, h, b1]
  linarith

/-- lists of one challenge, no grid and no retry -/
theorem ls_instance {R M Y C Ω : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype M] [DecidableEq M]
    [AddCommGroup Y] [Module R Y] [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C] [Nonempty C] [Fintype Ω]
    (ι : C → R) (emb : Ω → M) (ρ : Ω → ℝ) (hρ : ∀ r, 0 ≤ ρ r) (D : M → ℝ) (hD : IsLaw D) :
    (⟨ι, fun l _ => l, emb, ρ, D, fun _ => 1, fun _ _ _ => 1, 1⟩ : LS R M Y C Ω C 1).OK := by
  refine ⟨fun _ _ => rfl, hρ, hD.nonneg, fun _ => zero_le_one, fun _ _ _ => zero_le_one, fun _ _ _ => le_rfl, one_pos,
    fun r _ => le_of_eq ?_, one_pos⟩
  rw [LS.pB_eq]
  simp only [LS.gbar, mul_one, (unif_isLaw (Y := Y)).sum, hD.sum, (unif_isLaw (Y := C)).sum]

/-- Lemma 1(a) on the two-point trial at M = 3 / 2: of the ideal mass 1, exactly 1 / 8 is missing,
which is the lemma's bound. -/
theorem ListTrial.small_instance :
    (small (3 / 2)).OK ∧ ∑ x, (small (3 / 2)).G x = 1 ∧ (small (3 / 2)).δ = 1 / 8 ∧
    (small (3 / 2)).δ0 + (small (3 / 2)).δ1 + (small (3 / 2)).δ2 = 1 / 8 := by
  have o2 : (2 : ZMod 2) = 0 := rfl
  refine ⟨small_ok (by norm_num), ?_, ?_, ?_⟩
  · rw [sum_shift (t := small (3 / 2))]
    norm_num [G, Trial.ideal, small, sum_two]
    rw [if_pos o2]; norm_num
  · rw [δ, sum_shift (t := small (3 / 2)), sum_shift (t := small (3 / 2)) (mass _)]
    simp only [mass, out_eq]
    norm_num [G, Trial.ideal, exact, keep, ker, pick, cum, ratio, small, sum_two]
    rw [if_pos o2, if_pos o2]; norm_num
  · norm_num [δ0, δ1, δ2, ratio, small, sum_two]
    rw [if_pos o2]; norm_num

/-- The same targets with the fair coin as reference and exact ratios, as in Proposition 2. -/
noncomputable def ListTrial.plain : ListTrial Unit (ZMod 2) 2 :=
  { small 1 with T0 := fun _ => 1 / 2, M0 := 1, u := fun l y a => (small 1).T l a (y + (small 1).v l a) / (1 / 2) }

/-- It meets the hypotheses of Proposition 2. The list loses nothing at M = 1, where a single challenge loses 1 / 4. -/
theorem ListTrial.plain_instance : plain.OK ∧ (∀ y, 0 < plain.P y) ∧ plain.T0 = plain.P ∧ plain.M0 = 1 ∧
    plain.u = plain.ratio ∧ plain.δ = 0 ∧ plain.single plain.M = 1 / 4 := by
  have o2 : (2 : ZMod 2) = 0 := rfl
  have s := small_ok one_pos
  have h : plain.OK := ⟨s.μ, s.P, fun _ => by norm_num [plain], s.T, fun _ _ _ => div_nonneg (s.T _ _ _) (by norm_num),
    one_pos, one_pos, two_pos⟩
  have p : ∀ y, 0 < plain.P y := fun _ => by norm_num [plain, small]
  refine ⟨h, p, rfl, rfl, rfl, (list_gain h p rfl rfl rfl).1.trans ?_, ?_⟩
  · norm_num [δ1, ratio, plain, small, sum_two]
    rw [if_pos o2]; norm_num
  · norm_num [single, ratio, plain, small, sum_two]
    rw [if_pos o2]; norm_num

/-- An implementation that accepts 1 % more often than the exact trial meets the hypotheses of Lemma 1(c) and
Condition C, with d = 1 / 25. -/
theorem ListTrial.small_implementation : let t := small 2; let q := fun l y a => (1 + 1 / 100) * t.exact l y a
    (∀ l y a, t.P y * q l y a ≤ (1 + 1 / 100) * t.T l a (y + t.v l a) / (t.M0 * t.M * (2 : ℕ))) ∧
    (∀ l y, ∑ a, t.exact l y a - 1 / 100 ≤ ∑ a, q l y a) ∧ (t.roundOf q (101 / 150) (1 / 100)).CondC 0 (1 / 25) 0 := by
  intro t q
  have h : t.OK := small_ok two_pos
  have e0 : ∀ l y a, 0 ≤ t.exact l y a := fun l y a => mul_nonneg (h.keep01 y).1 (h.ker0 l y a)
  have up : ∀ l y a, t.P y * q l y a ≤ (1 + 1 / 100) * t.T l a (y + t.v l a) / (t.M0 * t.M * (2 : ℕ)) := fun l y a => by
    have := (h.gap l y a).1
    rw [le_div_iff₀ (by norm_num [t, small])]
    exact sub_nonneg.mp ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 100) this).trans_eq (by simp only [q]; ring))
  have low : ∀ l y, ∑ a, t.exact l y a - 1 / 100 ≤ ∑ a, q l y a := fun l y => by
    have := sum_nonneg fun a (_ : a ∈ univ) => e0 l y a
    simp only [q, ← mul_sum]; linarith
  have c := small_spec.2.1
  have d : t.δ + 4 * 0 ≤ 0 := c.δ
  have g : ∑ x, t.G x = 1 := small_instance.2.1
  refine ⟨up, low, roundOf_condC h q (fun _ _ _ => mul_nonneg (by norm_num) (e0 _ _ _)) _ _ (by norm_num) up low ?_
    (by norm_num) le_rfl c.T ?_ (by norm_num [t, small]) (by norm_num [t, small]) (by norm_num) le_rfl one_pos⟩
  · have m := h.mass_le_p0.1
    have p : t.p0 = 2 / 3 := by norm_num [p0, keep, t, small, sum_two]
    have e : ∑ x, t.out q x = (1 + 1 / 100) * ∑ x, t.mass x := by
      simp only [mass, out, q, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    linarith
  · rw [g, show t.M0 * t.M = 3 by norm_num [t, small]]; linarith

/-- Residues modulo 2 and 3, an offset r₂ in {0, 1}, and the grid of even points. -/
theorem geo_grid : Geo (Prod.fst : (Fin 20 → ZMod 2) × (Fin 20 → ZMod 3) → _) Prod.snd
    (fun x : Fin 2 => ((fun _ => (x : ℕ), fun _ => (x : ℕ)) : (Unit → ZMod 2) × (Unit → ZMod 3)))
    (univ.filter fun y => y.1 () = 0) (3 ^ 20) (3 ^ 20) 1 where
  T0 := ⟨0, by simp⟩
  n0 := by positivity
  inj := fib_of_inj _ (fun _ => ()) (fun x y e _ => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e))
    ((by decide : ∀ a b : Fin 2, ((a : ℕ) : ZMod 2) = (b : ℕ) → a = b) _ _ (congrArg (·.1.2 ()) e))) (by norm_num)
  fib := fib_of_inj _ (fun x => x.1.2) (fun x y e e' => Prod.ext (Prod.ext (congrArg (·.1) e) e')
    ((by decide : ∀ a b : Fin 2, ((a : ℕ) : ZMod 2) = (b : ℕ) → a = b) _ _ (congrArg (·.2 ()) e))) (by norm_num)
  fib' := fib_of_inj _ (fun x => x.1.1) (fun x y e e' => Prod.ext (Prod.ext e' (congrArg (·.1) e))
    ((by decide : ∀ a b : Fin 2, ((a : ℕ) : ZMod 3) = (b : ℕ) → a = b) _ _ (congrArg (·.2 ()) e))) (by norm_num)
  fib1 := fib_of_inj _ Prod.snd (fun x y e e' => Prod.ext e e') (by norm_num)
  fib1' := fib_of_inj _ Prod.fst (fun x y e e' => Prod.ext e' e) (by norm_num)
  tile := by decide
  c1 := le_rfl
  c2 := by
    rw [show (univ.filter fun y : (Unit → ZMod 2) × (Unit → ZMod 3) => y.1 () = 0).card = 3 by decide]
    norm_num

abbrev V20 := (Fin 20 → ZMod 2) × (Fin 20 → ZMod 2)
abbrev Y1 := (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)
abbrev K20 := Matrix (Fin 1) (Fin 20) (ZMod 2) × Matrix (Fin 1) (Fin 20) (ZMod 2)

theorem card_V20 : (Fintype.card V20 : ℝ) = 2 ^ 40 := by norm_num [V20]

theorem geo_small : Geo (Prod.fst : V20 → _) Prod.snd (fun _ : Unit => (0 : Y1)) univ (2 ^ 20) (2 ^ 20) 1 :=
  geo_instance _ _ _ _ _ (by norm_num) (by norm_num)

/-- The leftover hash bound applied: for any key that depends on A, the mean distance is below 1 / 100. -/
theorem leftover_applied (t : K20 → Y1) :
    ∑ v : K20 × Y1, μ2 (ZMod 2) (ZMod 2) (Fin 20) (Fin 1) v.1 * unif Y1 v.2 *
      dU (shiftT v.2 univ) (rkOf Prod.fst Prod.snd (fun _ : Unit => 0) v.1 (t v.1))
        (fun _ : (V20 × Unit) × Unit => 1 / 2 ^ 40) < 1 / 100 := by
  have c : (Fintype.card (V20 × Unit) : ℝ) = 2 ^ 40 := by rw [Fintype.card_prod]; simpa using card_V20
  have o := ord_instance (V20 × Unit)
  rw [c] at o
  have b := leftover_hash_bound geo_small o (p1 := fun _ => 1 / 2 ^ 40) (fun _ => by simp) (ω := fun _ : Unit => 1)
    ⟨fun _ => zero_le_one, by simp⟩ (fun (_ : Unit) k _ => t k)
  have e1 : ∑ _x : V20, ((1 : ℝ) / 2 ^ 40) ^ 2 = 1 / 2 ^ 40 := by
    rw [sum_const, card_univ, nsmul_eq_mul, card_V20]; norm_num
  have e2 : ∑ _z : (V20 × Unit) × Unit, (1 : ℝ) / 2 ^ 40 = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, c]; norm_num
  rw [e1, e2] at b
  simp only [univ_unique, sum_singleton, one_mul, ciSup_const, Fintype.card_unit, Nat.cast_one] at b
  exact b.trans_lt leftover_small

abbrev V40 := (Fin 40 → ZMod 2) × (Fin 40 → ZMod 2)
abbrev Y10 := (Fin 10 → ZMod 2) × (Fin 10 → ZMod 2)
abbrev K40 := Matrix (Fin 10) (Fin 40) (ZMod 2) × Matrix (Fin 10) (Fin 40) (ZMod 2)

/-- A toy signer over V40 × Y10 with challenges 0 and 1, a uniform randomizer in V40 and a uniform response. -/
noncomputable def lsSmall : LS (ZMod 2) (V40 × Y10) Y10 (ZMod 2) (V40 × Unit) (ZMod 2) 1 :=
  ⟨id, fun l _ => l, fun x => (x.1, 0), fun _ => 1 / 2 ^ 80, unif _, fun _ => 1, fun _ _ _ => 1, 1⟩
/-- the map (A | I) -/
def fSmall (k : K40) : V40 × Y10 →ₗ[ZMod 2] Y10 := (k.1.mulVecLin.prodMap k.2.mulVecLin).coprod .id

theorem lsSmall_ok : lsSmall.OK := ls_instance _ _ _ (fun _ => by positivity) _ unif_isLaw

/-- The unlinkability theorem applied: for any two keys that depend on A and any test, the mean advantage is
below 1 / 100. -/
theorem unlink_applied (s s' : K40 → V40 × Y10)
    (D : K40 → Y10 → Y10 → Y10 → Fin 1 × ZMod 2 × V40 × Y10 → ((Y10 × Y10) × Unit → ZMod 2) → Bool) :
    let run := fun k e e' s => lsSmall.real (fSmall k) (shiftT e univ) e' (unif _) ⟨s, fun _ _ _ => 1, 1⟩ Prod.mk
      (fun _ _ => ()) fun x y z => if D k e e' x y z then 1 / 2 else -1 / 2
    LS.meanKeyOffsets (ZMod 2) (ZMod 2) (Fin 40) (Fin 10) (fun k e e' => |run k e e' (s k) - run k e e' (s' k)|)
      < 1 / 100 := by
  have cV : (Fintype.card V40 : ℝ) = 2 ^ 80 := by norm_num [V40]
  have cY : (Fintype.card Y10 : ℝ) = 2 ^ 20 := by norm_num [Y10]
  have sq : ∀ (X : Type) [Fintype X] [Nonempty X], ∑ x, unif X x ^ 2 = 1 / Fintype.card X := fun X _ _ => by
    have : (0 : ℝ) < Fintype.card X := by positivity
    simp only [unif, sum_const, card_univ, nsmul_eq_mul]; field_simp
  have G := geo_instance (ZMod 2) (ZMod 2) (Fin 40) (Fin 10) (2 ^ 40) (by norm_num) (by norm_num)
  have b := LS.unlink_one_action lsSmall lsSmall_ok G fSmall (fun _ _ => by simp [fSmall, lsSmall]) (fun _ => 1 / 2 ^ 80)
    (fun _ => by simp [lsSmall]) (sum_pos (fun _ _ => by norm_num [lsSmall]) univ_nonempty)
    (Equiv.refl _) (unif V40) (unif Y10) unif_isLaw unif_isLaw
    (fun _ => by simp only [lsSmall, unif, Fintype.card_prod V40, Nat.cast_mul, one_div_mul_one_div])
    Prod.fst Prod.snd id (fun _ _ => by simp [fSmall])
    (by simp only [lsSmall, mul_one, (unif_isLaw (Y := Y10)).sum, le_refl]) 1
    (fun _ => by simp only [lsSmall, mul_one, (unif_isLaw (Y := Y10)).sum, le_refl])
    1 (1 / 2 ^ 80) one_pos le_rfl (unif _) (fun _ => by unfold unif; positivity) unif_isLaw.sum.le (by positivity)
    (le_of_eq (by
      simp only [Xo, lsSmall, unif, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod V40,
        Fintype.card_prod (V40 × Unit), Fintype.card_prod (ZMod 2), Nat.cast_mul, cV, cY, ZMod.card]
      rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_neg_one]
      norm_num))
    (fun _ _ => unif _) (fun _ _ => unif_isLaw) (fun i : Bool => cond i s s') (fun _ _ => true) (fun _ _ => false)
    (fun _ _ _ _ _ _ => 1) (fun _ _ _ _ _ _ => 1) 1 1 (fun _ _ _ _ _ _ => zero_le_one) (fun _ _ _ _ _ _ => zero_le_one)
    one_pos one_pos (fun _ _ _ => Prod.mk) (fun _ _ _ => 1 / 2 ^ 20)
    (fun k _ e' rk => (colp_fibre _ univ _ (fib_of_inj _ Prod.fst (fun x y e e' => Prod.ext e' (by
      simpa [fSmall, e'] using e)) cV.le) _ fun x h => absurd (mem_univ x) h).trans_eq (by
        rw [sq, Fintype.card_prod, Nat.cast_mul, cV, cY]; norm_num))
    (fun _ _ _ _ _ => ()) (fun k e e' x y z => if D k e e' x y z then 1 / 2 else -1 / 2)
    (fun _ _ _ _ _ _ => by split_ifs <;> norm_num [abs_of_nonneg, abs_of_nonpos])
  refine b.trans_lt ?_
  have d : ∀ k e' s, lsSmall.d (fSmall k) e' (unif _) ⟨s, fun _ _ _ => 1, 1⟩ = 0 := fun _ _ _ => by
    simp [LS.d, LS.trial, LS.tgt, Trial.δ, Trial.δ0, lsSmall, unif]
  have r : ∑ r, lsSmall.ρ r = 1 := by
    simp only [lsSmall, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod V40, Nat.cast_mul, cV]; norm_num
  have p : ∑ _x : V40, ((1 : ℝ) / 2 ^ 80) ^ 2 = 1 / 2 ^ 80 := by
    rw [sum_const, card_univ, nsmul_eq_mul, cV]; norm_num
  have c1 := colp_fibre _ univ _ G.fib1 (unif V40) fun x h => absurd (mem_univ x) h
  have c2 := colp_fibre _ univ _ G.fib1' (unif V40) fun x h => absurd (mem_univ x) h
  rw [sq, cV] at c1 c2
  have b0 : devR Unit (1 / 2 ^ 20) ≤ 1 / 2 ^ 9 := Real.sqrt_le_iff.mpr ⟨by positivity, by
    have := Real.log_le_sub_one_of_pos two_pos
    simp only [Fintype.card_unit, Nat.cast_one, mul_one]; linarith⟩
  have b1 : ((1 : ℝ) / 2 ^ 80) ^ ((1 : ℝ) / 2) = 1 / 2 ^ 40 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have b2 : (2 * Qtwo (ZMod 2) (ZMod 2) (Fin 10) (2 ^ 40)) ^ ((1 : ℝ) / 2) ≤ 2 ^ 27 := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num [Qtwo]⟩
  have b3 : Real.sqrt (2 * (1 ^ 2 * (2 * 2 ^ 40 * (1 / 2 ^ 80)))) ≤ 1 / 2 ^ 19 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
  have b4 : Real.sqrt (1 ^ 2 * (2 * 2 ^ 40 * (1 / 2 ^ 80))) ≤ 1 / 2 ^ 19 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
  have b5 : Real.sqrt (colp Prod.fst (unif V40) + colp Prod.snd (unif V40)) ≤ 1 / 2 ^ 19 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  simp only [d, r, p, LS.meanKeyOffsets, ← sum_mul, (unif_isLaw (Y := Y10)).sum, μ2_isLaw.sum, one_mul,
    show lsSmall.pmin = 1 from rfl, Fintype.card_bool, Nat.cast_ofNat, Nat.cast_one, epsL, bal,
    show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, b1]
  linarith
end ListSignerMasking

namespace Fork
open ListSignerMasking

/-- A forger over the reals, for f = id and t = 1, that answers the challenge 0 or 1 with Z = c (t + r) at r = 1. -/
noncomputable def toy : Alg Unit (Fin 2) ℝ ℝ ℝ (WithLp 2 (ℝ × ℝ)) Unit Unit Unit ℝ Unit Unit 1 where
  ι c := (c : ℕ)
  emb := (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toLinearMap.toAddMonoidHom
  f _ := LinearMap.id
  k0 _ := ()
  tOf _ := 1
  w1 _ := ()
  tgt _ _ := 0
  crh _ _ := ()
  hρ _ y := y
  hk _ _ := ()
  J _ _ := some 0
  qry _ _ _ := ()
  out _ h := ⟨h 0, ((h 0 : ℕ) : ℝ) * 2, (), 2, 2, 1, ()⟩

/-- It meets the hypotheses of the forking theorem, and always succeeds. -/
theorem toy_sound : toy.Sound Unit 2 ∧ Injective toy.ι ∧ succ (fun _ : Unit => (1 : ℝ)) toy.J = 1 := by
  refine ⟨⟨fun _ _ _ _ _ => rfl, fun _ h i _ => ⟨(), by rw [Subsingleton.elim i 0]; rfl⟩, fun _ _ _ _ => rfl,
    fun _ h _ _ => by simp [toy], fun _ _ _ _ => by norm_num [toy], fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ h _ _ => ?_⟩, fun a b e => Fin.ext (by simpa [toy] using e), ?_⟩
  · have : ((h 0 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (h 0).2
    have h0 : (0 : ℝ) ≤ ((h 0 : ℕ) : ℝ) := Nat.cast_nonneg _
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [toy, Alg.a]
    nlinarith
  · simp only [succ, toy, Ex]
    simp [I, (unif_isLaw (Y := Fin 1 → Fin 2)).sum]
end Fork
end ListRejectionSig

#print axioms ListRejectionSig.ListSignerMasking.trial_instance
#print axioms ListRejectionSig.ListSignerMasking.geo_instance
#print axioms ListRejectionSig.ListSignerMasking.ord_instance
#print axioms ListRejectionSig.ListSignerMasking.leftover_small
#print axioms ListRejectionSig.ListSignerMasking.ls_instance
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.small_instance
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.plain_instance
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.small_implementation
#print axioms ListRejectionSig.ListSignerMasking.geo_grid
#print axioms ListRejectionSig.ListSignerMasking.leftover_applied
#print axioms ListRejectionSig.ListSignerMasking.unlink_applied
#print axioms ListRejectionSig.Fork.toy_sound
