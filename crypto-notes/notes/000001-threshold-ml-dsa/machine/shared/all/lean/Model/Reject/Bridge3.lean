import Model.Reject.Bridge2
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

namespace Br
open Skel (Dist prodF)
attribute [local instance low] Classical.propDecidable

noncomputable def iP : ℝ := ((𝐏ₙ : Nat) : ℝ)⁻¹ ^ 4
noncomputable def aP (s c : Nat → NP Int) (x : Nat → Int) (v : Nat → Nat) (b : Nat → Bool) : ℝ :=
  prodTo 4 (fun j => if b j then accA s c j (v j) x else 1 - accA s c j (v j) x)
noncomputable def piP (v : Nat → Nat) (b : Nat → Bool) : ℝ := prodTo 4 (fun j => if b j then pv (v j) else 1 - pv (v j))
noncomputable def D0 (s c : Nat → NP Int) (f : Nat) (z : Nat → Out) : ℝ :=
  blockR (fun x => iP * (aP s c x (vOf z) (bOf z) * prodTo 4 (fun j => Dz 2816 (DC f (ctr (nuV s c) x)) j (z j).2)))
noncomputable def S0 (f : Nat) (z : Nat → Out) : ℝ :=
  blockR (fun x => iP * (piP (vOf z) (bOf z) * prodTo 4 (fun j => Dz 2816 (DC f (xh x)) j (z j).2)))
def ZB (z : Nat → Out) : Prop := ∀ j, j < 4 → ∀ Z, (z j).2 = some Z → ∀ t, t < 2816 → (Z t).natAbs ≤ 2 ^ 71

theorem iP0 : (0 : ℝ) < ((𝐏ₙ : Nat) : ℝ)⁻¹ := Noise.inv_pos' (Noise.cast_pos (by decide))
theorem iP_pos : 0 < iP := Noise.pow_pos' iP0 4
theorem acc_range (n v : Int) : 0 ≤ ofRat (Noise.accP small n v) ∧ ofRat (Noise.accP small n v) ≤ 1 :=
  ⟨Real.ofRat_le.2 (Noise.accP_bounds small n v).1, Real.ofRat_le.2 (Noise.accP_bounds small n v).2⟩
theorem ite_nonneg {a : ℝ} (h : 0 ≤ a ∧ a ≤ 1) (β : Bool) : 0 ≤ (if β then a else 1 - a) := by
  cases β
  · show 0 ≤ 1 - a; grind
  · exact h.1
theorem aP_nonneg (s c : Nat → NP Int) (x : Nat → Int) (v : Nat → Nat) (b : Nat → Bool) : 0 ≤ aP s c x v b :=
  prodTo_nonneg (fun _ _ => ite_nonneg (acc_range _ _) _)
theorem piP_nonneg (v : Nat → Nat) (b : Nat → Bool) : 0 ≤ piP v b := prodTo_nonneg (fun _ _ => ite_nonneg (acc_range _ _) _)
theorem one_le_FE : (1 : ℝ) ≤ ofRat FE := Real.ofRat_le (r := 1).2 (by decide +kernel)
theorem one_le_k3 : 1 ≤ k3 := by unfold k3; grind
theorem iv_t {p : Prop} [Decidable p] (h : p) : (iv p : ℝ) = 1 := if_pos h
theorem iv_f {p : Prop} [Decidable p] (h : ¬ p) : (iv p : ℝ) = 0 := if_neg h

theorem prod4 (F I : ℝ) (a d : Nat → ℝ) :
    prodTo 4 (fun j => F * (I * (a j * d j))) = F ^ 4 * (I ^ 4 * (prodTo 4 a * prodTo 4 d)) := by
  rw [prodTo_mul, prodTo_mul, prodTo_mul, prodTo_const, prodTo_const]

variable {s c : Nat → NP Int} {f : Nat}

theorem att_le (h1 : 1 ≤ f) (h2 : f ≤ 63) (x : Nat → Int) {j : Nat} (hj : j < 4) (a : Out) (ha : okO 𝐏ₙ 2816 a) :
    pm (E2E.core1 s f (c j) (fun n => x (2816 * j + n))) a ≤ ofRat FE * (((𝐏ₙ : Nat) : ℝ)⁻¹ *
      ((if a.2.isSome then accA s c j a.1 x else 1 - accA s c j a.1 x) * Dz 2816 (DC f (ctr (nuV s c) x)) j a.2)) := by
  obtain ⟨v, o⟩ := a
  have A := acc_range (nTh s c j x) v
  have i0 := iP0
  have F := one_le_FE
  rw [pm_core1, iv_t ha.1, Field.div_eq_mul_inv, Semiring.one_mul]
  cases o with
  | none =>
    show _ * (1 - accA s c j v x) ≤ _ * (_ * ((1 - accA s c j v x) * 1))
    have := mul_le_right (mul_nonneg' (Std.le_of_lt i0) (show 0 ≤ 1 - accA s c j v x by unfold accA; grind)) F
    grind
  | some Z =>
    have e := eLaw_le h1 h2 (eOf s (c j) (fun n => x (2816 * j + n)) Z)
    have e2 : prodTo 2816 (fun n => DG (tE f n) 0 (eOf s (c j) (fun n => x (2816 * j + n)) Z n))
        = Dz 2816 (DC f (ctr (nuV s c) x)) j (some Z) := prodTo_congr (fun t ht => by
      unfold DC eOf
      rw [cut_lt _ ht, sc_ctr s c x hj ht, show (2816 * j + t) % 2816 = t by omega, DG_int _ (tE_pos _ _)]
      congr 1; dsimp only; omega)
    rw [e2] at e
    show _ * (accA s c j v x * (iv (Supp 2816 Z) * _)) ≤ _ * (_ * (accA s c j v x * _))
    rw [iv_t (ha.2 Z rfl), Semiring.one_mul]
    have := mul_le_left (mul_nonneg' (Std.le_of_lt i0) (show 0 ≤ accA s c j v x from A.1)) e
    grind

theorem core_le (h1 : 1 ≤ f) (h2 : f ≤ 63) {z : Nat → Out} (hz : Valid 𝐏ₙ 2816 4 z) :
    pm (E2E.coreLaw s f c) z ≤ ofRat FE ^ 4 * D0 s c f z := by
  unfold E2E.coreLaw D0
  rw [pm_bind_block, ← mean_block.smul]
  refine mean_block.mono _ _ (fun x => ?_)
  rw [pm_prodF _ ((0, none) : Out) 4 hz.1]
  refine Std.le_trans (prodTo_le (fun _ _ => pm_nonneg _ _) (fun j hj => att_le h1 h2 x hj (z j) (hz.2 j hj))) ?_
  rw [prod4]; exact Std.le_refl _

theorem nuV_at (s c : Nat → NP Int) {j t : Nat} (hj : j < 4) (ht : t < 2816) :
    nuV s c (2816 * j + t) = 2 * part 5 20 (t / 256) * (c j * s (t / 256)).coeff (t % 256) := by
  unfold nuV
  rw [if_pos (by omega), show (2816 * j + t) % 2816 = t by omega, show (2816 * j + t) / 2816 = j by omega,
    show (2816 * j + t) % 256 = t % 256 by omega, nu_coeff]

theorem core_supp (h1 : 1 ≤ f) (h2 : f ≤ 63) (hν : Adm (nuV s c)) {z : Nat → Out} (h : (E2E.coreLaw s f c).Supp z) :
    Valid 𝐏ₙ 2816 4 z ∧ ZB z := by
  have p := pm_pos h
  unfold E2E.coreLaw at p
  rw [pm_bind_block] at p
  have ex : ∃ x, Bdd 𝐧 381207552 x ∧ (prodF (fun j => E2E.core1 s f (c j) fun n => x (2816 * j + n))
      (fun _ => ((0, none) : Out)) (List.range 4)).Supp z := Classical.byContradiction (fun hn => by
    have := blockR_mono (G := fun _ => 0) (F := fun x => pm (prodF (fun j => E2E.core1 s f (c j) fun n => x (2816 * j + n))
      (fun _ => ((0, none) : Out)) (List.range 4)) z)
      (fun x hx => by rw [pm_eq_zero (fun hs => hn ⟨x, hx, hs⟩)]; exact Std.le_refl _)
    rw [mean_block.const] at this
    grind)
  obtain ⟨x, hx, hs⟩ := ex
  have one : ∀ j, j < 4 → okO 𝐏ₙ 2816 (z j) ∧ ∀ Z, (z j).2 = some Z → ∀ t, t < 2816 → (Z t).natAbs ≤ 2 ^ 71 := fun j hj => by
    have q := pm_pos (Skel.prodF_supp hs j (List.mem_range.2 hj))
    generalize z j = a at q ⊢
    obtain ⟨v, o⟩ := a
    rw [pm_core1] at q
    have hv : v < 𝐏ₙ := Classical.byContradiction (fun hn => by
      rw [iv_f hn, Field.div_eq_mul_inv, Semiring.zero_mul, Semiring.zero_mul] at q; grind)
    have hZ : ∀ Z, o = some Z → Supp 2816 Z ∧ (E2E.eLaw f).Supp (eOf s (c j) (fun n => x (2816 * j + n)) Z) := fun Z e => by
      subst e
      dsimp only at q
      refine ⟨Classical.byContradiction (fun hn => ?_), Classical.byContradiction (fun hn => ?_)⟩
      · rw [iv_f hn, Semiring.zero_mul, Semiring.mul_zero, Semiring.mul_zero] at q; grind
      · rw [pm_eq_zero hn, Semiring.mul_zero, Semiring.mul_zero, Semiring.mul_zero] at q; grind
    refine ⟨⟨hv, fun Z e => (hZ Z e).1⟩, fun Z e t ht => ?_⟩
    have b1 := (eLaw_supp h1 h2 (hZ Z e).2).2 t
    have b2 := hx.2 (2816 * j + t)
    have b3 := hν.1.2 (2816 * j + t)
    rw [nuV_at s c hj ht] at b3
    unfold eOf at b1
    rw [cut_lt _ ht] at b1
    dsimp only at b1
    unfold E2E.lam at b1
    unfold part at b3
    generalize (c j * s (t / 256)).coeff (t % 256) = w at *
    generalize x (2816 * j + t) = y at *
    split at b1 <;> split at b3 <;> omega
  exact ⟨⟨fun i hi => prodF_range_off hs i hi, fun j hj => (one j hj).1⟩, fun j hj => (one j hj).2⟩

theorem att_ge (h1 : 1 ≤ f) (h2 : f ≤ 63) {x : Nat → Int} (hx : Bdd 𝐧 381207552 x) (j : Nat) (a : Out) (ha : okO 𝐏ₙ 2816 a)
    (hb : ∀ Z, a.2 = some Z → ∀ t, t < 2816 → (Z t).natAbs ≤ 2 ^ 71) :
    1 * (((𝐏ₙ : Nat) : ℝ)⁻¹ * ((if a.2.isSome then pv a.1 else 1 - pv a.1) * Dz 2816 (DC f (xh x)) j a.2))
      ≤ k3 ^ 2816 * pm (sim1 f (fun n => x (2816 * j + n))) a := by
  obtain ⟨v, o⟩ := a
  have A := acc_range 0 v
  have i0 := iP0
  rw [pm_sim1, iv_t ha.1, Field.div_eq_mul_inv, Semiring.one_mul, Semiring.one_mul]
  cases o with
  | none =>
    show _ * ((1 - pv v) * 1) ≤ _ * (_ * (1 - pv v))
    have := mul_le_right (mul_nonneg' (Std.le_of_lt i0) (show 0 ≤ 1 - pv v by unfold pv; grind))
      (Noise.one_le_pow' one_le_k3 2816)
    generalize k3 ^ 2816 = κ at *
    grind
  | some Z =>
    have e : Dz 2816 (DC f (xh x)) j (some Z)
        ≤ k3 ^ 2816 * pm (ratE f) (cut 2816 (fun n => Z n - 𝐪 * E2E.lam n * x (2816 * j + n))) := by
      unfold ratE
      rw [pm_prodF _ _ 2816 (supp_cut _ _), ← prodTo_const, ← prodTo_mul]
      refine prodTo_le (fun _ _ => Std.le_of_lt (DC_pos _ _ _ _)) (fun t ht => ?_)
      have m : (2816 * j + t) % 2816 = t := by omega
      unfold DC
      rw [cut_lt _ ht, sc_xh, m, DG_int _ (tE_pos _ _), show ql (2816 * j + t) = 𝐪 * E2E.lam t by unfold ql; rw [m]]
      refine DG_le_rat h1 h2 t ?_
      have b1 := hb Z rfl t ht
      have b2 := hx.2 (2816 * j + t)
      unfold E2E.lam
      generalize x (2816 * j + t) = y at *
      split <;> omega
    show _ * (pv v * _) ≤ _ * (_ * (pv v * (iv (Supp 2816 Z) * _)))
    rw [iv_t (ha.2 Z rfl), Semiring.one_mul]
    have := mul_le_left (mul_nonneg' (Std.le_of_lt i0) (show 0 ≤ pv v from A.1)) e
    generalize k3 ^ 2816 = κ at *
    grind

theorem sim_ge (h1 : 1 ≤ f) (h2 : f ≤ 63) (c : Nat → NP Int) {z : Nat → Out} (hz : Valid 𝐏ₙ 2816 4 z) (hb : ZB z) :
    S0 f z ≤ k3 ^ 𝐧 * pm (sim f c) z := by
  unfold sim S0
  rw [pm_bind_block, ← mean_block.smul]
  refine blockR_mono (fun x hx => ?_)
  rw [pm_prodF _ ((0, none) : Out) 4 hz.1, show 𝐧 = 2816 * 4 from rfl, Noise.pow_mul', ← prodTo_const 4, ← prodTo_mul]
  refine Std.le_trans ?_ (prodTo_le (fun j _ => mul_nonneg' (by grind) (mul_nonneg' (Std.le_of_lt iP0)
    (mul_nonneg' (ite_nonneg (acc_range 0 _) _) (Std.le_of_lt (Dz_pos (DC_pos f (xh x)) _ _)))))
    (fun j hj => att_ge h1 h2 hx j (z j) (hz.2 j hj) (hb j hj)))
  rw [prod4, show (1 : ℝ) ^ 4 = 1 by grind, Semiring.one_mul]
  exact Std.le_refl _

theorem D0_sum (s c : Nat → NP Int) (f : Nat) : SumLe (Valid 𝐏ₙ 2816 4) (D0 s c f) 1 :=
  sumLe_mean mean_block (fun x => by
    have := (zsum (N := 𝐏ₙ) (B := 2816) (DC_sum f (ctr (nuV s c) x)) 4 (aP s c x) (fun v b _ => aP_nonneg s c x v b)).ub
    rwa [show AV 𝐏ₙ 4 (aP s c x) = 1 from AV_one (by decide) 4 (fun j u => accA s c j u x)] at this)

end Br
end Rej
