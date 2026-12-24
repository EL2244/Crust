import Potluck.Binding.Verify
import Faest.Proof.CSMain
import Faest.Proof.SanityAdm
import Faest.Proof.Wire
/-! The theorems of `Potluck/Spec/Binding.lean`. -/
namespace Faest.Binding
open Prog hiding pure bind
variable {C : Ctx} {α : Type} {p : Prog C.O α} {q : Nat}

theorem lam_le_M (C : Ctx) : C.P.lam ≤ C.P.M := by unfold Params.M; omega

/-- A union bound over all polynomials. -/
theorem heavy_le (hC : C.OK) (hp : p.AtMost (fun x : Query => x.tag = .H23) q) (k : Nat) :
    wp p [] (fun r => ind (¬ Light (related C) k (table .H23 r.2))) ≤
      (2 ^ C.P.lam * (2 ^ C.P.lam * 2 ^ C.P.lam) : Nat) * ((q * (2 * unit C.P.lam)) ^ (k + 1) * invFact (k + 1)) := by
  let P (φ : Quad C) (e : Query × C.Ans) : Bool := meets φ (quad C e.1) (e.2.setWidth _)
  refine Rat.le_trans (wp_mono p [] (g := fun r => lsum Enum.elems fun φ => ind (k + 1 ≤ (table .H23 r.2).countP (P φ)))
    fun r => Rat.le_trans (ind_mono fun h => ?_) (ind_exists_le _ _)) ?_
  · obtain ⟨x, hx⟩ := Classical.not_forall.1 h
    exact ⟨quad C x, Enum.complete _, Nat.lt_of_not_le hx⟩
  rw [wp, expect_lsum, ← show card (Quad C) = 2 ^ C.P.lam * (2 ^ C.P.lam * 2 ^ C.P.lam) by simp only [Quad, card_prod, card_gf]]
  refine lsum_le_length_mul fun φ _ => load_le (P φ) (Rat.mul_nonneg (by decide) (unit_nn _)) (fun x => ?_) hp (k + 1)
  obtain ⟨u, v, h⟩ := meets_two hC φ (quad C x)
  have := hit_le (lam_le_M C) (P := fun a => P φ (x, a) = true) (Q := False) [u, v] fun a ha => .inr (h _ ha)
  rwa [ind_false not_false, Rat.zero_add] at this

theorem pow_mono {a b : Rat} (h0 : 0 ≤ a) (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (pow_mono h0 h k) h0)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans h0 h)))

/-- The paper's `m` is `k + 1`, and `w = 2 / m`. -/
def Numbers (n k : Nat) (w : Rat) : Prop :=
  n = 2 * (k + 1) ∧ 0 ≤ w ∧ w * (k + 1) = 2 ∧ (2 ^ n * (2 ^ n * 2 ^ n) : Nat) * invFact (k + 1) * w ^ k * 2 ≤ 1

theorem pair_bound (hC : C.OK) (hp : p.AtMost (fun x : Query => x.tag = .H23) q) {k w} (hk : Numbers C.P.lam k w) :
    wp p [] (fun r => ind (Paired (related C) (table .H23 r.2))) ≤ (k + 1) * (q * unit C.P.lam) := by
  rcases Rat.le_total (a := 1) (b := (k + 1) * (q * unit C.P.lam)) with big | small
  · exact Rat.le_trans (wp_le _ _ fun _ => ind_le_one _) big
  have h1 := paired_le (lam_le_M C) (related C) (fun x v h => (of_decide_eq_true h).1 rfl)
    (fun x y v h => have h := of_decide_eq_true h; decide_eq_true ⟨h.1.symm, h.2.1, h.2.2.symm⟩) hp k
  have h2 := heavy_le hC hp k
  refine Rat.le_trans (wp_mono p [] fun r => Rat.le_trans (ind_mono fun h =>
    (Classical.em (Light (related C) k (table .H23 r.2))).imp_left (And.intro h)) (ind_or_le _ _)) ?_
  rw [wp_add]
  refine Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.2 h1) (Rat.add_le_add_left.2 h2)) ?_
  obtain ⟨-, w0, w2, num⟩ := hk
  clear h1 h2 hp hC
  have e0 : 0 ≤ q * unit C.P.lam := Rat.mul_nonneg Rat.natCast_nonneg (unit_nn _)
  have N0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := 2 ^ C.P.lam * (2 ^ C.P.lam * 2 ^ C.P.lam))) (invFact_nn (k + 1))
  generalize ((2 ^ C.P.lam * (2 ^ C.P.lam * 2 ^ C.P.lam) : Nat) : Rat) = N at *
  have sw (a : Rat) : q * (a * unit C.P.lam) = a * (q * unit C.P.lam) := by rw [← Rat.mul_assoc, Rat.mul_comm _ a, Rat.mul_assoc]
  rw [sw, sw, Rat.pow_succ]; clear sw
  generalize q * unit C.P.lam = e at *
  have le := Rat.mul_le_mul_of_nonneg_left small w0
  rw [← Rat.mul_assoc, w2, Rat.mul_one] at le
  have a := Rat.mul_le_mul_of_nonneg_left (pow_mono (Rat.mul_nonneg (by decide) e0) le k) N0
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a (by decide : (0 : Rat) ≤ 2)) num) e0
  clear a le num w2 small N0
  generalize (2 * e) ^ k = x at *; generalize invFact (k + 1) = f at *
  grind

theorem bound (hC : C.OK) {k w} (hk : Numbers C.P.lam k w) {R} (H) (h0 : R .H20 = true) (h3 : R .H23 = true) {A : Adversary C} {q0 q3}
    (a0 : (game C A).AtMost (fun x : Query => x.tag = .H20) q0) (a3 : (game C A).AtMost (fun x : Query => x.tag = .H23) q3) :
    probROM (partly R H (game C A)) ≤
      (C.P.lam : Rat) * q3 / 2 ^ (C.P.lam + 1) + (q0 : Rat) ^ 2 / 2 ^ (2 * C.P.lam + 1) := by
  have c := collides_le (n := 2 * C.P.lam) (by unfold Params.M; omega) (atMost_partly (R := R) (H := H) a0)
  have d := pair_bound hC (atMost_partly (R := R) (H := H) a3) hk
  refine Rat.le_trans (game_le hC h0 h3 A) (Rat.le_trans (wp_mono _ _ fun r => ind_or_le _ _) ?_)
  rw [wp_add]
  refine Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.2 c) (Rat.add_le_add_left.2 d)) ?_
  have half (x : Rat) (n : Nat) : x / 2 ^ (n + 1) = x * unit n / 2 := by
    rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, unit, Rat.mul_assoc, Rat.mul_comm 2⁻¹]
  rw [half, half, show (C.P.lam : Rat) = ((2 * (k + 1) : Nat) : Rat) from congrArg _ hk.1]
  clear half c d a0 a3 hk
  simp only [Rat.natCast_add, Rat.natCast_mul, show ((1 : Nat) : Rat) = 1 from rfl, show ((2 : Nat) : Rat) = 2 from rfl]
  grind

theorem messageBound : MessageBound := fun s T b hT _ H h0 h3 _ _ _ a0 a3 =>
  have n : Numbers s.params.lam (s.params.lam / 2 - 1) (4 / s.params.lam) := by
    clear hT H a0 a3; unfold Numbers; cases s <;> decide +kernel
  bound (faest_OK s T b hT) n H h0 h3 a0 a3

theorem verifyCost : VerifyCost := fun _ _ _ _ => game_atMost

theorem zero_wins (hP : Ctx.ParamsOK C.P) (h : C.admissible 0 = true) :
    ∃ out, probROM (partly (fun t => t != .H23) (fun _ => 0) (game C (pure out))) = 1 := by
  let σ : Signature C.P := ⟨default, default, default, 0, default, default, .replicate _ 0, 0, 0, 0⟩
  obtain ⟨g, l⟩ := (Ctx.admissible_iff hP _).1 h
  have g' : C.grindOk σ.ch3 = true := g
  have o : C.openingOk (σ.ch3.setWidth _) σ.nodes.toList = true := by simpa [Ctx.openingOk, σ] using l
  have v (pk msg c f) (hf : ∀ c, f (true, c) = 1) :
      wp (partly (fun t => t != .H23) (fun _ => 0) (C.verifyBits' pk msg σ.toBits)) c f = 1 := by
    simp only [Ctx.verifyBits', Signature.parse_toBits, Ctx.verify', g', o, Bool.not_true, Bool.false_eq_true, ite_false,
      bind_eq, pure_eq, partly_bind, wp_bind]
    have z (x) : partly (fun t => t != .H23) (fun _ => 0) (C.hash .H23 x C.P.lam) = .pure σ.ch3 :=
      congrArg Prog.pure (by simp [σ])
    simp only [z, partly_pure, wp_pure, beq_self_eq_true, hf, wp_const]
  refine ⟨(⟨0, 0⟩, [], [true], σ.toBits), ?_⟩
  simp only [probROM_eq, game_eq, pure_eq, partly_bind, partly_pure, wp_bind, wp_pure]
  exact v _ _ _ _ fun _ => v _ _ _ _ fun _ => ind_true rfl

theorem winnable : Winnable := fun s T b => zero_wins s.paramsOK (admissible_zero s T b)

end Faest.Binding
