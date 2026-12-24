import Potluck.Spec.Statement
import Potluck.Single.Closed
import Potluck.Transfer
/-! From a fixed-hash reduction and the single-signer theorem to one bound. -/
namespace Faest.Compose
open Prog hiding pure bind

theorem collision_le (C : Ctx) {B : Prog C.O (Bits × Bits)} {n : Nat}
    (hB : B.AtMost (fun x : Query => x.tag = .H20) n) :
    probROM (C.collisionGame B) ≤ ((n + 2 : Nat) : Rat) * (n + 2 : Nat) / 2 ^ (2 * C.P.lam) := by
  have e : C.collisionGame B = B.bind fun xy => (C.hash .H20 xy.1 (2 * C.P.lam)).bind fun u =>
      (C.hash .H20 xy.2 (2 * C.P.lam)).bind fun v => .pure (xy.1 != xy.2 && u == v) := rfl
  have one (x) : (C.hash .H20 x (2 * C.P.lam)).AtMost (fun x : Query => x.tag = .H20) 1 := by
    simpa using SimBad.atMost_hash_tag (C := C) .H20 .H20 x (2 * C.P.lam)
  have hn : (C.collisionGame B).AtMost (fun x : Query => x.tag = .H20) (n + 2) := by
    rw [e]
    exact AtMost.bind (m := 1 + 1) hB fun xy => AtMost.bind (one xy.1) fun _ => AtMost.map (one xy.2) _
  refine Rat.le_trans ?_ (SimBad.coll (C := C) (p := C.collisionGame B) (n := n + 2) hn)
  rw [probROM_eq]
  simp only [e, wp_bind, wp_pure]
  have nc (x) : NoCoin (C.hash .H20 x (2 * C.P.lam)) := fun _ => trivial
  refine wp_mono B [] fun r => ?_
  refine wp_mono_on (run_evalIn (nc r.1.1) r.2) fun a ha => ?_
  refine wp_mono_on (All.and (run_evalIn (nc r.1.2) a.2) (run_suffix _ a.2)) fun b hb => ?_
  refine ind_mono fun h => ?_
  obtain ⟨u, hu, eu⟩ := Ctx.evalIn_hash.1 (evalIn_ext hb.2.2 ha).1
  obtain ⟨v, hv, ev⟩ := Ctx.evalIn_hash.1 hb.1
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  exact ⟨_, mem_of_lookup hu, _, mem_of_lookup hv, rfl, rfl, fun e => h.1 (congrArg Query.inp e), by rw [eu, ev, h.2]⟩

theorem arith {X x y z h : Rat} (hX : 1 ≤ X) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (hx : x ≤ h) (hy : y + z ≤ h)
    (hh : h ≤ X) : 0 ≤ x * x / (X * X) + (y / X + z / (X * X)) ∧
      x * x / (X * X) + (y / X + z / (X * X)) ≤ 2 * h / X := by
  have u0 : 0 ≤ X⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 (by grind))
  have e : X * X⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  simp only [Rat.div_def, Rat.inv_mul_rev]
  generalize X⁻¹ = u at *
  have a : x * u ≤ 1 := e ▸ Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hx hh) u0
  have b : 1 * u ≤ X * u := Rat.mul_le_mul_of_nonneg_right hX u0
  rw [e, Rat.one_mul] at b
  have xu := Rat.mul_nonneg x0 u0
  have zu := Rat.mul_nonneg z0 u0
  have := Rat.mul_le_mul_of_nonneg_left a xu
  have := Rat.mul_le_mul_of_nonneg_left b zu
  have := Rat.mul_le_mul_of_nonneg_right hx u0
  have := Rat.mul_le_mul_of_nonneg_right hy u0
  have := Rat.mul_nonneg xu xu
  have := Rat.mul_nonneg zu u0
  have := Rat.mul_nonneg y0 u0
  clear e hX hh
  constructor <;> grind

theorem compose (G : Group) {p : Prog G.C.O Bool} {strong B F} {q : Group.Budget} {Q : Nat} {η : Rat}
    (h : ∀ H, probWith H p ≤ probWith H (G.C.preGame strong B) + probWith H (G.C.collisionGame F) + G.epsThreshold q)
    (hF : F.AtMost (fun x : Query => x.tag = .H20) (Group.qReduction q .H20 + q.sign + 1))
    (hq : ∀ t, q.hash t ≤ Q) (he : q.prf ≤ Q) (hη : 0 ≤ η)
    (hB : probROM (G.C.preGame strong B) ≤ G.C.preBoundWith strong B η
      ((if G.C.P.em then 9 else 25) * (Q + (q.round1 + q.round2) + 1024 * (q.sign + q.presign + 1) : Nat) / 2 ^ G.C.P.lam)) :
    probROM p ≤ G.C.preBoundWith strong B η (G.epsAll Q q) := by
  refine Closed.of_small _ _ _ hη _ fun small => ?_
  have h1 := probROM_le_of_probWith h
  have h2 := collision_le G.C hF
  have n1 : Group.qReduction q .H20 + q.sign + 1 + 2 ≤ Q + (q.round1 + q.round2) + 1024 * (q.sign + q.presign + 1) := by
    have := hq .H20; simp only [Group.qReduction, ite_true]; omega
  have n2 : 3 * q.presign + q.round2 + q.prf ≤ Q + (q.round1 + q.round2) + 1024 * (q.sign + q.presign + 1) := by omega
  have n3 : 1 ≤ Q + (q.round1 + q.round2) + 1024 * (q.sign + q.presign + 1) := by omega
  have sq : (2 : Rat) ^ (2 * G.C.P.lam) = 2 ^ G.C.P.lam * 2 ^ G.C.P.lam := by
    rw [Nat.two_mul, Lean.Grind.Semiring.pow_add]
  unfold Group.epsThreshold at h1
  rw [sq] at h1 h2
  clear sq h hF
  generalize Q + (q.round1 + q.round2) + 1024 * (q.sign + q.presign + 1) = N at *
  generalize Group.qReduction q .H20 + q.sign + 1 + 2 = x at *
  generalize 3 * q.presign + q.round2 = y at *
  generalize (2 : Rat) ^ G.C.P.lam = X at *
  have N1 : (1 : Rat) ≤ N := by simpa using Rat.natCast_le_natCast.2 n3
  have NX : (N : Rat) ≤ X := by clear h1 h2 hB; split at small <;> grind
  obtain ⟨a0, a1⟩ := arith (x := x) (y := y) (z := q.prf) (Rat.le_trans N1 NX) Rat.natCast_nonneg Rat.natCast_nonneg
    Rat.natCast_nonneg (Rat.natCast_le_natCast.2 n1) (by rw [← Rat.natCast_add]; exact Rat.natCast_le_natCast.2 n2) NX
  refine Rat.le_trans ?_ (Closed.with_add G.C strong B (ε := (if G.C.P.em then 9 else 25) * N / X) hη a0 ?_)
  · rw [← Rat.add_assoc]; exact Rat.le_trans h1 (Closed.add (Closed.add hB h2) Rat.le_refl)
  · refine Rat.le_trans (Closed.add Rat.le_refl a1) ?_
    clear h1 h2 hB a0 a1 small
    simp only [Rat.div_def]; generalize X⁻¹ = u; split <;> grind

theorem qReduction_le {q : Group.Budget} {Q} (hq : ∀ t, q.hash t ≤ Q) (t) : Group.qReduction q t ≤ Q + (q.round1 + q.round2) := by
  have := hq t; unfold Group.qReduction; split <;> omega

end Faest.Compose
