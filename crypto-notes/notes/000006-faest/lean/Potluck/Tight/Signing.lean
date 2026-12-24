import Potluck.Tight.Main
import Potluck.Quantum.SignPre
/-! The hop for the presignatures, with the signer inside the forger. -/
namespace Faest.Tight
open Quantum Quantum.Sign

theorem remembered_unitary {C : Ctx} {A : C.QPreForger} (h : ∀ pk, (A.run pk).Unitary) (pk) : ((remembered C A).run pk).Unitary :=
  Total.bind (Total.simulate (h pk) ..) fun _ => trivial

theorem randomised_unitary {C : Ctx} {A : C.QPreForger} (h : ∀ pk, (A.run pk).Unitary) (pk) : ((randomised C A).run pk).Unitary :=
  Total.lift (h pk) _

abbrev signing {C : Ctx} (strong : Bool) (A : C.QPreForger) : Family C A.d := fun k => (withSigner C strong A k).run

theorem signing_hop {C : Ctx} (G : Good C) (h1 : C.P.tau + 1 ≤ 2 ^ 32) (h2 : 2 * C.P.nmult ≤ 2 ^ 32) {strong} {A : C.QPreForger} {q qs qp K α}
    (hA : C.QPreBounded A q qs qp) (hp : qp ≤ 2 ^ 64) (hU : ∀ pk, (A.run pk).Unitary) (k1 : K ≤ 64) (hK : qp ≤ 2 ^ K)
    (h : TreeHidesSigning C strong A qp K α) : probQROM (keyed false strong A qp) ≤
      2 * probQROM (keyed true strong A qp) + 1 / 2 ^ C.P.lam + epsPre C q K α qs := by
  have a : probQROM (keyed false strong A qp) + _ ≤ 2 * probQROM (keyed true strong A qp) + _ + _ + _ :=
    Final.hop G (A := signing strong A) (fun k pk => (signer_bounded strong k h1 h2 hA pk).1 _) hp
      (fun _ pk => Total.bind (Total.simulate (hU pk) ..) fun _ => trivial) k1 hK h.1 h.2
  have hα : 0 ≤ α := Rat.le_trans (Quantum.Final.max0 _).1 h.1
  simp only [epsPre, Final.zeta, Rat.div_def, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at a ⊢
  generalize ((2 : Rat) ^ (2 * C.P.lam))⁻¹ = u at *
  generalize ((2 : Rat) ^ C.P.lam)⁻¹ = v at *
  generalize ((q : Rat) + 2 ^ 32 * qs + 1) ^ 2 = x at *
  generalize ((K : Rat) + 3) ^ 2 = y at *
  generalize probQROM (keyed false strong A qp) = p at *
  generalize probQROM (keyed true strong A qp) = r at *
  clear h hU hA G hK k1 hp h1 h2; grind

open Calls Quantum.Res in
theorem signResources : SignResources := fun s T b strong hT _ A q qs qp hA _ R hR w l B hB => by
  have hP := (faest_OK s T b hT).params
  have h0 := admissible_zero s T b
  have hS := Quantum.Res.small s T b
  generalize faest s T b = C at *
  have hR : C.QPreBounded R q qs qp := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact remembered_bounded (randomised_bounded hA)
    · exact remembered_bounded hA
  have a := (trees (P := C.isTree) (c := 1) (fun _ => rfl) (fun _ _ => Nat.le_refl _) (signing strong R) qp).2 w l
  have n := (trees (P := C.isWideTree) (fun _ => rfl) (narrow hP h0) (signing strong R) qp).2 w l
  rw [Nat.mul_one] at a
  have c : ∀ dc od, QCounts Ctx.isTreeRO (fun t => 2 * q + 2 ^ 12 * (qp + qs) + if t = .H23 then 2 ^ 33 * (qp + qs) else 0) (fun _ => q)
      (testing C (signing strong R) qp w l dc od) := fun dc od t => by
    refine (tester_ro hS (t := t) (n := q + (2 ^ 11 + if t = .H23 then 2 ^ 32 else 0) * qs) (fun k pk => ⟨signer_count strong k pk
      (fun _ => rfl) rfl (fun _ _ => rfl) (fun msg ρ => via_count (fun _ => rfl) ((sign_count k pk t msg ρ).mono ?_))
      ((hR pk).1 t) (hR pk).2.1, (QProg.atMost_sim_q ((hR pk).1 t) _).map _⟩) w l dc od).mono ?_
    · have := (hS.costs t).1
      cases t <;> simp [Ctx.tg] <;> omega
    · dsimp only; split <;> omega
  simp only [signTests, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl
  · exact ⟨a false false, n false false, c false false⟩
  · exact ⟨a true true, n true true, c true true⟩
  · exact ⟨(a true false).map _, (n true false).map _, fun t => ⟨(c true false t).1.map _, (c true false t).2.map _⟩⟩

end Faest.Tight
