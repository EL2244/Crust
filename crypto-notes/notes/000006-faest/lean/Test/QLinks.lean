import Faest.Main
import Faest.QAll
/-! The quantum assumption games agree with the classical ones on classical programs. An adversary that always rejects or
always accepts has advantage zero. -/
open Faest Prog Ctx
variable (C : Ctx) (η : Rat)

theorem ql_bind {S : Sig} {m d : Nat} {α β : Type} (p : Prog S α) (f : α → Prog S β) :
    (QProg.ofProg p : QProg S m d α).bind (fun a => .ofProg (f a)) = .ofProg (p.bind f) := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [QProg.ofProg, QProg.bind, Prog.bind, ih]
  | query q k ih => simp only [QProg.ofProg, QProg.bind, Prog.bind, ih]
theorem ql_lift {S S' : Sig} {m d : Nat} {α : Type} (g : (q : S.Q) → Prog S' (S.R q)) (p : Prog S α) :
    (QProg.ofProg p : QProg S m d α).lift g = .ofProg (p.lift g) := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [QProg.ofProg, QProg.lift, Prog.lift, ih]
  | query q k ih => simp only [QProg.ofProg, QProg.lift, Prog.lift, ih, ql_bind]

theorem link_tree (B : Prog C.TreeSig Bool) : C.advQTree (d := 1) η (.ofProg B) = C.advTree η B := by
  simp only [advQTree, advTree, ql_lift, probQROM_ofProg]
theorem link_mu (B : Prog C.MuSig Bool) : C.advQMU (d := 1) η (.ofProg B) = C.advMU η B := by
  simp only [advQMU, advMU, ql_lift, probQROM_ofProg]
theorem link_inj (B) : C.advQInj (d := 1) (.ofProg B) = C.advInj B := by
  unfold advQInj advInj
  rw [← probQROM_ofProg]
  exact congrArg probQROM (ql_bind B _)
theorem ql_zero {m d : Nat} : probQROM (.pure false : QProg (RO m) m d Bool) = 0 := rfl
theorem link_prg {d : Nat} : C.advQPrg (d := d) η (fun _ => .pure false) = 0 := by
  simp only [advQPrg, hk_keyGen, hk_bits, ql_zero, expect_const, avg_const]; grind
theorem link_prp {d : Nat} : C.advQPRP (d := d) η (.pure false) = 0 := by
  have : C.qPrpIdeal (d := d) (.pure false) = 0 := rfl
  simp only [advQPRP, qPrpReal, hk_bits, QProg.lift, ql_zero, avg_const, this]; grind
/-- The secret-ρ game is the average of the games with a public ρ. -/
theorem link_secret (A : C.QForger) : C.advQEUFSecret A = avg fun ρ => C.advQEUFDet ρ A := by
  simp only [advQEUFSecret, advQEUFDet, hk_keyGen, hk_bits]
  exact expect_avg_comm _ _

theorem ql_one {m : Nat} : probQROM (.pure true : QProg (RO m) m 1 Bool) = 1 := by
  exact (probQROM_ofProg (.pure true)).trans rfl
theorem accept_prg (h : 0 ≤ η) : C.advQPrg (d := 1) η (fun _ => .pure true) = 0 := by
  simp only [advQPrg, hk_keyGen, hk_bits, ql_one, expect_const, avg_const]; grind
theorem accept_qprp (h : 0 ≤ η) : C.advQPRP (d := 1) η (.pure true) = 0 := by
  have : C.qPrpIdeal (d := 1) (.pure true) = 1 := ql_one
  simp only [advQPRP, qPrpReal, hk_bits, QProg.lift, ql_one, avg_const, this]; grind
