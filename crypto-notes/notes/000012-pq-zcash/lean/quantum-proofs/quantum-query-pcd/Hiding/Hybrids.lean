import Hiding.Worlds
import Hiding.Compare
/-! The worlds between the two. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
namespace Zk
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M : Type} [Fintype M]
/-- the positions programmed at level t -/
def lv (t : ℕ) (v : Fin m → Y) (k : Fin m) : Prop := (S.L.cell k ∧ (S.st k).1 < t) ∨ (S.L.hid (S.L.rho v) k ∧ S.l + S.ht k < t)
def levOp (t : ℕ) (r : X × Θ) (g : S.Rec) (u : St C Cu Y M) : St C Cu Y (M × Sp Cu Y) :=
  S.calls (fun f => S.told r g.2.1 g.2.2.2.1 g.2.2.2.2 (fun s => t < s.1) f ∧ S.has (S.dat r g) g.2.2.2.1 g.1 (¬ S.lv t g.2.2.2.1 ·) f)
    (S.prog (S.dat r g) g.2.2.2.1 g.1 (S.lv t g.2.2.2.1) (S.calls (S.told r g.2.1 g.2.2.2.1 g.2.2.2.2 fun s => s.1 ≤ t) u))
def lev (t : ℕ) : World C (some : Cu → Option Cu) Y (X × Θ) (Pf Y D Dig Non m) where
  G := S.Rec × Sp Cu Y
  pf r g := S.L.pf (S.view r g.1) g.1.1 g.1.2.2.2.1
  op r g u := amp (Non × Ω1 × Ω2) • slice g.2 (S.levOp t r g.1 u)
/-- Hid is left alone -/
def wB : World C (some : Cu → Option Cu) Y (X × Θ) (Pf Y D Dig Non m) where
  G := S.Rec × Sp Cu Y
  pf r g := S.L.pf (S.view r g.1) g.1.1 g.1.2.2.2.1
  op r g u := amp (Non × Ω1 × Ω2) • S.show' (S.view r g.1) g.1.2.2.2.1 g.1.1 g.2 (S.told r g.1.2.1 g.1.2.2.2.1 g.1.2.2.2.2 fun _ => True) u
/-- the view that S0 gives for the answer y at the prover's Z -/
def sv (r : X × Θ) (a : Ω1) (v : Fin m → Y) (y : Y) (s : Ω0) : Fin m → D := S.S0 r.1 (S.L.rho v) ((S.prover r).Z (S.L.rho v) a) y s
def ans (r : X × Θ) (a : Ω1) (v : Fin m → Y) (h : Fin (S.l + 1) → Pt → Option Y) : Y :=
  (h (Fin.last _) (S.zp ((S.prover r).Z (S.L.rho v) a))).getD 0
def wB' : World C (some : Cu → Option Cu) Y (X × Θ) (Pf Y D Dig Non m) where
  G := Non × Ω1 × Ω0 × (Fin m → Y) × (Fin (S.l + 1) → Pt → Option Y) × Sp Cu Y
  pf r := fun (n, a, s, v, h, _) => S.L.pf (S.sv r a v (S.ans r a v h) s) n v
  op r := fun (n, a, s, v, h, e) u => amp (Non × Ω1 × Ω0) • S.show' (S.sv r a v (S.ans r a v h) s) v n e (S.told r a v h fun _ => True) u
def wC : World C (some : Cu → Option Cu) Y (X × Θ) (Pf Y D Dig Non m) where
  G := Non × Ω1 × Ω0 × (Fin m → Y) × Y × Sp Cu Y
  pf r := fun (n, a, s, v, y, _) => S.L.pf (S.sv r a v y s) n v
  op r := fun (n, a, s, v, y, e) u =>
    amp (Non × Ω1 × Ω0) • S.show' (S.sv r a v y s) v n e (fun f => f (S.ev (S.zp ((S.prover r).Z (S.L.rho v) a))) = y) u
/-- the gap between two worlds from the start -/
def far (W1 W2 : World C (some : Cu → Option Cu) Y (X × Θ) (Pf Y D Dig Non m)) (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (m0 : M) : ℝ :=
  gap (P.acc W1 True (S.start m0)) (P.acc W1 False (S.start m0)) (P.acc W2 True (S.start m0)) (P.acc W2 False (S.start m0))
end Zk
end QueryPcd
