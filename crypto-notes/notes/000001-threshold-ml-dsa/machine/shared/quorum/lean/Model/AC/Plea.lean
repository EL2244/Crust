import Model.AC.Game
import Model.PH.Plea
/-! The last calls of a play on disputes, with adaptive corruption. -/
namespace E2E.AC
open Classical Skel E2E E2E.RO E2E.AX
variable {K : Kem1}

abbrev Pl := Party × Y × Hear × Fin 128
abbrev Heard3 (K : Kem1) := Pl × RAns K × RAns K × RAns K
/-- The call at p; then, unless it opens a key by the committee c of the caller, the rows of p and of party l. -/
noncomputable def pleadA (c : Cmt) (o : Pl) : Prog (RCmd K) (RAns K) (Heard3 K) :=
  .ask (.hear o.1 o.2.1 o.2.2.1) fun a => if Opened c o.2.2.1 a then .ret (o, a, .quiet, .quiet) else
  .ask (.hear o.1 o.2.1 .row) fun r => .ask (.hear (o.1.1, o.2.2.2) o.2.1 .row) fun r' => .ret (o, a, r, r')
/-- The call has opened a key, or the rows differ on the pair. -/
def Bared (c : Cmt) (y : Heard3 K) : Prop := Opened c y.1.2.2.1 y.2.1 ∨
  y.1.2.2.2 ≠ y.1.1.2 ∧ y.2.2.1 ≠ .quiet ∧ y.2.2.2 ≠ .quiet ∧ fpIn c y.1.1.2 y.1.2.2.2 y.2.2.1 ≠ fpIn c y.1.2.2.2 y.1.1.2 y.2.2.2
noncomputable def bared : EndA K (Heard3 K) := fun _ y U _ => .ret (decide (Bared (U.com y.1.1.1) y))
def StmtHeardA (K : Kem1) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (A : RAdvA K (Cmt × Pl)), np ≤ 2 ^ 120 →
  rplayA U cap np false BorneA (fun E => (A E).bind fun o => upC (pleadA o.1 o.2)) bared (boxLE K cd nk cm) ≤ 0
theorem pleadA_budget {f : RCmd K → Nat} {m : Nat} (h : ∀ p n y, f (.hear p n y) = m) (c o) : Prog.Budget f (pleadA c o) (3 * m) := by
  refine ⟨by rw [h]; omega, fun a => ?_⟩
  dsimp only
  split
  · trivial
  · exact ⟨by rw [h, h]; omega, fun _ => ⟨by rw [h, h, h]; omega, fun _ => trivial⟩⟩

end E2E.AC
