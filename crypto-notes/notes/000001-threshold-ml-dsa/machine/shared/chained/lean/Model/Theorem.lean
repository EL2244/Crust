import Model.PG.Join
import Model.PA.Main
import Model.PL.Z
import Model.PL.L
import Model.PL.Key
import Model.PF2.Main
import Model.LF.Hop
import Model.PE.Main
import Model.PR.Main
import Model.PP.Main
import Model.PB.Main
namespace E2E
open Skel

theorem hops : Hops ko2 := ⟨hopEB, hopEP, hopEK, hopER, hopA2, hopZ, hopB, hopG⟩

/-- The explicit forger for the adversary A and the end fin of the game: it picks a key generation, simulates the vault
for it from the functionality (simAdv), and the functionality from t (ko2). -/
noncomputable def forger (U : Setup) (cap : Caps) (H : AnaL) (named : Bool) {α : Type} (A : Adv α)
    (fin : α → World → Prog VQ VA Bool) : Forger :=
  koAll ko2 H cap.blk cap.kg (advF U cap named A fin)
def Bounded (H : AnaL) (cap : Caps) (eps loss : Rat) (B : Forger) : Prop :=
  ∀ η, 0 ≤ η → η ≤ eps - loss →
    η ^ (H.b + 1) ≤ (cap.kg : Rat) ^ (H.b + 1) * H.C cap.blk * succKL B ^ H.b ∧
    η ^ (H.b + 1) ≤ (cap.kg : Rat) ^ (H.b + 1) * H.C cap.blk * hard B ^ H.b

theorem bounded_of {H : AnaL} (hH : H.Holds) {cap : Caps} {eps loss : Rat} {B}
    (h : ∀ η, 0 ≤ η → η ≤ eps - loss → η ^ (H.b + 1) ≤ (cap.kg : Rat) ^ (H.b + 1) * H.C cap.blk * succKL B ^ H.b) :
    Bounded H cap eps loss B := fun η h0 h1 =>
  ⟨h η h0 h1, to_lattice hopKL B (Rat.mul_nonneg (Rat.pow_nonneg (Rat.natCast_nonneg)) (PG.C_nonneg hH _)) (h η h0 h1)⟩

def Within {α : Type} (A : Adv α) (qH qM : Nat) : Prop := ∀ E, Prog.Budget Cmd.isHash (A E) qH ∧ Prog.Budget Cmd.isMsg (A E) qM

section
variable (U : Setup) (cap : Caps) {H : AnaL} (hH : H.Holds) {qH qM : Nat}
include hH

theorem unforgeable (named : Bool) (A : Adv (Key × Bytes × Bytes)) (hA : Within A qH qM) :
    Bounded H cap (succUF U cap named (Signed U) A) (H.loss cap qH qM) (forger U cap H named A (forged (Signed U))) ∧
    Bounded H cap (succUF U cap named (Level1 U) A) (H.loss cap qH qM) (forger U cap H named A (forged (Signed U))) ∧
    Bounded H cap (succUF U cap true (Level4 U) A) (H.loss cap qH qM) (forger U cap H true A (forged (Signed U))) :=
  ⟨bounded_of hH fun _ => uf_bound hops hH U cap named A (fun E => (hA E).1) fun E => (hA E).2,
   bounded_of hH fun _ => level1_bound hops hH U cap hopL named A (fun E => (hA E).1) fun E => (hA E).2,
   bounded_of hH fun _ => level4_bound hops hH U cap hopL A (fun E => (hA E).1) fun E => (hA E).2⟩

end

end E2E
