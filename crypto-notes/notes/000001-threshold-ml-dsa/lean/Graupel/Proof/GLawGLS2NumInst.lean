import Graupel.Proof.GLawGLS2NumDefs

open Finset

namespace Mldsa.LawG.Lb.LNum2P

lemma RM1c_cast (gb cb zs ρ0 η ρ1 zh θ ε Kx ρ2 qb : ℚ) (C : ℕ → ℚ) (e1 eK cK e3 e4 : ℚ) (N : ℕ) :
    ((RM1c gb cb zs ρ0 η ρ1 zh θ ε Kx ρ2 qb C e1 eK cK e3 e4 N : ℚ) : ℝ) =
      RM1c (gb : ℝ) cb zs ρ0 η ρ1 zh θ ε Kx ρ2 qb (fun n => (C n : ℝ)) e1 eK cK e3 e4 N := by
  unfold RM1c; push_cast; rfl

lemma RM2c_cast (gb cb zs ρ0 η ρ1 zh θ ε : ℚ) (D P : ℕ → ℚ) (e1 eK DK P0 PK e3 e4 : ℚ) (N : ℕ) :
    ((RM2c gb cb zs ρ0 η ρ1 zh θ ε D P e1 eK DK P0 PK e3 e4 N : ℚ) : ℝ) =
      RM2c (gb : ℝ) cb zs ρ0 η ρ1 zh θ ε (fun n => (D n : ℝ)) (fun n => (P n : ℝ)) e1 eK DK P0 PK e3 e4 N := by
  unfold RM2c; push_cast; rfl

end Mldsa.LawG.Lb.LNum2P
