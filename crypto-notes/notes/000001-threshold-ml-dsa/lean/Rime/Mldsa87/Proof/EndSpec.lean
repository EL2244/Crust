import Rime.Mldsa87.Proof.IdealSpec
/-! # The stamped form: the steps from the ideal box to the problems

The order is: stop at shared inputs, plant, MLWE, take the planting back, flip a coin that no step shows, plant again,
and solve SelfTargetMSIS. -/
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common
def Each (P : ∀ (ρ : Row) (T : ℕ) (Cn : Type) [Fintype Cn] [Nonempty Cn], Opener ρ Cn → Caller ρ T → Prop) : Prop :=
  ∀ (ρ : Row) (T : ℕ) (Cn : Type) [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) B, ρ.Fine → T ≤ 2 ^ 72 → 0 ≤ O.φ → O.φ ≤ 1 →
    P ρ T Cn O B
def Ruled (P : ∀ (ρ : Row) (T : ℕ) (Cn : Type) [Fintype Cn] [Nonempty Cn], Opener ρ Cn → Caller ρ T → Gains → More → ℕ → Prop) :
    Prop := Each fun ρ T Cn _ _ O B => ∀ (v : Gains) (g : More) N, v.Bounds Call.isOra B → v.Plus → g.Bounds Call.isOra B →
  Sends Call.isOra B N → P ρ T Cn O B v g N
def Stops : Prop := Ruled fun ρ T _ _ _ O B v _ N =>
  (world T O true true .first .given).chance B ≤ (world T O true true .plain .given).chance B + shared ρ v N
def Plants : Prop := Ruled fun _ T _ _ _ O B v g N => ∀ real w,
  Near ((world T O real true .plain w).chance B) ((world T O real true .planted w).chance B) (xP O v g N T) (eP O v g N T) ∧
  Near ((world T O real true .planted w).chance B) ((world T O real true .plain w).chance B) (xP O v g N T) (eP O v g N T)
def Guards : Prop := Each fun _ T _ _ _ O B => ∀ real m w,
  (world T O real true m w).chance B ≤ (world T O real false m w).chance B ∧
  (world T O real false m w).chance B ≤ (world T O real true m w).chance B + 1 / 2 ^ 3799
def Keys : Prop := Each fun ρ T _ _ _ O B => (world T O true false .planted .given).chance B ≤
  (world T O false false .planted .given).chance B + mlweAt ρ.dist.exact ((toKey T O).run B)
/-- A win on an input that is not released is, at the factor 1 / (1 - rate), a win on an input at which no answer would be
planted. -/
def Flips : Prop := Each fun ρ T _ _ _ O B =>
  (world T O false true .plain .given).chance B ≤ 1 / (1 - ρ.rate) * (world T O false true .plain .unset).chance B
def Solves : Prop := Each fun _ T _ _ _ O B => (world T O false false .planted .unset).chance B ≤ selfTarget ((toSis T O).run B)
/-- The chance in the ideal box is at most bound, for a row that passes Fine, at most 2^72 commitments, and a caller that
meets the gains with at most N messages. -/
def Ends : Prop := Ruled fun _ T _ _ _ O B v g N => (world T O true true .first .given).chance B ≤ bound O B v g N
/-- A bound on the calls of one step of a solver. -/
def work (ρ : Row) : ℕ := (2 * ρ.K + 4) * (ρ.K + 8)
/-- Each solver answers an oracle call from the data of its active commitments. toKey makes at most K + 8 calls of its
tables. toSis makes at most K + 1 calls of the problem's hash and 7 of its tables. -/
def Shape : Prop := ∀ (ρ : Row) (T : ℕ) (Cn : Type) [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn),
  (toKey T O).Reads Call.isOra (fun _ => false) (·.slots) (fun s x => Hop.lower (reading O .planted s x)) (fun _ => ρ.K + 8) ∧
  (toKey T O).Steps Call.isOra (fun _ => true) (fun _ => True) (work ρ) ∧
  (toSis T O).Reads Call.isOra (fun _ => true) (·.slots) (fun s x => upper (reading O .planted s x)) (fun k => (ρ.K + 1) * k + 7) ∧
  (toSis T O).Steps Call.isOra (fun _ => true) (fun _ => True) (work ρ) ∧
  (∀ (s : Slots ρ T) x, Law.Calls (onBelow fun _ => true) (upper (reading O .planted s x)) (ρ.K + 1)) ∧
  ∀ z : Cell ρ T, ∃ (_ : Fintype (z.Ans Cn)) (_ : Nonempty (z.Ans Cn)), z.law = unif (z.Ans Cn)
end Rime.Mldsa87.Ideal
