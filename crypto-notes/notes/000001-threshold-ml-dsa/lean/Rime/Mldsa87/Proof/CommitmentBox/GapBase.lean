import Common.Hops.Proof.Eval
import Common.Hops.Proof.Table
import Rime.Mldsa87.Proof.CommitmentBox.Built
noncomputable section
namespace Rime.Mldsa87.Tokens.Gapping
open Classical Function Shared.Games Common
variable {ρ : Row} {n M : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn]

abbrev Pass (ρ : Row) := {y : Dig // low ρ.wb y = true}
abbrev Pack (ρ : Row) (Cn : Type) (M : ℕ) := (Mldsa87.Mixes ρ × Dig) × (Fin ρ.K → Cn) × Fin (M + 1) × Pass ρ
instance : Fintype (Fin n → Dig → Pack ρ Cn M) := Pi.instFintype
instance : Nonempty (Fin n → Dig → Pack ρ Cn M) := inferInstance
def unpack (f : Fin n → Dig → Pack ρ Cn M) : (z : Side ρ n) → z.Ans Cn M
  | .ct θ mu => (f θ mu).1.2
  | .digits θ mu k => (f θ mu).1.1 k
  | .coins θ mu k => (f θ mu).2.1 k
  | .mark θ mu => (f θ mu).2.2.1
  | .pass θ mu => (f θ mu).2.2.2
def pack (g : (z : Side ρ n) → z.Ans Cn M) : Fin n → Dig → Pack ρ Cn M := fun θ mu =>
  ((fun k => g (.digits θ mu k), g (.ct θ mu)), fun k => g (.coins θ mu k), g (.mark θ mu), g (.pass θ mu))
def packs : (Fin n → Dig → Pack ρ Cn M) ≃ ((z : Side ρ n) → z.Ans Cn M) :=
  ⟨unpack, pack, fun _ => rfl, fun g => funext fun z => by cases z <;> rfl⟩
def code : Side ρ n → Fin n × Dig × (Unit ⊕ Fin ρ.K ⊕ Fin ρ.K ⊕ Unit ⊕ Unit)
  | .ct θ mu => (θ, mu, .inl ())
  | .digits θ mu k => (θ, mu, .inr (.inl k))
  | .coins θ mu k => (θ, mu, .inr (.inr (.inl k)))
  | .mark θ mu => (θ, mu, .inr (.inr (.inr (.inl ()))))
  | .pass θ mu => (θ, mu, .inr (.inr (.inr (.inr ()))))
theorem code_injective : Injective (code (ρ := ρ) (n := n)) := by
  intro a b h; cases a <;> cases b <;> simp_all [code]
instance : Finite (Side ρ n) := Finite.of_injective _ code_injective
instance : Fintype (Side ρ n) := Fintype.ofFinite _
theorem lazy_full {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (p : Prog Z V α) :
    lazy ν p (fun z => some (g z)) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih (g z)
theorem whole {α : Type} (p : Prog (Side ρ n) (Side.Ans Cn M) α) :
    lazy (Side.law M) p (fun _ => none) = (unif (Fin n → Dig → Pack ρ Cn M)).bind fun f => fixed (unpack f) p := by
  rw [← Hop.Moment.fill_all (e := id) (V := Side.Ans Cn M) injective_id (fun z => Building.law_unif z) (fun _ => rfl)
    (fun g z => some (g z)) (fun _ _ => rfl) (fun _ z h => absurd rfl (h z)) p]
  simp only [lazy_full]
  exact (Reprogram.unif_equiv packs fun g => fixed g p).symm
end Rime.Mldsa87.Tokens.Gapping
