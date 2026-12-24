import Target.DirectDef
import Target.SignerStmt
import Signer.LazyDef
/-! The classical statement of security from the standard form, without a factor. -/
namespace MlDsa.Signer
open Skel Classical Skel.Reads
open Problems (Y Rho unifT)
namespace Lazy
/-- As draw, but a stream of SampleInBall is read from the table outside. -/
noncomputable def streams (τ : Table Point Cell) : XQ ⊕ Point → Skel.Reads Name Stream XQ Y ((Y ⊕ Cell) × Table Point Cell)
  | .inl p => (up (.ask p .ret)).map fun y => (.inl y, τ)
  | .inr j => match look τ j, j with
    | some x, _ => .ret (.inr x, τ)
    | none, .inl _ => .coin (law (fun _ => .zero) j) fun x => .ret (.inr x, (j, x) :: τ)
    | none, .inr c => (read c).map fun s => (.inr (fun _ _ => 0, [], s), (j, fun _ _ => 0, [], s) :: τ)
/-- As Quant.spare. Reads are passed on. -/
noncomputable def hashes (τ : Table XQ Y) : XQ ⊕ Name → Skel.Reads Name Stream Bytes Y ((Y ⊕ Stream) × Table XQ Y)
  | .inl p => (up (Quant.spare inH τ p)).map fun r => (.inl r.1, r.2)
  | .inr c => (read c).map fun s => (.inr s, τ)
/-- The solver of red K A g, which asks H and reads streams. -/
noncomputable def reader {X : Type} (K : Kind X) (A : Prog (Cmd × X) Ans Forgery) (g : Nat) : Target.Reader := fun M t =>
  .coin (unifT Rho) fun ρ => ((((solves K M ⟨ρ, t⟩ A g).via streams []).map (·.1)).via hashes []).map (·.1)
end Lazy
/-- As Secure, with the solver that programs the streams for the reader. The reader asks H and reads streams at most c times each. -/
def Std.Direct {X : Type} (run : X → Exec) (off : X → Cmd → Nat) (red : Prog (Cmd × X) Ans Forgery → Nat → Red)
    (reader : Prog (Cmd × X) Ans Forgery → Nat → Target.Reader) : Prop :=
  Bound run off (fun A g c => Std.adv (red A g) (Target.succ Target.zeta (Target.direct (reader A g)) + Target.lossD c c))
    fun A g c => (∀ M, (Target.direct (reader A g) M).Budget (fun _ => 1) (c + 2)) ∧
      ∀ M t, (reader A g M t).Budget isRead c ∧ ∀ sb, (fix sb (reader A g M t)).Budget (fun _ => 1) c
end MlDsa.Signer
