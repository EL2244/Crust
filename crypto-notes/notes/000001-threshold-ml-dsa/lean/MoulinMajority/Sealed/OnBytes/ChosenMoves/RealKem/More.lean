import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Statement
/-! # Key runs with a KEM that all can run: three further claims

The limits are those of `RealKem/Statement`. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Classical Common Common.Threshold Finset Moulin Moulin.Proof

/-- A forgery or a right secret with at most e forked parties in each session, where f + e is below the threshold, lies within the budget. -/
def Borne : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (e : ℕ → ℕ), G.Ok → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (∀ A, reach K W (fun (f : Claim) g => do
    pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1 ∧ Forked g.log e ∧ Capped g.log)) A ≤
      forgery K W A) ∧
  ∀ A, reach K W (fun a g => do pure ((← found a g) ∧ Forked g.log e ∧ Capped g.log)) A ≤ exposure K W A
/-- The quantum bound on keys and shares from recovery of the key by the finder alone, with no step that signs. -/
def SecretQuantumByFinder : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) n d h M S (A : Attacker K W (Guess G)), Sized K →
  Fits G (n + d + h) M → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let N := moves M + 2; let v := Gains.quantum n d h; let c := own G M
  Near (exposure K W A.shadow) (loss G fun κ => KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((exposing K W).run A.shadow))) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (rootTerm' v G c M) (addedTerm' v G c M + kemTerm K W (exposed W) M S A.shadow)
/-- The calls of each solver for one key and one challenge. -/
def OneKeyCalls : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (α : Type) named (win : Goal (layered W) α) M S A m c j, G.Ok → Paced A M S →
  Sends (fun _ => false) ((toKem (kit K G m) c j).run ((solver K named W win).run A)) (2 ^ 8 * S + 2 ^ 3 * M * (G.n + 2 ^ 8) + 2)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
