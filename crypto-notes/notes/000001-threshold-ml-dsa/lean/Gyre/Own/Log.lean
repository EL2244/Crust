import Gyre.Own.Proof
import Gyre.Async.Main
import Gyre.Async.Quantum.HashedSeeded
/-! # Short masks at their own width, on a log

The bounds of Gyre on a log pay one term of ML-DSA-65's MLWE for each key and attempt, at solvers with a count of reads
(`Gyre.Async.Solvers.Lazily`, and `Gyre.Async.Quantum.HashedSeeded.Lazily` with hashed digests). The solvers at the masks' width have
the same advantages and meet the same counts. -/
noncomputable section
namespace Gyre.Own
open Common Quantum Gyre.Online Gyre.Async Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Circuit Gyre.Async.Digests Gyre.Async.Game
  Gyre.Async.Ordinary Gyre.Async.Quantum

/-- For every simulator, each term of ML-DSA-65's MLWE equals a term at the masks' width. For the two simulators that the bounds
name, the solver at that width meets the count of reads. -/
def OnLog (L : Type) [Field L] [Algebra Common.Fq L] [Fintype L] : Prop := ∀ (p : Game.Setup L) H Ex passes strong, p.Ok →
  let W := World.plain H Ex
  let own (𝒮 : User) (j : ℕ × ℕ × Online.Key) := back (toMasks W strong passes (forger H Ex 𝒮 j.1) j.2.1 j.2.2.1 j.2.2.2)
  (∀ 𝒮 i r, W.mlwe65 (toMlwe W strong passes (forger H Ex 𝒮 i) r) = W.mlwe width (toMasks W strong passes (forger H Ex 𝒮 i) r)) ∧
  (Solvers.Solver p 0 (fun x => pure (H x)) fun S j 𝒜 => own (p.sim H S (wrap p (Claim.seeded 𝒜))) j) ∧
  HashedSeeded.Solver p (fun x => pure (H x)) fun S j 𝒜 => own (Hashed.sim p H S (HashedSeeded.seeded 𝒜)) j

theorem into_toMasks (Ex) (H : Bytes → Common.Out) (strong : Bool) (n r : ℕ) (pk : Online.Key) :
    RunsInto isC (passC fun x => pure (H x)) 0 1 0 0 fun q : In → Coin.Prog Arith.Call Arith.Call.Reply Forgery =>
      back (toMasks (.plain H Ex) strong n (Async.Circuit.toOnline H Ex (curry q)) r pk.1 pk.2) := by
  simp only [toMasks, Online.play]
  exact into_online H _ (fun s => (pk.1, Common.image pk.1.2 s)) _ _ _ (calls_closed _ _)
    (fun _ _ _ => calls_closed _ _) (fun _ _ => calls_closed _ _) Ex
theorem onLog (L : Type) [Field L] [Algebra Common.Fq L] [Fintype L] : OnLog L := fun _ H Ex n strong hp =>
  ⟨fun _ _ _ => (terms _).1 ..,
    Solvers.placed H Ex hp Prod.fst fun j : ℕ × ℕ × Online.Key => into_toMasks Ex H strong n j.2.1 j.2.2,
    HashedSeeded.placed H Ex hp Prod.fst fun j : ℕ × ℕ × Online.Key => into_toMasks Ex H strong n j.2.1 j.2.2⟩
end Gyre.Own
