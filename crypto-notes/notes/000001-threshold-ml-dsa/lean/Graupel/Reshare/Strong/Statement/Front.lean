import Graupel.Reshare.Strong.Statement.Goal
import Graupel.Statement.Tamper.Strong.Course
/-! # Graupel across resharing: the first layers, the reduction to MSIS and the verdict of the upper reductions

These are the layers of Strong.Release.Layers and OneMore.Pack, written once for both games of this folder. -/
noncomputable section
namespace Graupel.Reshare.Strong
open Classical Finset Function Common Common.Threshold
open Common (Layer Nothing)
open Graupel.OneMore (High pack unpack)
open Graupel.Reshare.Release (Entry)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) {Q α β : Type} {R : Q → Type}

/-! ## The first layers -/
/-- A layer that passes every call on and ends with last, which reads the public key. -/
def passOn (last : α → PK → Prog Q R β) : Layer (Given F) R α (Given F) R β where
  σ := PK
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, i.1.1.pk)
  host x pk := (·, pk) <$> call (R := Two R Nothing) (Sum.inl x)
  last a pk := (last a pk).via fun x => call (R := Two R Nothing) (Sum.inl x)
variable (n : ℕ) (hash : Bytes → Prog Q R Out)
/-- The first n signatures, each with the verdict of the stock verifier and the commitment that it recomputes. -/
def marked (pk : PK) (msg : Bytes) (S : List Sig) : Prog Q R (List (Prop × High × Sig)) :=
  (S.take n).mapM fun s => do pure (← accepts hash 55 pk msg s, (← recompute hash pk msg s).2.1, s)
/-- The layer keeps the valid signatures among the first n, each once. -/
def sifting := passOn F fun (a : Many L kem.EK) pk =>
  (fun m => ((a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup) : Many L kem.EK)) <$>
    (a.2.2.take n).mapM fun s => (·, s) <$> accepts hash 55 pk a.2.1 s
/-- The layer packs the signatures into one string if all are valid and their commitments differ. The later layers carry this
string in the place of a commitment hash. -/
def packing := passOn F fun (a : Many L kem.EK) pk => (fun m => (⟨a.1, a.2.1, ⟨if (∀ e ∈ m, e.1) ∧ (m.map (·.2.1)).Nodup then
  pack (m.map (·.2)) else [], 0, fun _ => false⟩⟩ : Forgery (types L kem.EK))) <$> marked n hash pk a.2.1 a.2.2

/-! ## The reduction to MSIS -/
/-- The reduction's own oracles, with the given matrix at the given seed. -/
def planted (a : Rho × Mat) : (z : Oracles) → Prog (Bytes ⊕ Oracles) (Two (fun _ => Out) Oracles.Ans) z.Ans
  | .inl (.expandA ρ) => if ρ = a.1 then pure a.2 else call (Sum.inr (Sum.inl (Oracle.expandA ρ)))
  | z => call (Sum.inr z)
variable (L) in
/-- The dealer's keys and shares, for a given seed of the matrix. -/
def dealingAt (ρ : Key) : Prog Oracle Oracle.Ans (Keys × (Party → RQ)) := do
  let κ ← Tamper.Strong.keysAt ρ; let a ← sample (unif (Fin (L.t 0 - 1) → RQ))
  pure (κ, fun i => ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • a k)
variable {F} in
/-- The reduction plays the game on the given matrix, and it subtracts two responses with one commitment. -/
def Course.toMsis (G : Course F R) : Layer (Given F) R (Many L kem.EK) (Rho × Mat) (fun _ : Bytes => Out) (Vec 5 Fq × Vec 6 Fq) where
  σ := (Rho × Mat) × G.σ
  Z := Oracles
  V := Oracles.Ans
  ν := Oracles.dist
  first a := do
    let k ← closed (rings L kem); let y ← (dealingAt L a.1).via fun z => planted a (.inl z)
    pure ((G.start k y.1 y.2).1, a, (G.start k y.1 y.2).2)
  host x s := (fun r => (r.1, s.1, r.2)) <$> (G.answer x s.2).via (planted s.1)
  last a s := (fun m =>
    let x := ((m ×ˢ m).find? fun e => e.1.2.1 = e.2.2.1 ∧ e.1.2.2.z ≠ e.2.2.2.z).elim 0 fun e => e.1.2.2.z - e.2.2.2.z
    (x, -s.1.2.app x)) <$> marked n (fun y => planted s.1 (.inl (.H y))) a.1.key a.2.1 a.2.2

/-! ## The verdict of the reductions to ML-KEM and to the PRF -/
/-- The key is protected, and the string holds a commitment w₁ whose point μ ‖ w₁ no released attempt picked. The bound on hints
is the one that the later layers test, and the packed record holds no hint. -/
def beyond : Win E L kem (Forgery (types L kem.EK)) := fun F l f w => do
  let μ ← digest (fun y => baseOracle (.H y)) w.pub.1.pk f.msg
  let p ← picked l w f.origin f.msg
  pure ((model F).Protects w true f.origin ∧ weight f.sig.h ≤ 55 ∧ ∃ e ∈ unpack f.sig.ct, μ ++ w1Encode e.1 ∉ p)
/-- This test and the test P on the trace. The players read their own oracles again for it. -/
def verdict (P : Trace E L → Prop) (f : Forgery (types L kem.EK)) (g : Players F) (l : List (Entry L)) :
    Prog Oracles Oracles.Ans Bool := (fun ok => decide (ok ∧ P g.trace)) <$> beyond F l f g.log
end Graupel.Reshare.Strong
