import Params
import Signer.Stmt
import Fips.Sign
/-! The statements of completeness over lazily drawn oracles. -/
namespace MlDsa.Signer
open Skel Params
open Problems (Y bytesOf unifT)

/-- A key from a fresh seed, M' and rnd chosen by A from both keys, and a signature. The result is true unless the signature
verifies or M' is one that is refused. -/
noncomputable def trial (A : Bytes × Bytes → Orc (Bytes × Seed)) : Orc Bool := .coin (unifT Seed) fun ξ => do
  let some k ← Fips.keyGen (bytesOf ξ) | return true
  let (M, rnd) ← A k
  if !signs M then return false
  let some σ ← Fips.sign k.2 M (bytesOf rnd) | return true
  return (← Fips.verify k.1 M σ) != some true
def Complete : Prop := ∀ A (q : Nat), (∀ k, (A k).Budget (fun _ => 1) q) →
  ((trial A).run (lazy (FinSum.univ Y)) []).Pr (·.1) ≤ 1 / 2 ^ keyBits + (q + 2) / 2 ^ callBits + (q + 2 ^ 17) ^ 2 / 2 ^ 240

/-- A call has faulted, a key is empty, a reply on an M' that is not refused does not verify, a reply on a μ of 64 bytes is empty, or a
reply on the μ of M does not verify for M. Of the command again only faults count. -/
def lost (M : Octets) (w : World) : Orc Bool := do
  let l ← w.log.mapM fun (g, ext, m, σ) => do
    let pk := (w.keys.getD g ([], [])).1
    let μ ← hash .shake256 ((← hash .shake256 pk 64) ++ M.nat) 64
    let M' := if ext then M.nat else m
    pure (ext && m.length == 64 && σ == [] || (!ext || m == μ) && signs M' && (← Fips.verify pk M' σ) != some true)
  return w.fault || w.keys.any (·.1 == []) || l.or
/-- The game of Secure, won by such a failure. The adversary names M. -/
def Answers {X : Type} (run : X → Exec) (off : X → Cmd → Nat) : Prop :=
  ∀ (A : Prog (Cmd × X) Ans Octets) (q k n : Nat), A.Budget (fun c => off c.2 c.1) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isSign) n → let c : Rat := all q k n
    Processor.wins (fun w c => step (run c.2) w c.1) {} lost A ≤ k * (1 / 2 ^ keyBits + c / 2 ^ callBits + c ^ 2 / 2 ^ 240)
end MlDsa.Signer
