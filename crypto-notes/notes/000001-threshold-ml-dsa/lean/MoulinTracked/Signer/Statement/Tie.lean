import MoulinTracked.Signer.Statement.Box
/-! # At the nonce of four attempts, the game is that of Moulin's ideal signer

A caller of `Moulin.IdealSigner.game` names a size for each block. Read with the size `k` for all blocks, it wins there with the chance
with which it wins here at the kit `four k`, where each call for a block becomes a draw and then that call. -/
noncomputable section
namespace MoulinTracked.Signer
open Common Moulin

/-- Each call with the size `k` in the name of its block. A caller whose blocks all have the size `k` is not changed. -/
def resize (k : Size) : (x : IdealSigner.Call) → Prog IdealSigner.Call IdealSigner.Call.Reply x.Reply
  | .block no a => call (IdealSigner.Call.block (no.1, k) a)
  | .commit no j msg rest pub => call (IdealSigner.Call.commit (no.1, k) j msg rest pub)
  | .test no j c => call (IdealSigner.Call.test (no.1, k) j c)
  | .release no j => call (IdealSigner.Call.release (no.1, k) j)
  | x => call x
/-- Each call as calls of the game at `four k`. -/
def drawFirst (k : Size) : (x : IdealSigner.Call) → letI := four k; Prog Call Call.Reply x.Reply := letI := four k; fun
  | .oracle z => call (Call.oracle z)
  | .mask n sid => call (Call.mask n sid) | .seed n => call (Call.seed n) | .sums n => call (Call.sums n) | .publish => call Call.publish
  | .block no a => do let _ ← call (Call.draw no.1); call (Call.block no.1 a)
  | .commit no j msg rest pub => call (Call.commit no.1 j msg rest pub)
  | .test no j c => call (Call.test no.1 j c)
  | .release no j => call (Call.release no.1 j)
/-- **The two games agree.** -/
def Tie : Prop := ∀ k C new (A : IdealSigner.Adversary), (@game (four k) C new).chance (fun i => (A i).via (drawFirst k)) =
  (IdealSigner.game C new).chance fun i => (A i).via (resize k)
end MoulinTracked.Signer
